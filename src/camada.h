/**************************************************************************
 *
 * Licensed to the Apache Software Foundation (ASF) under one
 * or more contributor license agreements.  See the NOTICE file
 * distributed with this work for additional information
 * regarding copyright ownership.  The ASF licenses this file
 * to you under the Apache License, Version 2.0 (the
 * "License"); you may not use this file except in compliance
 * with the License.  You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing,
 * software distributed under the License is distributed on an
 * "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY
 * KIND, either express or implied.  See the License for the
 * specific language governing permissions and limitations
 * under the License.
 *
 **************************************************************************/

#ifndef CAMADA_H_
#define CAMADA_H_

#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "camadaerrors.h"
#include "camadaexpr.h"
#include "camadasort.h"
#include "camadatypes.h"

namespace camada {

/// Return camada version
std::string getCamadaVersion();

/// Generic base class for SMT Solvers
///
/// This class is responsible for wrapping all sorts and expression generation,
/// through the mk* methods.
///
/// Failure model:
///
/// Camada splits failures into ones the caller could have prevented and ones
/// it could not. The first kind aborts, the second is reported.
///
///   * Caller error aborts via fatalError(). Passing the wrong sort, a zero
///     width, a stale or foreign handle, a reserved `__CAMADA_` symbol name,
///     or an out-of-range enum is a bug in the calling code, not a runtime
///     condition. Most of camada's abort sites are this kind. They stay
///     aborts deliberately: returning SMTResult from every mk* method would
///     force error handling at thousands of call sites that cannot fail,
///     and a caller who wrote the wrong sort has nothing to recover to.
///     This is the same division LLVM draws between assertions and
///     recoverable errors. Where the abort text names the operation and the
///     sorts involved, it is meant to be read directly -- see mkEqual.
///
///   * Missing build configuration aborts. "Camada was not compiled with Z3
///     support" is settled on the first run of a build, not per input, so
///     the create*Solver() factories for a backend that was compiled out
///     abort rather than return an error every caller would have to check.
///
///   * Environment and backend failures are reported, never fatal. A
///     process, file descriptor, or memory limit that stops camada from
///     starting a child solver, and a backend that starts but then refuses
///     a command, returns garbage, or dies mid-solve, are conditions a
///     long-running consumer can neither predict nor prevent. These arrive
///     as SMTResult<T> holding an SMTError -- see createSMTLIBSolver(), the
///     model getters, and getUnsatAssumptions(). The in-process factories
///     (createZ3Solver() and friends) return a bare SMTSolverRef because
///     they link the backend directly: there is no child to spawn and no
///     pipe to lose, so they have no environment failure to report.
///     Constructing SMTLIBSolver directly rather than through its factory
///     bypasses that reporting: a constructor has no error channel, so it
///     leaves the object half-built and the failure readable through
///     SMTLIBSolver::setupError(). Prefer the factory.
///
///   * Camada does not abort on valid input the caller could not have
///     checked first. Where a backend cannot do something camada either
///     does it itself in the common layer or answers through
///     supports(SolverFeature) beforehand, so the caller can branch. The
///     one abort of this shape that remains -- MathSAT's lack of a native
///     round-to-away term -- is queryable as
///     SolverFeature::NativeRoundToAway and has FPEncoding::BV as a
///     working escape hatch.
///
/// Two backend-failure paths are known exceptions, both on the SMT-LIB pipe
/// backend and both after construction has succeeded: a child that rejects
/// a declaration command (makeSMTLIBExpr) or closes the pipe during reset()
/// still aborts, because those sit on void hot paths whose signatures every
/// expression builder shares. Reporting them would mean making construction
/// fallible everywhere, which this model rejects.
///
/// Threading contract:
///   * An SMTSolver instance is NOT thread-safe. All mutating and querying
///     methods (mk*, addConstraint, push/pop, check, get*, reset, dump...)
///     must be serialized by the caller; a single solver is intended for use
///     from one thread at a time. Concurrent solving should be done with one
///     solver per thread. Yices is the exception for checkSatAssuming: its
///     term tables are process-wide and 2.8.0 reads them unlocked there, so
///     it must not run while another thread uses Yices (see
///     docs/backends.md).
///   * SMTExprRef and SMTSortRef handles are nullable and copyable, and may
///     be read concurrently from any thread as long as no thread calls
///     reset() or destroys the solver meanwhile. The liveness check catches
///     a handle left stale by an *earlier* reset() -- it aborts via
///     fatalError() instead of reading freed memory -- but it does not
///     synchronize against a reset() running concurrently: the check can
///     pass and the arena be cleared before the dereference. Serialize
///     reset() and destruction against handle reads.
class SMTSolver {
public:
  SMTSolver() = default;
  virtual ~SMTSolver() = default;

  /// Returns a boolean sort.
  virtual SMTSortRef mkBoolSort() = 0;

  /// Returns an integer sort.
  virtual SMTSortRef mkIntSort() = 0;

  /// Returns a real sort.
  virtual SMTSortRef mkRealSort() = 0;

  /// Returns an appropriate bitvector sort for the given bitwidth.
  virtual SMTSortRef mkBVSort(const unsigned BitWidth) = 0;

  /// Returns an appropriate rounding mode sort.
  virtual SMTSortRef mkRMSort(FPEncoding Encoding) = 0;

  /// Returns an appropriate floating-point sort for the given bitwidth.
  /// Both widths must be non-zero and their total must fit a bit-vector
  /// sort. Under FPEncoding::BV the format must also satisfy
  /// 2*(SigWidth+1) + 5 <= 2^(ExpWidth+1) - 1, since a significand too
  /// wide for its exponent cannot be renormalized within the encoding's
  /// exponent arithmetic; such formats abort instead of misrounding.
  virtual SMTSortRef mkFPSort(const unsigned ExpWidth, const unsigned SigWidth,
                              FPEncoding Encoding) = 0;

  /// Convenience method to create a 32 bits long a floating-point sort.
  virtual SMTSortRef mkFP32Sort(FPEncoding Encoding) = 0;

  /// Convenience method to create a 64 bits long a floating-point sort.
  virtual SMTSortRef mkFP64Sort(FPEncoding Encoding) = 0;

  /// Returns an appropriate array sort.
  virtual SMTSortRef mkArraySort(const SMTSortRef &IndexSort,
                                 const SMTSortRef &ElemSort) = 0;

  /// Returns an appropriate function sort.
  virtual SMTSortRef mkFunctionSort(const std::vector<SMTSortRef> &DomainSorts,
                                    const SMTSortRef &CodomainSort) = 0;

  /// Returns an appropriate tuple sort.
  virtual SMTSortRef
  mkTupleSort(const std::vector<SMTSortRef> &ElementSorts) = 0;

  /// Given a constraint, adds it to the solver
  virtual void addConstraint(const SMTExprRef &Exp) = 0;

  /// Creates a bitvector addition operation
  virtual SMTExprRef mkBVAdd(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector subtraction operation
  virtual SMTExprRef mkBVSub(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector multiplication operation
  virtual SMTExprRef mkBVMul(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector signed modulus operation
  virtual SMTExprRef mkBVSRem(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector unsigned modulus operation
  virtual SMTExprRef mkBVURem(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector signed division operation
  virtual SMTExprRef mkBVSDiv(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector unsigned division operation
  virtual SMTExprRef mkBVUDiv(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector logical shift left operation
  virtual SMTExprRef mkBVShl(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector arithmetic shift right operation
  virtual SMTExprRef mkBVAshr(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector logical shift right operation
  virtual SMTExprRef mkBVLshr(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector negation operation
  virtual SMTExprRef mkBVNeg(const SMTExprRef &Exp) = 0;

  /// Creates a bitvector not operation
  virtual SMTExprRef mkBVNot(const SMTExprRef &Exp) = 0;

  /// Creates a bitvector xor operation
  virtual SMTExprRef mkBVXor(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector or operation
  virtual SMTExprRef mkBVOr(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector and operation
  virtual SMTExprRef mkBVAnd(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector xnor operation
  virtual SMTExprRef mkBVXnor(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector nor operation
  virtual SMTExprRef mkBVNor(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector nand operation
  virtual SMTExprRef mkBVNand(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector unsigned less-than operation
  virtual SMTExprRef mkBVUlt(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector signed less-than operation
  virtual SMTExprRef mkBVSlt(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector unsigned greater-than operation
  virtual SMTExprRef mkBVUgt(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector signed greater-than operation
  virtual SMTExprRef mkBVSgt(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector unsigned less-equal-than operation
  virtual SMTExprRef mkBVUle(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector signed less-equal-than operation
  virtual SMTExprRef mkBVSle(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector unsigned greater-equal-than operation
  virtual SMTExprRef mkBVUge(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a bitvector signed greater-equal-than operation
  virtual SMTExprRef mkBVSge(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a boolean predicate that is true iff the infinitely-precise
  /// signed sum of LHS and RHS is not representable at the operands'
  /// bit-width. Equivalent to SMT-LIB's bvsaddo.
  virtual SMTExprRef mkBVSAddOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// Creates a boolean predicate that is true iff the infinitely-precise
  /// unsigned sum of LHS and RHS is not representable at the operands'
  /// bit-width. Equivalent to SMT-LIB's bvuaddo.
  virtual SMTExprRef mkBVUAddOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// Creates a boolean predicate that is true iff the infinitely-precise
  /// signed difference LHS - RHS is not representable at the operands'
  /// bit-width. Equivalent to SMT-LIB's bvssubo.
  virtual SMTExprRef mkBVSSubOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// Creates a boolean predicate that is true iff the infinitely-precise
  /// unsigned difference LHS - RHS is not representable at the operands'
  /// bit-width. Equivalent to SMT-LIB's bvusubo.
  virtual SMTExprRef mkBVUSubOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// Creates a boolean predicate that is true iff the infinitely-precise
  /// signed product of LHS and RHS is not representable at the operands'
  /// bit-width. Equivalent to SMT-LIB's bvsmulo.
  virtual SMTExprRef mkBVSMulOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// Creates a boolean predicate that is true iff the infinitely-precise
  /// unsigned product of LHS and RHS is not representable at the operands'
  /// bit-width. Equivalent to SMT-LIB's bvumulo.
  virtual SMTExprRef mkBVUMulOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// Creates a boolean predicate that is true iff signed division LHS / RHS
  /// overflows, i.e. LHS is the minimal signed value and RHS is -1.
  /// Equivalent to SMT-LIB's bvsdivo. Division by zero is not an overflow.
  virtual SMTExprRef mkBVSDivOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// Creates a boolean predicate that is true iff signed negation of Exp
  /// overflows, i.e. Exp is the minimal signed value. Equivalent to
  /// SMT-LIB's bvnego.
  virtual SMTExprRef mkBVNegOverflow(const SMTExprRef &Exp) = 0;

  /// Creates a boolean predicate that is true iff the infinitely-precise
  /// value LHS * 2^RHS is not representable at the operands' bit-width, with
  /// LHS read as signed (mkBVSShlOverflow) or unsigned (mkBVUShlOverflow) and
  /// RHS as an unsigned amount. An amount of at least the width overflows
  /// unless LHS is zero. This is the mathematical rule: it does not reject a
  /// negative LHS, which a C front end that treats that as undefined has to
  /// test itself. SMT-LIB has no such operator, so it is built from bvshl.
  virtual SMTExprRef mkBVSShlOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;
  virtual SMTExprRef mkBVUShlOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// Creates a boolean not operation
  virtual SMTExprRef mkNot(const SMTExprRef &Exp) = 0;

  /// Creates a boolean equality operation
  virtual SMTExprRef mkEqual(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a boolean implication operation
  virtual SMTExprRef mkImplies(const SMTExprRef &LHS,
                               const SMTExprRef &RHS) = 0;

  /// Creates a boolean and operation
  virtual SMTExprRef mkAnd(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a boolean or operation
  virtual SMTExprRef mkOr(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a boolean xor operation
  virtual SMTExprRef mkXor(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates an arithmetic unary minus operation.
  virtual SMTExprRef mkArithNeg(const SMTExprRef &Exp) = 0;

  /// Creates an arithmetic addition operation.
  virtual SMTExprRef mkArithAdd(const SMTExprRef &LHS,
                                const SMTExprRef &RHS) = 0;

  /// Creates an arithmetic subtraction operation.
  virtual SMTExprRef mkArithSub(const SMTExprRef &LHS,
                                const SMTExprRef &RHS) = 0;

  /// Creates an arithmetic multiplication operation.
  virtual SMTExprRef mkArithMul(const SMTExprRef &LHS,
                                const SMTExprRef &RHS) = 0;

  /// Creates an arithmetic division operation.
  virtual SMTExprRef mkArithDiv(const SMTExprRef &LHS,
                                const SMTExprRef &RHS) = 0;

  /// Creates an integer modulus operation.
  virtual SMTExprRef mkArithMod(const SMTExprRef &LHS,
                                const SMTExprRef &RHS) = 0;

  /// Creates an integer left-shift-by-constant operation.
  virtual SMTExprRef mkArithShl(const SMTExprRef &Exp, unsigned Amount) = 0;

  /// Creates an integer shift-left operation, equivalent to lhs * 2^rhs.
  /// Needs a native power with a symbolic exponent (Z3, cvc5, MathSAT); the
  /// Yices and SMT-LIB pipe backends abort here. Use the constant-amount
  /// overload there.
  virtual SMTExprRef mkArithShl(const SMTExprRef &LHS,
                                const SMTExprRef &RHS) = 0;

  /// Creates an arithmetic less-than operation.
  virtual SMTExprRef mkArithLt(const SMTExprRef &LHS,
                               const SMTExprRef &RHS) = 0;

  /// Creates an arithmetic greater-than operation.
  virtual SMTExprRef mkArithGt(const SMTExprRef &LHS,
                               const SMTExprRef &RHS) = 0;

  /// Creates an arithmetic less-than-or-equal operation.
  virtual SMTExprRef mkArithLe(const SMTExprRef &LHS,
                               const SMTExprRef &RHS) = 0;

  /// Creates an arithmetic greater-than-or-equal operation.
  virtual SMTExprRef mkArithGe(const SMTExprRef &LHS,
                               const SMTExprRef &RHS) = 0;

  /// Converts an integer expression to a real.
  virtual SMTExprRef mkInt2Real(const SMTExprRef &Exp) = 0;

  /// Converts an arithmetic expression to an integer via floor semantics.
  virtual SMTExprRef mkReal2Int(const SMTExprRef &Exp) = 0;

  /// Returns true iff an arithmetic expression denotes an integer.
  virtual SMTExprRef mkIsInt(const SMTExprRef &Exp) = 0;

  /// Converts an integer to a Width-bit bit-vector; the value is taken
  /// modulo 2^Width, so negative integers wrap to their two's-complement
  /// representation. Native on Z3, cvc5, and MathSAT; on backends without
  /// a native conversion (Yices, the SMT-LIB pipe) the result is a fresh
  /// bit-vector symbol constrained through the inverse direction, and
  /// that constraint lives at the current (push)/(pop) level — unlike
  /// mkIEEEFPToBV's tie, which is journalled and re-asserted after a pop
  /// because it states a definitional fact rather than an assumption.
  virtual SMTExprRef mkInt2BV(const SMTExprRef &Exp, unsigned Width) = 0;

  /// Converts a bit-vector to the integer it denotes: two's complement
  /// when IsSigned, the unsigned value in [0, 2^N) otherwise. Together
  /// with mkInt2BV this is the bridge for bitwise operations on integers
  /// (convert, apply the mkBV* operation, convert back).
  virtual SMTExprRef mkBV2Int(const SMTExprRef &Exp, bool IsSigned) = 0;

  /// Creates a boolean ite operation
  virtual SMTExprRef mkIte(const SMTExprRef &Cond, const SMTExprRef &T,
                           const SMTExprRef &F) = 0;

  /// Creates a bitvector sign extension operation, widening Exp by
  /// ExtraBits copies of its sign bit.
  virtual SMTExprRef mkBVSignExt(const SMTExprRef &Exp, unsigned ExtraBits) = 0;

  /// Creates a bitvector zero extension operation, widening Exp by
  /// ExtraBits leading zeroes.
  virtual SMTExprRef mkBVZeroExt(const SMTExprRef &Exp, unsigned ExtraBits) = 0;

  /// Creates a bitvector extract operation
  virtual SMTExprRef mkBVExtract(unsigned High, unsigned Low,
                                 const SMTExprRef &Exp) = 0;

  /// Creates a bitvector concat operation
  virtual SMTExprRef mkBVConcat(const SMTExprRef &LHS,
                                const SMTExprRef &RHS) = 0;

  /// Creates a bitvector reduction-or operation
  virtual SMTExprRef mkBVRedOr(const SMTExprRef &Exp) = 0;

  /// Creates a bitvector reduction-and operation
  virtual SMTExprRef mkBVRedAnd(const SMTExprRef &Exp) = 0;

  /// Creates a floating-point absolute operation
  virtual SMTExprRef mkFPAbs(const SMTExprRef &Exp) = 0;

  /// Creates a floating-point negation operation.
  /// `FlipSignBit` preserves the full IEEE encoding and only toggles the sign
  /// bit. `PreserveNaNPayload` follows the SMT floating-point standard and
  /// leaves NaNs unchanged.
  ///
  /// Both behaviors are honored under FPEncoding::BV, where an FP value is
  /// its bit pattern. On a native FP sort the two are indistinguishable: the
  /// backends treat NaNs as one equivalence class, so a NaN operand yields
  /// that solver's canonical NaN under either behavior, with the operand's
  /// payload and sign lost. Measured on Bitwuzla, CVC5, MathSAT and Z3.
  ///
  /// Use FPEncoding::BV when the NaN bit pattern matters. Routing a native
  /// operand through mkIEEEFPToBV does not help: that only returns exact
  /// bits for terms whose provenance Camada tracks, so the guarantee is
  /// lost again as soon as the result reaches a symbol or a model query.
  virtual SMTExprRef
  mkFPNeg(const SMTExprRef &Exp,
          FPNegBehavior Behavior = FPNegBehavior::FlipSignBit) = 0;

  /// Creates a floating-point isInfinite operation
  virtual SMTExprRef mkFPIsInfinite(const SMTExprRef &Exp) = 0;

  /// Creates a floating-point isNaN operation
  virtual SMTExprRef mkFPIsNaN(const SMTExprRef &Exp) = 0;

  /// Creates a floating-point isSubnormal operation
  virtual SMTExprRef mkFPIsSubnormal(const SMTExprRef &Exp) = 0;

  /// Creates a floating-point isNormal operation
  virtual SMTExprRef mkFPIsNormal(const SMTExprRef &Exp) = 0;

  /// Creates a floating-point isZero operation
  virtual SMTExprRef mkFPIsZero(const SMTExprRef &Exp) = 0;

  /// Creates a floating-point isNegative operation. True for negative
  /// numbers, -0 and -oo; false for NaN, which has no sign in SMT-LIB.
  virtual SMTExprRef mkFPIsNegative(const SMTExprRef &Exp) = 0;

  /// Creates a floating-point isPositive operation. True for positive
  /// numbers, +0 and +oo; false for NaN, which has no sign in SMT-LIB.
  virtual SMTExprRef mkFPIsPositive(const SMTExprRef &Exp) = 0;

  // NaN results, for every operation below that computes a value.
  //
  // Under FPEncoding::BV, where an FP value is its bit pattern, an
  // operation given a NaN operand returns *that operand's* NaN with the
  // significand's leading bit forced to 1: IEEE-754 recommends
  // propagating the payload (6.2) and requires the result be quiet
  // (6.2.3), so a signalling operand comes back quieted. With more than
  // one NaN operand the first wins. This follows hardware rather than
  // SMT-LIB, which has a single abstract NaN and says nothing about
  // payloads -- it matters when a formula reads the bits of a result, as
  // a C memory model does.
  //
  // An invalid operation on non-NaN operands (0/0, inf - inf, sqrt of a
  // negative) has no payload to carry and builds the canonical quiet NaN
  // (0x7FC00000 in binary32). mkFPAbs
  // keeps the payload and clears the sign without quieting, since
  // IEEE-754 treats it as a non-computational bit manipulation.
  // mkFPToFP moves the payload into the target format the way hardware
  // does: left-aligned, so narrowing drops its low bits.
  //
  // On a native FP sort none of this is observable: the backend has one
  // abstract NaN, so any NaN result reads back as its canonical pattern.

  /// Creates a floating-point multiplication operation
  virtual SMTExprRef mkFPMul(const SMTExprRef &LHS, const SMTExprRef &RHS,
                             const SMTExprRef &R) = 0;

  /// Creates a floating-point division operation
  virtual SMTExprRef mkFPDiv(const SMTExprRef &LHS, const SMTExprRef &RHS,
                             const SMTExprRef &R) = 0;

  /// Creates a floating-point remainder operation
  virtual SMTExprRef mkFPRem(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a floating-point addition operation
  virtual SMTExprRef mkFPAdd(const SMTExprRef &LHS, const SMTExprRef &RHS,
                             const SMTExprRef &R) = 0;

  /// Creates a floating-point subtraction operation
  virtual SMTExprRef mkFPSub(const SMTExprRef &LHS, const SMTExprRef &RHS,
                             const SMTExprRef &R) = 0;

  /// Creates a floating-point square root operation
  virtual SMTExprRef mkFPSqrt(const SMTExprRef &Exp, const SMTExprRef &R) = 0;

  /// Creates a floating-point fused-multiply add operation: round((x * y) + z)
  virtual SMTExprRef mkFPFMA(const SMTExprRef &X, const SMTExprRef &Y,
                             const SMTExprRef &Z, const SMTExprRef &R) = 0;

  /// Creates a floating-point less-than operation
  virtual SMTExprRef mkFPLt(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a floating-point greater-than operation
  virtual SMTExprRef mkFPGt(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a floating-point less-than-or-equal operation
  virtual SMTExprRef mkFPLe(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a floating-point greater-than-or-equal operation
  virtual SMTExprRef mkFPGe(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a floating-point equality operation
  virtual SMTExprRef mkFPEqual(const SMTExprRef &LHS,
                               const SMTExprRef &RHS) = 0;

  /// Creates a floating-point conversion from floating-point to floating-point
  /// operation
  virtual SMTExprRef mkFPToFP(const SMTExprRef &From, const SMTSortRef &To,
                              const SMTExprRef &R) = 0;

  /// Creates a floating-point conversion from signed bitvector to
  /// floating-point operation
  virtual SMTExprRef mkSBVToFP(const SMTExprRef &From, const SMTSortRef &To,
                               const SMTExprRef &R) = 0;

  /// Creates a floating-point conversion from unsigned bitvector to
  /// floating-point operation
  virtual SMTExprRef mkUBVToFP(const SMTExprRef &From, const SMTSortRef &To,
                               const SMTExprRef &R) = 0;

  /// Creates a floating-point conversion from floating-point to signed
  /// bitvector operation
  virtual SMTExprRef mkFPToSBV(const SMTExprRef &From, unsigned ToWidth) = 0;

  /// Creates a floating-point conversion from floating-point to unsigned
  /// bitvector operation
  virtual SMTExprRef mkFPToUBV(const SMTExprRef &From, unsigned ToWidth) = 0;

  /// Creates a floating-point conversion from floating-point to the closest
  /// integer, considering the rounding mode.
  virtual SMTExprRef mkFPToIntegral(const SMTExprRef &From,
                                    const SMTExprRef &R) = 0;

  // --- Fixed-point arithmetic (TR 18037-shaped, Camada-encoded over BV) ---
  //
  // No solver has a native fixed-point theory, so every operation below is
  // encoded over bit-vectors in the common layer and works on all backends.
  // A fixed-point value of width W with N fractional bits represents
  // raw / 2^N, two's complement when signed.
  //
  // Operands of the binary operations may have different fixed-point
  // formats: following TR 18037's usual arithmetic conversions, the
  // operation is computed in the common full-precision format (max integer
  // bits, max fractional bits, signed if either operand is signed) and the
  // arithmetic result carries that format. Comparisons scale-align the same
  // way and return Bool.
  //
  // Non-saturating overflow is undefined behavior in C; the mkFXP*Overflow
  // and mkFXPDivByZero predicates report exactly the UB conditions, and the
  // value produced by an operation is meaningful only under the negation of
  // its predicate.

  /// Creates a fixed-point sort. Width must be non-zero; FracBits <= Width
  /// for unsigned formats and FracBits < Width for signed formats (the sign
  /// bit is not a fraction bit).
  ///
  /// TR 18037 also permits formats with padding bits, which this triple
  /// cannot express. No mainstream Clang target uses them, so they are
  /// deliberately out of scope; supporting them would add a fourth sort
  /// parameter rather than require a redesign.
  virtual SMTSortRef mkFXPSort(unsigned Width, unsigned FracBits,
                               bool IsSigned) = 0;

  /// Creates a fixed-point constant from a two's-complement binary string
  /// (exact at any width; the string length must equal the sort width).
  virtual SMTExprRef mkFXPFromBin(const std::string &RawBits,
                                  const SMTSortRef &To) = 0;

  /// Reinterprets a bit-vector of matching width as a fixed-point value.
  virtual SMTExprRef mkFXPFromRawBV(const SMTExprRef &Exp,
                                    const SMTSortRef &To) = 0;

  /// Reinterprets a fixed-point value as its underlying raw bit-vector.
  virtual SMTExprRef mkFXPToRawBV(const SMTExprRef &Exp) = 0;

  /// Creates a fixed-point addition.
  virtual SMTExprRef mkFXPAdd(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a fixed-point subtraction.
  virtual SMTExprRef mkFXPSub(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a fixed-point negation.
  virtual SMTExprRef mkFXPNeg(const SMTExprRef &Exp) = 0;

  /// Creates a fixed-point multiplication. The exact product carries twice
  /// the fraction bits; Mode decides how the surplus is discarded.
  ///
  /// Pass FXPRM::TowardNegative to reproduce C, which truncates. A
  /// consumer cannot recover any other mode from that result: the bits
  /// that decide the rounding are gone once the product is narrowed, and
  /// 41% of Q4.4 products differ between truncation and nearest.
  virtual SMTExprRef mkFXPMul(const SMTExprRef &LHS, const SMTExprRef &RHS,
                              FXPRM Mode) = 0;

  /// Creates a fixed-point division, rounding the quotient per Mode.
  ///
  /// Pass FXPRM::TowardNegative to reproduce C: Clang's -ffixed-point
  /// floors, which the execution oracle pins (-0.5 / 0.75 gives
  /// -0.671875, not the -0.6640625 that truncation would give). No
  /// widening lets a consumer round differently after the fact — a
  /// quotient like 1/3 never terminates, so composing a wider divide with
  /// a narrowing step double-rounds.
  virtual SMTExprRef mkFXPDiv(const SMTExprRef &LHS, const SMTExprRef &RHS,
                              FXPRM Mode) = 0;

  /// Creates a fixed-point left shift by a concrete amount.
  virtual SMTExprRef mkFXPShl(const SMTExprRef &Exp, unsigned Amount) = 0;

  /// Creates a fixed-point right shift by a concrete amount (arithmetic for
  /// signed formats, logical for unsigned).
  virtual SMTExprRef mkFXPShr(const SMTExprRef &Exp, unsigned Amount) = 0;

  /// Creates a fixed-point less-than comparison (scale-aligned).
  virtual SMTExprRef mkFXPLt(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a fixed-point less-than-or-equal comparison (scale-aligned).
  virtual SMTExprRef mkFXPLe(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a fixed-point greater-than comparison (scale-aligned).
  virtual SMTExprRef mkFXPGt(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a fixed-point greater-than-or-equal comparison (scale-aligned).
  virtual SMTExprRef mkFXPGe(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  /// Creates a fixed-point equality (scale-aligned; use this instead of
  /// mkEqual whenever the operand formats may differ).
  virtual SMTExprRef mkFXPEqual(const SMTExprRef &LHS,
                                const SMTExprRef &RHS) = 0;

  /// True iff the exact sum overflows the common format of the operands.
  virtual SMTExprRef mkFXPAddOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// True iff the exact difference overflows the common format.
  virtual SMTExprRef mkFXPSubOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// True iff the exact product overflows the common format. Tested on the
  /// pre-rounding product, so exact results just outside the representable
  /// range are reported even when truncation would land on a boundary.
  virtual SMTExprRef mkFXPMulOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// True iff the exact quotient overflows the common format (pre-rounding,
  /// as with mkFXPMulOverflow). Division by zero is reported separately by
  /// mkFXPDivByZero, not here.
  virtual SMTExprRef mkFXPDivOverflow(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) = 0;

  /// True iff the divisor is zero (undefined behavior in C).
  virtual SMTExprRef mkFXPDivByZero(const SMTExprRef &RHS) = 0;

  /// True iff negation overflows: the minimum value for signed formats, any
  /// non-zero value for unsigned formats.
  virtual SMTExprRef mkFXPNegOverflow(const SMTExprRef &Exp) = 0;

  /// True iff the left shift discards significant bits (or changes the sign
  /// for signed formats).
  virtual SMTExprRef mkFXPShlOverflow(const SMTExprRef &Exp,
                                      unsigned Amount) = 0;

  // Saturating variants (TR 18037 `_Sat` types / the FX pragmas in SAT
  // state). Saturation is an operation property, not a sort property: a
  // `_Sat` type shares its representation with the plain type, so the
  // frontend picks the sat variant by expression type, mirroring LLVM's
  // fixed-point intrinsics. Saturating overflow is defined behavior —
  // results clamp to the format's min/max and there is no paired
  // predicate — but division by zero remains UB even for `_Sat` types, so
  // mkFXPDivSat still pairs with mkFXPDivByZero.

  /// Saturating fixed-point addition.
  virtual SMTExprRef mkFXPAddSat(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  /// Saturating fixed-point subtraction.
  virtual SMTExprRef mkFXPSubSat(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  /// Saturating fixed-point negation (unsigned formats clamp to zero for
  /// any non-zero operand; signed formats clamp the minimum to the max).
  virtual SMTExprRef mkFXPNegSat(const SMTExprRef &Exp) = 0;

  /// Saturating fixed-point multiplication.
  virtual SMTExprRef mkFXPMulSat(const SMTExprRef &LHS, const SMTExprRef &RHS,
                                 FXPRM Mode) = 0;

  /// Saturating fixed-point division. The value is meaningful only under
  /// the negation of mkFXPDivByZero.
  virtual SMTExprRef mkFXPDivSat(const SMTExprRef &LHS, const SMTExprRef &RHS,
                                 FXPRM Mode) = 0;

  /// Saturating fixed-point left shift.
  virtual SMTExprRef mkFXPShlSat(const SMTExprRef &Exp, unsigned Amount) = 0;

  // Runtime-amount shift variants: C allows `x << n` with a runtime n, so
  // each shift takes an Amount expression (a bit-vector of the operand's
  // width). The value is meaningful under Amount < Width — C's own shift
  // constraint, which the consumer's UB check guards; at or beyond the
  // width the SMT shift semantics (zero) apply.

  /// Left shift by a runtime amount.
  virtual SMTExprRef mkFXPShlExpr(const SMTExprRef &Exp,
                                  const SMTExprRef &Amount) = 0;

  /// Right shift by a runtime amount (arithmetic for signed formats).
  virtual SMTExprRef mkFXPShrExpr(const SMTExprRef &Exp,
                                  const SMTExprRef &Amount) = 0;

  /// True iff the runtime-amount left shift discards significant bits
  /// (or changes the sign for signed formats).
  virtual SMTExprRef mkFXPShlOverflowExpr(const SMTExprRef &Exp,
                                          const SMTExprRef &Amount) = 0;

  /// Saturating left shift by a runtime amount.
  virtual SMTExprRef mkFXPShlSatExpr(const SMTExprRef &Exp,
                                     const SMTExprRef &Amount) = 0;

  /// Converts between fixed-point formats (truncating on narrowing).
  virtual SMTExprRef mkFXPToFXP(const SMTExprRef &Exp, const SMTSortRef &To,
                                FXPRM Mode) = 0;

  /// True iff the value does not fit the target format of a mkFXPToFXP
  /// conversion.
  virtual SMTExprRef mkFXPToFXPOverflow(const SMTExprRef &Exp,
                                        const SMTSortRef &To, FXPRM Mode) = 0;

  /// Saturating fixed-point format conversion: out-of-range values clamp
  /// to the target format's min/max instead of being undefined.
  virtual SMTExprRef mkFXPToFXPSat(const SMTExprRef &Exp, const SMTSortRef &To,
                                   FXPRM Mode) = 0;

  /// Converts an integer bit-vector into a fixed-point value. SrcSigned is
  /// the signedness of the SOURCE integer type: it governs the value (C's
  /// int-to-fixed conversion converts the source value, so int8 0xFF is -1
  /// while uint8 0xFF is 255), independent of the target format's
  /// signedness, which only governs the representation.
  virtual SMTExprRef mkFXPFromBV(const SMTExprRef &Exp, bool SrcSigned,
                                 const SMTSortRef &To) = 0;

  /// Converts a fixed-point value to an integer bit-vector of the given
  /// width, rounding under Mode (FXPRM::TowardZero is the direction TR
  /// 18037 specifies for fixed-point to integer conversion).
  virtual SMTExprRef mkFXPToBV(const SMTExprRef &Exp, unsigned ToWidth,
                               FXPRM Mode) = 0;

  /// True iff the integer part rounded under Mode does not fit the target
  /// integer type's range: [0, 2^w-1] for an unsigned target,
  /// two's-complement bounds for a signed one. The plain mkFXPToBV needs
  /// no signedness parameter — its value bits are the integral part mod
  /// 2^w either way; only this range report and mkFXPToBVSat's clamp
  /// depend on the target's signedness.
  virtual SMTExprRef mkFXPToBVOverflow(const SMTExprRef &Exp, unsigned ToWidth,
                                       bool ToSigned, FXPRM Mode) = 0;

  /// Saturating fixed-point to integer conversion (round under Mode,
  /// then clamp to the TARGET integer type's range — a negative source
  /// clamps to zero for an unsigned target.
  virtual SMTExprRef mkFXPToBVSat(const SMTExprRef &Exp, unsigned ToWidth,
                                  bool ToSigned, FXPRM Mode) = 0;

  /// Rounds a fixed-point value to Digits fractional bits, keeping the
  /// same format (the low fraction bits become zero) — TR 18037's
  /// `roundfx`. Rounds to nearest, breaking ties per Tie, and saturates
  /// to the format's maximum when the rounding would carry past it.
  /// Digits >= the format's fraction width returns the value unchanged.
  virtual SMTExprRef mkFXPRound(const SMTExprRef &Exp, unsigned Digits,
                                FXPRM Tie) = 0;

  /// Absolute value — TR 18037's `absfx`. Saturates: the most negative
  /// value of a signed format has no positive counterpart, so it maps to
  /// the format's maximum rather than overflowing (LLVM libc's choice;
  /// the composition mkIte(mkFXPLt(x,0), mkFXPNeg(x), x) wraps there
  /// instead). Unsigned formats return the value unchanged.
  virtual SMTExprRef mkFXPAbs(const SMTExprRef &Exp) = 0;

  /// Count leading sign bits — TR 18037's `countlsfx`: the number of
  /// redundant copies of the sign bit, i.e. how far the value can be
  /// shifted left before it changes sign. Returns a bit-vector of
  /// ToWidth bits. The largest possible count is the number of counted
  /// bits — the format width for an unsigned format, one less for a
  /// signed one, since the sign bit itself is not redundant — and a
  /// ToWidth too narrow to hold that aborts rather than silently
  /// wrapping. For unsigned formats it counts leading zeros.
  virtual SMTExprRef mkFXPCountls(const SMTExprRef &Exp, unsigned ToWidth) = 0;

  /// Square root, correctly rounded to nearest with ties to even: the
  /// representable value closest to the true square root at the format's
  /// scale. Always representable — square root contracts on [0, max] for
  /// every format, so no saturation is possible.
  ///
  /// Nearest rather than toward zero because camada is meant to serve as
  /// an oracle: an implementation being checked against it should be
  /// compared with the exact answer, not with a floor that is up to one
  /// ulp below it. Nothing in TR 18037 pins the direction — the standard
  /// has no sqrtfx — so unlike the truncating conversions elsewhere in
  /// this API, which reproduce C's semantics deliberately, this one is
  /// free to be exact.
  ///
  /// This is the exact mathematical operation, NOT a reproduction of any
  /// library's `sqrtfx`. LLVM libc computes a Sollya-generated linear
  /// approximation refined by Newton steps and documents an error bound
  /// rather than correct rounding, and avr-libc has its own approximation
  /// with different error; the two do not agree bit-for-bit with each
  /// other or with this. A consumer verifying a program that calls a
  /// specific library's `sqrtfx` is reproducing that library's
  /// approximation error, which is not something a shared layer can bake
  /// in.
  ///
  /// Negative operands have no real square root; the result is zero for
  /// them. There is no paired predicate because the condition is just
  /// `x < 0` — a consumer that needs to assert it writes
  /// mkFXPLt(x, zero), which produces the same term.
  ///
  /// Mode selects the rounding. Nothing in TR 18037 pins a direction --
  /// the standard has no sqrtfx and the libc implementations are
  /// approximations that disagree with each other -- so no mode is "the C
  /// one"; pass a nearest mode for the exact answer, which is what an
  /// implementation checked against camada should be compared with. The
  /// operand is non-negative by construction, so TowardZero and
  /// TowardNegative coincide, as do the two non-even tie directions.
  virtual SMTExprRef mkFXPSqrt(const SMTExprRef &Exp, FXPRM Mode) = 0;

  /// Base-e exponential, correctly rounded to nearest with ties to even,
  /// saturating to the format's maximum where the true value does not fit
  /// and giving zero where it rounds below half an ulp — TR 18037's
  /// `expfx`. Like mkFXPSqrt this is the exact mathematical operation,
  /// not a reproduction of any library's approximation; LLVM libc's
  /// `exphk`/`expk` document a relative error bound rather than correct
  /// rounding, so this is what such a claim can be checked against.
  ///
  /// Supported only on the fixed-point formats C actually has an _Accum
  /// type for, and only those whose hardest-to-round input has been
  /// measured (see scripts/fxp_exp_bounds.txt): (16,7), (16,8), (32,15),
  /// (32,16), (64,31) and (64,32). Any other format aborts.
  ///
  /// The restriction is a property of the operation, not an omission.
  /// Correct rounding needs an intermediate wide enough to decide every
  /// rounding, which needs to know how close exp() ever lands to a
  /// halfway point, and that distance is established by an exhaustive
  /// sweep whose cost grows as 2^FracBits. Sweeping every 64-bit format
  /// would take on the order of 10^4 years, and no bound generalises
  /// between formats: both the sample spacing and the saturation cutoff
  /// move with the format. Every other fixed-point operation is exact
  /// algebra and works at any width.
  virtual SMTExprRef mkFXPExp(const SMTExprRef &Exp) = 0;

  /// Converts a fixed-point value to a floating-point value of the given
  /// sort, rounding once per R. C's fixed-to-float conversion rounds to
  /// nearest even: pass RM::ROUND_TO_EVEN (Clang's direction, pinned by
  /// the execution oracle). Always defined — every fixed-point range is
  /// tiny next to any floating-point range. R is the enum, not a
  /// rounding-mode expression: the encoding routes through an exact wide
  /// intermediate whose encoding it chooses internally (falling back to
  /// the BV encoder when the backend's native formats cannot hold the
  /// intermediate), so it mints the rounding-mode term itself.
  virtual SMTExprRef mkFXPToFP(const SMTExprRef &Exp, const SMTSortRef &To,
                               RM R) = 0;

  /// Converts a floating-point value to a fixed-point value, rounding
  /// under Mode (FXPRM::TowardZero is C's float-to-fixed direction, which
  /// differs from fixed-to-fixed narrowing's floor; both pinned by the
  /// execution oracle). The value is meaningful only under the negation of
  /// mkFPToFXPOverflow (out-of-range, infinity, and NaN stay UB in C).
  virtual SMTExprRef mkFPToFXP(const SMTExprRef &Exp, const SMTSortRef &To,
                               FXPRM Mode) = 0;

  /// True iff the float-to-fixed conversion is undefined: NaN, +-infinity,
  /// or the result rounded under Mode lies outside the target format's
  /// range.
  virtual SMTExprRef mkFPToFXPOverflow(const SMTExprRef &Exp,
                                       const SMTSortRef &To, FXPRM Mode) = 0;

  /// Saturating float-to-fixed conversion, defined for every input:
  /// out-of-range values and +-infinity clamp to the format's rails, NaN
  /// converts to 0 (Clang's choice for _Sat targets; the TR leaves it
  /// undefined).
  virtual SMTExprRef mkFPToFXPSat(const SMTExprRef &Exp, const SMTSortRef &To,
                                  FXPRM Mode) = 0;

  /// Creates an array select operation. It returns the element in position
  /// Index of Array.
  virtual SMTExprRef mkArraySelect(const SMTExprRef &Array,
                                   const SMTExprRef &Index) = 0;

  /// Creates an array store operation. It stores Element in position Index of
  /// Array.
  virtual SMTExprRef mkArrayStore(const SMTExprRef &Array,
                                  const SMTExprRef &Index,
                                  const SMTExprRef &Element) = 0;

  /// Creates a tuple value from the given elements.
  virtual SMTExprRef mkTuple(const std::vector<SMTExprRef> &Elements) = 0;

  /// Selects the element at Index from Tuple.
  virtual SMTExprRef mkTupleSelect(const SMTExprRef &Tuple, unsigned Index) = 0;

  /// Returns a tuple equal to Tuple except that the element at Index is
  /// replaced by Value; all other elements are unchanged. Index is a
  /// concrete index — symbolic field selection is deliberately not part
  /// of the API.
  virtual SMTExprRef mkTupleUpdate(const SMTExprRef &Tuple, unsigned Index,
                                   const SMTExprRef &Value) = 0;

  /// Applies a function symbol to arguments.
  virtual SMTExprRef mkApply(const SMTExprRef &Function,
                             const std::vector<SMTExprRef> &Args) = 0;

  /// Creates a universally quantified formula over Vars with Body.
  virtual SMTExprRef mkForall(const std::vector<SMTExprRef> &Vars,
                              const SMTExprRef &Body) = 0;

  /// Creates an existentially quantified formula over Vars with Body.
  virtual SMTExprRef mkExists(const std::vector<SMTExprRef> &Vars,
                              const SMTExprRef &Body) = 0;

  /// A model is available only from a check() or checkSatAssuming() that
  /// answered SAT, until the next solver mutation — addConstraint(),
  /// push(), pop(), reset() — or the next check. Every getter below
  /// reports InvalidUsage outside that window rather than reading
  /// whatever the backend happens to return; UNKNOWN is outside it,
  /// since most backends abort on a model query after one.

  /// If a model is available, returns the value of a given boolean symbol.
  ///
  /// On failure, returns an `SMTError` instead of aborting.
  virtual SMTResult<bool> getBool(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the value of a given bitvector
  /// symbol as a signed 64-bit int, interpreting the top bit as the sign.
  /// Widths above 64 do not fit and report InvalidUsage; getBVInBin is the
  /// exact path for any width.
  virtual SMTResult<int64_t> getBV(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the value of a given bitvector
  /// symbol as an unsigned 64-bit int. The counterpart to getBV for
  /// values whose top bit is set but which are not meant as negative;
  /// widths above 64 report InvalidUsage.
  virtual SMTResult<uint64_t> getBVUnsigned(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the value of a given bitvector
  /// symbol as a 2-complement form binary string.
  virtual SMTResult<std::string> getBVInBin(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the value of a given integer expression
  /// as a decimal string.
  virtual SMTResult<std::string> getInt(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the value of a given real expression
  /// as a rational numerator/denominator in decimal string form.
  virtual SMTResult<std::pair<std::string, std::string>>
  getRational(const SMTExprRef &Exp) = 0;

  /// Convenience method to get the numerator of a real expression value.
  virtual SMTResult<std::string> getRealNumerator(const SMTExprRef &Exp) = 0;

  /// Convenience method to get the denominator of a real expression value.
  virtual SMTResult<std::string> getRealDenominator(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the value of a given floating-point
  /// symbol as a binary string in the IEEE-754 format: 1 bit for the sign + N
  /// bits for the exponent + M bits for the significand.
  virtual SMTResult<std::string> getFPInBin(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the value of a given floating-point
  /// symbol as float. Requires the IEEE-754 binary32 format: 1 sign bit +
  /// 8 exponent bits + 23 stored significand bits. Any other format
  /// reports InvalidUsage rather than reinterpreting the bits; use
  /// getFPInBin for arbitrary formats.
  virtual SMTResult<float> getFP32(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the value of a given floating-point
  /// symbol as double. Requires the IEEE-754 binary64 format: 1 sign bit +
  /// 11 exponent bits + 52 stored significand bits. Any other format
  /// reports InvalidUsage rather than reinterpreting the bits; use
  /// getFPInBin for arbitrary formats.
  virtual SMTResult<double> getFP64(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the rounding mode a rounding-mode
  /// expression evaluates to. Rounding modes can be symbols (mkRMSort is
  /// public), so the mode a solver chose is part of the model.
  ///
  /// On failure, returns an `SMTError` instead of aborting.
  virtual SMTResult<RM> getRM(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the exact value of a given fixed-point
  /// expression.
  virtual SMTResult<FXPValue> getFXP(const SMTExprRef &Exp) = 0;

  /// If a model is available, returns the Expr in position Index of Array.
  /// Reports SMTError when the backend cannot answer the underlying model
  /// query, like the other model getters.
  virtual SMTResult<SMTExprRef> getArrayElement(const SMTExprRef &Array,
                                                const SMTExprRef &Index) = 0;

  /// If a model is available, returns the model's sparse representation of
  /// an array expression: the finite set of (index, element) entries the
  /// solver's model distinguishes, plus the default element every other
  /// index reads (see ArrayModel). The entry list is whatever finite shape
  /// the model uses — it is not an enumeration of the index space, and its
  /// size is unspecified. Backends without a walkable array model (STP
  /// symbol arrays, the SMT-LIB pipeline) return an UnsupportedOperation
  /// error.
  virtual SMTResult<ArrayModel> getArrayValues(const SMTExprRef &Array) = 0;

  /// Constructs an SMTExprRef from a boolean.
  virtual SMTExprRef mkBool(const bool b) = 0;

  /// Constructs an SMTExprRef from an integer.
  virtual SMTExprRef mkInt(int64_t v) = 0;

  /// Constructs an SMTExprRef from a base-10 integer string.
  virtual SMTExprRef mkInt(const std::string &v) = 0;

  /// Constructs an SMTExprRef from a real written as base-10 SMT-LIB numeral
  /// text.
  virtual SMTExprRef mkReal(const std::string &v) = 0;

  /// Constructs an SMTExprRef from an integral real.
  virtual SMTExprRef mkReal(int64_t v) = 0;

  /// Constructs an SMTExprRef from a rational real numerator/denominator.
  virtual SMTExprRef mkReal(int64_t num, int64_t den) = 0;

  /// Constructs an SMTExprRef from an integer in base 10 and its sort
  virtual SMTExprRef mkBVFromDec(const int64_t Int, const SMTSortRef &Sort) = 0;

  /// Convenience method to create a bitvector from an integer in base 10 and
  /// its bitwidth
  virtual SMTExprRef mkBVFromDec(const int64_t Int, unsigned BitWidth) = 0;

  /// Constructs an SMTExprRef from an integer in base 2 and its sort
  virtual SMTExprRef mkBVFromBin(const std::string &Int,
                                 const SMTSortRef &Sort) = 0;

  /// Convenience method to create a bitvector from an integer in base 2 and
  /// its bitwidth
  virtual SMTExprRef mkBVFromBin(const std::string &Int, unsigned BitWidth) = 0;

  /// Convenience method to create a bitvector from an integer in base 2
  virtual SMTExprRef mkBVFromBin(const std::string &Int) = 0;

  /// Creates a new symbol, given a name and a sort.
  ///
  /// A name belongs to one sort in the backend. The first sort a name is used
  /// with keeps it verbatim; using the same name with another sort creates a
  /// distinct symbol, which the backend (and so a dump, an SMT-LIB script or a
  /// solver-side model) sees as `__CAMADA_alias<N>_<name>`. Names starting
  /// with `__CAMADA_` are reserved for Camada's own encodings and are rejected.
  virtual SMTExprRef mkSymbol(const std::string &Name,
                              const SMTSortRef &Sort) = 0;

  /// Constructs a floating-point from a binary string, in the IEEE-754 format:
  /// 1 bit for the sign + N bits for the exponent + M bits for the significand
  virtual SMTExprRef mkFPFromBin(const std::string &FP, unsigned EWidth,
                                 FPEncoding Encoding) = 0;

  /// Constructs an SMTExprRef from a float. We assume the floating-point is
  /// using the IEEE-754 format: 1 bit for the sign + 8 bits for the exponent +
  /// 23 bits for the significand and 1 hidden bit in the significand
  virtual SMTExprRef mkFP32(const float Float, FPEncoding Encoding) = 0;

  /// Constructs an SMTExprRef from a double.  We assume the floating-point is
  /// using the IEEE-754 format: 1 bit for the sign + 11 bits for the exponent +
  /// 52 bits for the significand and 1 hidden bit in the significand
  virtual SMTExprRef mkFP64(const double Double, FPEncoding Encoding) = 0;

  /// Returns an appropriate floating-point rounding mode.
  virtual SMTExprRef mkRM(const RM &R, FPEncoding Encoding) = 0;

  /// Returns a NaN floating-point
  virtual SMTExprRef mkNaN(const bool Sgn, const unsigned ExpWidth,
                           const unsigned SigWidth, FPEncoding Encoding) = 0;

  /// Convenience method to create 32 bits long NaN
  virtual SMTExprRef mkNaN32(const bool Sgn, FPEncoding Encoding) = 0;

  /// Convenience method to create 64 bits long NaN
  virtual SMTExprRef mkNaN64(const bool Sgn, FPEncoding Encoding) = 0;

  /// Returns a Inf floating-point
  virtual SMTExprRef mkInf(const bool Sgn, const unsigned ExpWidth,
                           const unsigned SigWidth, FPEncoding Encoding) = 0;

  /// Convenience method to create 32 bits long Inf
  virtual SMTExprRef mkInf32(const bool Sgn, FPEncoding Encoding) = 0;

  /// Convenience method to create 64 bits long Inf
  virtual SMTExprRef mkInf64(const bool Sgn, FPEncoding Encoding) = 0;

  /// Creates an array and initializes all elements to InitValue, choosing
  /// the lowering automatically (see ConstArrayLowering::Auto).
  virtual SMTExprRef mkArrayConst(const SMTSortRef &IndexSort,
                                  const SMTExprRef &InitValue) = 0;

  /// Creates an array and initializes all elements to InitValue with an
  /// explicit lowering strategy.
  virtual SMTExprRef mkArrayConst(const SMTSortRef &IndexSort,
                                  const SMTExprRef &InitValue,
                                  ConstArrayLowering Lowering) = 0;

  /// Reinterpret a bitvector as a floating-point, using the IEEE format
  virtual SMTExprRef mkBVToIEEEFP(const SMTExprRef &Exp,
                                  const SMTSortRef &To) = 0;

  /// Reinterpret a floating-point as a bitvector, using the IEEE format.
  ///
  /// NaN caveat: the underlying operation (fp.to_ieee_bv) is
  /// underspecified for NaN inputs — the FP sort has a single NaN value
  /// while the bit-vector encoding has many NaN patterns, so no function
  /// out of the sort can recover which pattern produced a NaN, and a
  /// backend may answer with any of them. Camada compensates where it can
  /// PROVE the bits: when Exp was built by mkBVToIEEEFP or an FP-constant
  /// constructor, or a top-level asserted equality ties it to such a
  /// term, the original bit pattern is returned exactly (a term-level
  /// rewrite, uniform across backends, exact for round-trips like
  /// byte-level memory models). The trade: with that rewrite the result
  /// is a function of the TERM's provenance, not only of the FP value —
  /// two value-equal NaN terms may report different patterns, which is
  /// C's memory semantics rather than SMT-LIB's functional one.
  ///
  /// IMPORTANT: a term whose provenance camada cannot prove falls back to
  /// the underspecified backend operation SILENTLY — there is no
  /// diagnostic. Callers that need unconditional bit-exactness must use
  /// FPEncoding::BV, where FP values ARE their bit patterns.
  ///
  /// The fallback is nevertheless FUNCTIONALLY CONSISTENT on every
  /// backend: value-equal FP terms report equal bits. Z3 and MathSAT get
  /// this from their native fp->bv primitives; backends without one
  /// (bitwuzla, cvc5, the SMT-LIB pipeline) emulate the primitive as a
  /// per-sort uninterpreted function tied per-term by `to_fp(fn(x)) == x`,
  /// so functional congruence provides the same guarantee. The tie is a
  /// definitional fact re-asserted across (pop), so the result stays
  /// meaningful at any nesting level.
  virtual SMTExprRef mkIEEEFPToBV(const SMTExprRef &Exp) = 0;

  /// Check if the constraints are satisfiable
  virtual CheckResult check() = 0;

  /// Why the last check returned CheckResult::UNKNOWN.
  ///
  /// Valid right after check() or checkSatAssuming() answered UNKNOWN;
  /// any other time it reports UnknownReason::NotApplicable. The
  /// distinction matters because UNKNOWN covers both "no answer for this
  /// formula" and "the query never ran" -- a consumer that retries with a
  /// longer limit wants Timeout, and one that should stop wants
  /// BackendError or ProtocolError.
  ///
  /// Backends differ in how much they can tell apart: a timeout Camada
  /// imposed itself is always known, while a solver that reports only
  /// "unknown" is reported as Incomplete.
  virtual UnknownReason reasonUnknown() const = 0;

  /// What the backend said about the failure behind reasonUnknown(), when it
  /// said anything (the text of a Z3 exception, for instance); empty
  /// otherwise, and always when reasonUnknown() is NotApplicable. Diagnostic
  /// only: the wording is the backend's own.
  virtual std::string reasonUnknownDetail() const = 0;

  /// Set a wall-clock time limit, in milliseconds, applied to each
  /// subsequent check() or checkSatAssuming() individually; 0 removes the
  /// limit. A check that hits the limit returns CheckResult::UNKNOWN and
  /// leaves the solver usable. The limit persists across reset(). Returns
  /// false when the backend cannot enforce time limits — the limit is
  /// then ignored. Equivalently queryable up front as
  /// supports(SolverFeature::Timeouts).
  virtual bool setTimeout(uint64_t Milliseconds) = 0;

  /// Check if the constraints conjoined with the given boolean assumptions
  /// are satisfiable. The assumptions are only active for this query: they
  /// have no effect on the satisfiability of later checks. (Backends whose
  /// native API only accepts literals lower compound assumptions through
  /// fresh activation literals, which is observable in dump() output.)
  virtual CheckResult
  checkSatAssuming(const std::vector<SMTExprRef> &Assumptions) = 0;

  /// Returns the subset of the assumptions the solver used to derive
  /// unsatisfiability. Only valid right after a checkSatAssuming() call
  /// that returned UNSAT: any solver mutation (addConstraint, push, pop,
  /// reset) or later check invalidates the result, and querying it then is
  /// an error. Backends reporting
  /// supports(SolverFeature::UnsatAssumptions) == false return an
  /// UnsupportedOperation error.
  virtual SMTResult<std::vector<SMTExprRef>> getUnsatAssumptions() = 0;

  /// Reset the solver and remove all constraints.
  virtual void reset() = 0;

  /// Replace the backend's solver instance with a fresh one, keeping every
  /// term and sort built so far valid. The new instance starts at scope 0
  /// with none of the caller's constraints: the scope depth, the model and
  /// the unsat assumptions are reset, and the caller asserts again whatever
  /// it still needs. Camada asserts its own facts again (lazy and Ackermann
  /// array axioms, fp-to-bits ties, rounding-mode bounds), and every scope-0
  /// equality mkIEEEFPToBV has used to rewrite a term, since those rewrites
  /// stay in effect. The options and the timeout carry over. Backends reporting
  /// supports(SolverFeature::Renew) == false abort.
  virtual void renew() = 0;

  /// Create a new assertion scope.
  virtual void push(unsigned nscopes = 1) = 0;

  /// Pop one or more assertion scopes.
  virtual void pop(unsigned nscopes = 1) = 0;

  /// Returns whether this backend implements the given feature. See the
  /// SolverFeature enumerators for what each bit covers.
  ///
  /// This reports what the backend is *capable* of, not how this instance
  /// was configured. A backend that makes unsat-assumption tracking opt-in
  /// still reports SolverFeature::UnsatAssumptions; ask
  /// produceUnsatAssumptions() whether this solver has it enabled. The one
  /// exception is a theory the backend's context is built without: Yices
  /// reports SolverFeature::IntRealArithmetic only for a solver created with a
  /// logic that includes arithmetic.

  virtual bool supports(SolverFeature Feature) const = 0;

  // --- Creation-time options, as this solver was constructed with ---
  //
  // The counterpart to supports(): that answers what the backend can do,
  // these answer what was asked of it. A field the backend cannot act on
  // is reported back unchanged -- see SolverConfig for which apply where.

  /// Array encoding (SolverConfig::Arrays).
  virtual ArrayEncoding arrayMode() const = 0;

  /// Tuple lowering (SolverConfig::Tuples). Only reaches a decision on
  /// backends with native datatypes -- ask supports(NativeTuples) whether
  /// this backend has them. Ackermann arrays also force the Camada
  /// lowering regardless of this setting.
  virtual TupleEncoding tupleMode() const = 0;

  /// Whether core production was requested (SolverConfig::
  /// UseUnsatAssumptions). Backends whose engine must opt in at creation
  /// report cores only when this is true, even though
  /// supports(UnsatAssumptions) reports the capability either way.
  virtual bool produceUnsatAssumptions() const = 0;

  /// Caller-chosen logic (SolverConfig::Logic); empty when the backend
  /// keeps its own default.
  virtual const std::string &logic() const = 0;

  /// Returns the solver name and version
  virtual std::string getSolverNameAndVersion() const = 0;

  /// Which backend this is. Compare against this rather than parsing
  /// getSolverNameAndVersion(), whose text is for humans.
  virtual SolverKind getSolverKind() const = 0;

  /// Dump the asserted formula, to stderr or into Out.
  ///
  /// Most backends emit an SMT-LIB script: declarations for every symbol the
  /// assertions mention, each assertion wrapped in (assert ...), and a
  /// trailing (check-sat). No (set-logic ...) is emitted, because Camada does
  /// not track the fragment a formula ended up in and will not invent one; a
  /// consumer replaying the script against a solver that demands the command
  /// has to prepend the logic it wants.
  ///
  /// Two backends print their own language instead, because their API offers
  /// no SMT-LIB writer: Yices prints Yices syntax ((bitvector 8), 0b0111,
  /// bv-add, arrays as functions) and STP prints the CVC language. Those
  /// dumps are for reading and for replaying against that same solver, not
  /// for feeding to another one. Use the SMT-LIB backend for a portable
  /// script.
  virtual void dump() = 0;
  virtual void dump(std::string &Out) = 0;

  /// Writes the current model in the backend's own syntax, which differs
  /// per backend and is meant for diagnostics rather than parsing.
  ///
  /// Writes nothing when there is no model to report -- outside the
  /// availability window described above, or when the model binds no
  /// symbol -- so an empty result is the "no model" signal, the same
  /// condition on which the getters report InvalidUsage.
  virtual void dumpModel() = 0;
  virtual void dumpModel(std::string &Out) = 0;
};

/// Unique pointer for SMTSolvers.
using SMTSolverRef = std::unique_ptr<SMTSolver>;

/// Convenience method to create a Z3Solver object. See SolverConfig for
/// the construction-frozen options (Arrays, Tuples).
SMTSolverRef createZ3Solver(const SolverConfig &Config = {});

/// Convenience method to create a MathSATSolver object. See SolverConfig
/// for the construction-frozen options (Arrays, Logic).
SMTSolverRef createMathSATSolver(const SolverConfig &Config = {});

/// Convenience method to create a CVC5Solver object. See SolverConfig for
/// the construction-frozen options (Arrays, Tuples, UnsatAssumptions).
SMTSolverRef createCVC5Solver(const SolverConfig &Config = {});

/// Convenience method to create a BitwuzlaSolver object. See SolverConfig
/// for the construction-frozen options (Arrays, UnsatAssumptions).
SMTSolverRef createBitwuzlaSolver(const SolverConfig &Config = {});

/// Convenience method to create a YicesSolver object. See SolverConfig
/// for the construction-frozen options (Arrays, Logic).
SMTSolverRef createYicesSolver(const SolverConfig &Config = {});

/// Convenience method to create a STPSolver object. See SolverConfig for
/// the construction-frozen options (Arrays; Ackermann mode keeps arrays
/// out of STP entirely, replacing its non-extensional array theory).
SMTSolverRef createSTPSolver(const SolverConfig &Config = {});

/// Create an SMT-LIB-backed solver that drives an external solver process.
///
/// The child is spawned with `execvp(Argv[0], Argv)`. Argv[0] is the solver
/// binary (path or PATH-resolvable name); subsequent entries are passed
/// verbatim as separate argv entries. No shell is involved, so spaces,
/// quotes, and other shell metacharacters in any entry carry no special
/// meaning — safe to use with paths/arguments coming from configuration,
/// environment, or other untrusted sources.
///
/// Examples:
///   createSMTLIBSolver({"z3", "-in"})
///   createSMTLIBSolver({"cvc5", "--lang", "smt2", "--incremental"})
///   createSMTLIBSolver({"/path/to/solver", "--some-flag"})
///
/// The child must speak standard SMT-LIB on stdin/stdout. Camada sends
/// `(set-option :print-success true)` to it at startup, so any solver that
/// honors that contract works.
/// Returns an `SMTError` rather than a solver when the child cannot be
/// started -- the host is out of file descriptors or process slots. That is
/// an environment failure a caller can act on (retry, fall back to another
/// backend), unlike the caller errors elsewhere in this API, which abort.
/// A child that starts and then misbehaves is reported per operation, not
/// here: execvp failure surfaces on the first exchange, since the fork
/// itself succeeds.
SMTResult<SMTSolverRef> createSMTLIBSolver(const std::vector<std::string> &Argv,
                                           const SolverConfig &Config = {});

/// Same as `createSMTLIBSolver(Argv)` but also tees the emitted SMT-LIB
/// script to OutputPath (or stdout if OutputPath is "-") for offline
/// reproduction.
SMTResult<SMTSolverRef> createSMTLIBSolver(const std::vector<std::string> &Argv,
                                           const std::string &OutputPath,
                                           const SolverConfig &Config = {});

} // namespace camada

#endif
