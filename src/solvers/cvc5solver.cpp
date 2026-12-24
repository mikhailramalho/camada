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

#if SOLVER_CVC5_ENABLED

#include "cvc5solver.h"
#include "../camada.h"
#include "../camadaerrors.h"

#include <algorithm>
#include <cassert>
#include <cvc5/cvc5_kind.h>
#include <cvc5/cvc5_types.h>
#include <optional>
#include <set>
#include <tuple>
#include <utility>
#include <vector>

namespace camada {

namespace {

static inline void parseCVC5RationalValue(const std::string &Value,
                                          std::string &Num, std::string &Den) {
  const auto slash = Value.find('/');
  if (slash == std::string::npos) {
    Num = Value;
    Den = "1";
    return;
  }
  Num = Value.substr(0, slash);
  Den = Value.substr(slash + 1);
}

} // namespace

unsigned CVC5Sort::getWidthFromSolver() const {
  if (isTupleSort())
    return 0;

  if (Sort.isBitVector()) {
    cvc5::Sort bvType = static_cast<cvc5::Sort>(Sort);
    return bvType.getBitVectorSize();
  }

  if (Sort.isBoolean())
    return 1;

  if (Sort.isInteger() || Sort.isReal())
    return 0;

  if (Sort.isRoundingMode())
    return 3;

  assert(Sort.isFloatingPoint());
  cvc5::Sort fpType = static_cast<cvc5::Sort>(Sort);
  return fpType.getFloatingPointExponentSize() +
         fpType.getFloatingPointSignificandSize();
}

void CVC5Sort::dump(std::string &Out) const {
  Out = Sort.toString();
  Out += "\n";
}

bool CVC5Expr::equal_to(SMTExpr const &Other) const {
  if (Sort != Other.Sort || Other.getBackendKind() != getBackendKind())
    return false;
  return (Expr == static_cast<const CVC5Expr &>(Other).Expr);
}

void CVC5Expr::dump(std::string &Out) const {
  Out = Expr.toString();
  Out += "\n";
}

CVC5Solver::CVC5Solver(const SolverConfig &Config)
    : SMTSolverImpl(Config, SMTBackendKind::CVC5),
      Context(std::in_place, Terms) {
  Context->setOption("arrays-exp", "true");
  Context->setOption("produce-models", "true");
  Context->setOption("produce-assertions", "true");
  // Tracking which assumptions participate in a refutation slows every
  // check, so core production is opt-in (true at
  // construction) and the default context stays fast.
  if (produceUnsatAssumptions())
    Context->setOption("produce-unsat-assumptions", "true");
  initializeCommonSingletons();
}

// Context (cvc5::Solver) and Terms (cvc5::TermManager) are RAII value members;
// their destructors release the underlying cvc5 resources after this body
// returns, so only invalidateGeneratedObjects() is needed here to honor the
// SMTSolverImpl teardown contract before backend resources go away.
CVC5Solver::~CVC5Solver() { invalidateGeneratedObjects(); }

void CVC5Solver::addConstraintImpl(const SMTExprRef &Exp) {
  Context->assertFormula(toSolverExpr<CVC5Expr>(*Exp).Expr);
}

SMTExprRef CVC5Solver::rewrapExprImpl(const SMTExpr &Exp,
                                      const SMTSortRef &Sort,
                                      SMTExprKind Kind) {
  const auto &Wrapped = toSolverExpr<CVC5Expr>(Exp);
  return makeExprRef<CVC5Expr>(Kind, Wrapped.Context, Sort, Wrapped.Expr);
}

SMTSortRef CVC5Solver::mkBoolSortImpl() {
  return makeSortRef<CVC5Sort>(CVC5Sort(SMTSortKind::Bool, &*Context,
                                        Terms.getBooleanSort(),
                                        SMTSort::ScalarSortData{1}));
}

SMTSortRef CVC5Solver::mkIntSortImpl() {
  return makeSortRef<CVC5Sort>(
      CVC5Sort(SMTSortKind::Int, &*Context, Terms.getIntegerSort()));
}

SMTSortRef CVC5Solver::mkRealSortImpl() {
  return makeSortRef<CVC5Sort>(
      CVC5Sort(SMTSortKind::Real, &*Context, Terms.getRealSort()));
}

SMTSortRef CVC5Solver::mkBVSortImpl(unsigned BitWidth) {
  return makeSortRef<CVC5Sort>(CVC5Sort(SMTSortKind::BV, &*Context,
                                        Terms.mkBitVectorSort(BitWidth),
                                        SMTSort::ScalarSortData{BitWidth}));
}

SMTSortRef CVC5Solver::mkRMSortImpl() {
  return makeSortRef<CVC5Sort>(CVC5Sort(SMTSortKind::RM, &*Context,
                                        Terms.getRoundingModeSort(),
                                        SMTSort::ScalarSortData{3}));
}

SMTSortRef CVC5Solver::mkFPSortImpl(const unsigned ExpWidth,
                                    const unsigned SigWidth) {
  return makeSortRef<CVC5Sort>(CVC5Sort(
      SMTSortKind::FP, &*Context,
      Terms.mkFloatingPointSort(ExpWidth, SigWidth + 1),
      SMTSort::FPSortData{ExpWidth + SigWidth + 1, ExpWidth, SigWidth}));
}

SMTSortRef CVC5Solver::mkBVFPSortImpl(const unsigned ExpWidth,
                                      const unsigned SigWidth) {
  return makeSortRef<CVC5Sort>(CVC5Sort(
      SMTSortKind::BVFP, &*Context,
      Terms.mkBitVectorSort(ExpWidth + SigWidth + 1),
      SMTSort::FPSortData{ExpWidth + SigWidth + 1, ExpWidth, SigWidth}));
}

SMTSortRef CVC5Solver::mkFXPSortImpl(unsigned Width, unsigned FracBits,
                                     bool IsSigned) {
  return makeSortRef<CVC5Sort>(
      CVC5Sort(SMTSortKind::FXP, &*Context, Terms.mkBitVectorSort(Width),
               SMTSort::FXPSortData{Width, FracBits, IsSigned}));
}

SMTSortRef CVC5Solver::mkBVRMSortImpl() {
  return makeSortRef<CVC5Sort>(CVC5Sort(SMTSortKind::BVRM, &*Context,
                                        Terms.mkBitVectorSort(3),
                                        SMTSort::ScalarSortData{3}));
}

SMTSortRef CVC5Solver::mkArraySortImpl(const SMTSortRef &IndexSort,
                                       const SMTSortRef &ElemSort) {
  return makeSortRef<CVC5Sort>(
      CVC5Sort(SMTSortKind::Array, &*Context,
               Terms.mkArraySort(toSolverSort<CVC5Sort>(*IndexSort).Sort,
                                 toSolverSort<CVC5Sort>(*ElemSort).Sort),
               SMTSort::ArraySortData{IndexSort, ElemSort}));
}

SMTSortRef
CVC5Solver::mkFunctionSortImpl(const std::vector<SMTSortRef> &DomainSorts,
                               const SMTSortRef &CodomainSort) {
  std::vector<cvc5::Sort> Domain;
  Domain.reserve(DomainSorts.size());
  for (const auto &Sort : DomainSorts)
    Domain.push_back(toSolverSort<CVC5Sort>(*Sort).Sort);
  return makeSortRef<CVC5Sort>(CVC5Sort(
      SMTSortKind::Function, &*Context,
      Terms.mkFunctionSort(Domain, toSolverSort<CVC5Sort>(*CodomainSort).Sort),
      SMTSort::FunctionSortData{DomainSorts, CodomainSort}));
}

SMTSortRef
CVC5Solver::mkTupleSortImpl(const std::vector<SMTSortRef> &ElementSorts) {
  std::vector<cvc5::Sort> Elements;
  Elements.reserve(ElementSorts.size());
  for (const auto &Sort : ElementSorts)
    Elements.push_back(toSolverSort<CVC5Sort>(*Sort).Sort);
  return makeSortRef<CVC5Sort>(CVC5Sort(SMTSortKind::Tuple, &*Context,
                                        Terms.mkTupleSort(Elements),
                                        SMTSort::TupleSortData{ElementSorts}));
}

SMTExprRef CVC5Solver::mkBVNegImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVNeg, &*Context, Exp->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_NEG,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkBVNotImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVNot, &*Context, Exp->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_NOT,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkNotImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Not, &*Context, Exp->Sort,
      Terms.mkTerm(cvc5::Kind::NOT, {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkArithNegImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithNeg, &*Context, Exp->Sort,
      Terms.mkTerm(cvc5::Kind::NEG, {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkInt2RealImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Int2Real, &*Context, mkRealSort(),
      Terms.mkTerm(cvc5::Kind::TO_REAL, {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkReal2IntImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Real2Int, &*Context, mkIntSort(),
      Terms.mkTerm(cvc5::Kind::TO_INTEGER,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkIsIntImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::IsInt, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::IS_INTEGER,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkInt2BVImpl(const SMTExprRef &Exp, unsigned Width) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Int2BV, &*Context, mkBVSort(Width),
      Terms.mkTerm(Terms.mkOp(cvc5::Kind::INT_TO_BITVECTOR, {Width}),
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkBV2IntImpl(const SMTExprRef &Exp, bool IsSigned) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BV2Int, &*Context, mkIntSort(),
      Terms.mkTerm(IsSigned ? cvc5::Kind::BITVECTOR_SBV_TO_INT
                            : cvc5::Kind::BITVECTOR_UBV_TO_INT,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkBVAddImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVAdd, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_ADD,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVSubImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVSub, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_SUB,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVMulImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVMul, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_MULT,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVSRemImpl(const SMTExprRef &LHS,
                                    const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVSRem, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_SREM,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVURemImpl(const SMTExprRef &LHS,
                                    const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVURem, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_UREM,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVSDivImpl(const SMTExprRef &LHS,
                                    const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVSDiv, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_SDIV,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVUDivImpl(const SMTExprRef &LHS,
                                    const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVUDiv, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_UDIV,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVShlImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVShl, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_SHL,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVAshrImpl(const SMTExprRef &LHS,
                                    const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVAshr, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_ASHR,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVLshrImpl(const SMTExprRef &LHS,
                                    const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVLshr, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_LSHR,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVXorImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVXor, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_XOR,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVOrImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVOr, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_OR,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVAndImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVAnd, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_AND,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVXnorImpl(const SMTExprRef &LHS,
                                    const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVXnor, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_XNOR,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVNorImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVNor, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_NOR,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVNandImpl(const SMTExprRef &LHS,
                                    const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVNand, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::BITVECTOR_NAND,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVUltImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVUlt, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_ULT,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVSltImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVSlt, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_SLT,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVUgtImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVUgt, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_UGT,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVSgtImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVSgt, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_SGT,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVUleImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVUle, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_ULE,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVSleImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVSle, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_SLE,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVUgeImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVUge, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_UGE,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVSgeImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVSge, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_SGE,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVAddOverflowImpl(const SMTExprRef &LHS,
                                           const SMTExprRef &RHS,
                                           bool IsSigned) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVAddOverflow, &*Context, mkBoolSort(),
      Terms.mkTerm(IsSigned ? cvc5::Kind::BITVECTOR_SADDO
                            : cvc5::Kind::BITVECTOR_UADDO,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVSubOverflowImpl(const SMTExprRef &LHS,
                                           const SMTExprRef &RHS,
                                           bool IsSigned) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVSubOverflow, &*Context, mkBoolSort(),
      Terms.mkTerm(IsSigned ? cvc5::Kind::BITVECTOR_SSUBO
                            : cvc5::Kind::BITVECTOR_USUBO,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVMulOverflowImpl(const SMTExprRef &LHS,
                                           const SMTExprRef &RHS,
                                           bool IsSigned) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVMulOverflow, &*Context, mkBoolSort(),
      Terms.mkTerm(IsSigned ? cvc5::Kind::BITVECTOR_SMULO
                            : cvc5::Kind::BITVECTOR_UMULO,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVSDivOverflowImpl(const SMTExprRef &LHS,
                                            const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVSDivOverflow, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_SDIVO,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkBVNegOverflowImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVNegOverflow, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_NEGO,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkImpliesImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Implies, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::IMPLIES, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                         toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkAndImpl(const SMTExprRef &LHS, const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::And, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::AND, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                     toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkOrImpl(const SMTExprRef &LHS, const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Or, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::OR, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkXorImpl(const SMTExprRef &LHS, const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Xor, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::XOR, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                     toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArithAddImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithAdd, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::ADD, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                     toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArithSubImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithSub, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::SUB, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                     toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArithMulImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithMul, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::MULT, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                      toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArithDivImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  // cvc5 splits division by operand type: DIVISION is Real-only, and Int
  // operands need INTS_DIVISION. Both leave division by zero undefined,
  // matching SMT-LIB `/` and `div`.
  const cvc5::Kind Op =
      LHS->Sort->isIntSort() ? cvc5::Kind::INTS_DIVISION : cvc5::Kind::DIVISION;
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithDiv, &*Context, LHS->Sort,
      Terms.mkTerm(Op, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                        toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArithLtImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithLt, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::LT, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArithGtImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithGt, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::GT, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArithLeImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithLe, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::LEQ, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                     toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArithGeImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithGe, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::GEQ, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                     toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkEqualImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Equal, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::EQUAL, {toSolverExpr<CVC5Expr>(*LHS).Expr,
                                       toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArithModImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithMod, &*Context, mkIntSort(),
      Terms.mkTerm(cvc5::Kind::INTS_MODULUS,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArithShlImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArithShl, &*Context, mkIntSort(),
      Terms.mkTerm(cvc5::Kind::MULT,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    Terms.mkTerm(cvc5::Kind::POW,
                                 {Terms.mkInteger(2),
                                  toSolverExpr<CVC5Expr>(*RHS).Expr})}));
}

SMTExprRef CVC5Solver::mkIteImpl(const SMTExprRef &Cond, const SMTExprRef &T,
                                 const SMTExprRef &F) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Ite, &*Context, T->Sort,
      Terms.mkTerm(cvc5::Kind::ITE, {toSolverExpr<CVC5Expr>(*Cond).Expr,
                                     toSolverExpr<CVC5Expr>(*T).Expr,
                                     toSolverExpr<CVC5Expr>(*F).Expr}));
}

SMTExprRef CVC5Solver::mkBVSignExtImpl(const SMTExprRef &Exp,
                                       unsigned ExtraBits) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVSignExt, &*Context, mkBVSort(ExtraBits + Exp->getWidth()),
      Terms.mkTerm(Terms.mkOp(cvc5::Kind::BITVECTOR_SIGN_EXTEND, {ExtraBits}),
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkBVZeroExtImpl(const SMTExprRef &Exp,
                                       unsigned ExtraBits) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVZeroExt, &*Context, mkBVSort(ExtraBits + Exp->getWidth()),
      Terms.mkTerm(Terms.mkOp(cvc5::Kind::BITVECTOR_ZERO_EXTEND, {ExtraBits}),
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkBVExtractImpl(unsigned High, unsigned Low,
                                       const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVExtract, &*Context, mkBVSort(High - Low + 1),
      Terms.mkTerm(Terms.mkOp(cvc5::Kind::BITVECTOR_EXTRACT, {High, Low}),
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkBVConcatImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVConcat, &*Context,
      mkBVSort(LHS->getWidth() + RHS->getWidth()),
      Terms.mkTerm(cvc5::Kind::BITVECTOR_CONCAT,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkArraySelectImpl(const SMTExprRef &Array,
                                         const SMTExprRef &Index) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArraySelect, &*Context, Array->Sort->getElementSort(),
      Terms.mkTerm(cvc5::Kind::SELECT, {toSolverExpr<CVC5Expr>(*Array).Expr,
                                        toSolverExpr<CVC5Expr>(*Index).Expr}));
}

SMTExprRef CVC5Solver::mkArrayStoreImpl(const SMTExprRef &Array,
                                        const SMTExprRef &Index,
                                        const SMTExprRef &Element) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArrayStore, &*Context, Array->Sort,
      Terms.mkTerm(cvc5::Kind::STORE, {toSolverExpr<CVC5Expr>(*Array).Expr,
                                       toSolverExpr<CVC5Expr>(*Index).Expr,
                                       toSolverExpr<CVC5Expr>(*Element).Expr}));
}

SMTExprRef CVC5Solver::mkTupleImpl(const std::vector<SMTExprRef> &Elements) {
  std::vector<cvc5::Term> TupleTerms;
  TupleTerms.reserve(Elements.size());
  std::vector<SMTSortRef> ElementSorts;
  ElementSorts.reserve(Elements.size());
  for (const auto &Element : Elements) {
    TupleTerms.push_back(toSolverExpr<CVC5Expr>(*Element).Expr);
    ElementSorts.push_back(Element->Sort);
  }
  SMTSortRef TupleSort = mkTupleSort(ElementSorts);
  return makeExprRef<CVC5Expr>(SMTExprKind::TupleConst, &*Context, TupleSort,
                               Terms.mkTuple(TupleTerms));
}

SMTExprRef CVC5Solver::mkTupleSelectImpl(const SMTExprRef &Tuple,
                                         unsigned Index) {
  cvc5::Datatype dt = toSolverSort<CVC5Sort>(*Tuple->Sort).Sort.getDatatype();
  cvc5::Term selector = dt[0][Index].getTerm();
  return makeExprRef<CVC5Expr>(
      SMTExprKind::TupleSelect, &*Context,
      Tuple->Sort->getTupleElementSorts()[Index],
      Terms.mkTerm(cvc5::Kind::APPLY_SELECTOR,
                   {selector, toSolverExpr<CVC5Expr>(*Tuple).Expr}));
}

SMTExprRef CVC5Solver::mkApplyImpl(const SMTExprRef &Function,
                                   const std::vector<SMTExprRef> &Args) {
  std::vector<cvc5::Term> ApplyArgs;
  ApplyArgs.reserve(Args.size() + 1);
  ApplyArgs.push_back(toSolverExpr<CVC5Expr>(*Function).Expr);
  for (const auto &Arg : Args)
    ApplyArgs.push_back(toSolverExpr<CVC5Expr>(*Arg).Expr);
  return makeExprRef<CVC5Expr>(SMTExprKind::Apply, &*Context,
                               Function->Sort->getCodomainSort(),
                               Terms.mkTerm(cvc5::Kind::APPLY_UF, ApplyArgs));
}

SMTExprRef CVC5Solver::mkFPAbsImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPAbs, &*Context, Exp->Sort,
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_ABS,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkFPNegImpl(const SMTExprRef &Exp, FPNegBehavior) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPNeg, &*Context, Exp->Sort,
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_NEG,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkFPIsInfiniteImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPIsInfinite, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_IS_INF,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkFPIsNaNImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPIsNaN, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_IS_NAN,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkFPIsSubnormalImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPIsSubnormal, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_IS_SUBNORMAL,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkFPIsNormalImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPIsNormal, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_IS_NORMAL,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkFPIsZeroImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPIsZero, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_IS_ZERO,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkFPIsNegativeImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPIsNegative, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_IS_NEG,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkFPIsPositiveImpl(const SMTExprRef &Exp) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPIsPositive, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_IS_POS,
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkFPMulImpl(const SMTExprRef &LHS, const SMTExprRef &RHS,
                                   const SMTExprRef &R) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPMul, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_MULT,
                   {toSolverExpr<CVC5Expr>(*R).Expr,
                    toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkFPDivImpl(const SMTExprRef &LHS, const SMTExprRef &RHS,
                                   const SMTExprRef &R) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPDiv, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_DIV,
                   {toSolverExpr<CVC5Expr>(*R).Expr,
                    toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkFPRemImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPRem, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_REM,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkFPAddImpl(const SMTExprRef &LHS, const SMTExprRef &RHS,
                                   const SMTExprRef &R) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPAdd, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_ADD,
                   {toSolverExpr<CVC5Expr>(*R).Expr,
                    toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkFPSubImpl(const SMTExprRef &LHS, const SMTExprRef &RHS,
                                   const SMTExprRef &R) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPSub, &*Context, LHS->Sort,
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_SUB,
                   {toSolverExpr<CVC5Expr>(*R).Expr,
                    toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkFPSqrtImpl(const SMTExprRef &Exp,
                                    const SMTExprRef &R) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPSqrt, &*Context, Exp->Sort,
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_SQRT,
                   {toSolverExpr<CVC5Expr>(*R).Expr,
                    toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkFPFMAImpl(const SMTExprRef &X, const SMTExprRef &Y,
                                   const SMTExprRef &Z, const SMTExprRef &R) {
  return makeExprRef<CVC5Expr>(SMTExprKind::FPFMA, &*Context, X->Sort,
                               Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_FMA,
                                            {toSolverExpr<CVC5Expr>(*R).Expr,
                                             toSolverExpr<CVC5Expr>(*X).Expr,
                                             toSolverExpr<CVC5Expr>(*Y).Expr,
                                             toSolverExpr<CVC5Expr>(*Z).Expr}));
}

SMTExprRef CVC5Solver::mkFPLtImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPLt, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_LT,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkFPGtImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPGt, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_GT,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkFPLeImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPLe, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_LEQ,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkFPGeImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPGe, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_GEQ,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkFPEqualImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPEqual, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_EQ,
                   {toSolverExpr<CVC5Expr>(*LHS).Expr,
                    toSolverExpr<CVC5Expr>(*RHS).Expr}));
}

SMTExprRef CVC5Solver::mkFPToFPImpl(const SMTExprRef &From,
                                    const SMTSortRef &To, const SMTExprRef &R) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPtoFP, &*Context, To,
      Terms.mkTerm(Terms.mkOp(cvc5::Kind::FLOATINGPOINT_TO_FP_FROM_FP,
                              {To->getFPExponentWidth(),
                               To->getFPSignificandWidth() + 1}),
                   {toSolverExpr<CVC5Expr>(*R).Expr,
                    toSolverExpr<CVC5Expr>(*From).Expr}));
}

SMTExprRef CVC5Solver::mkSBVToFPImpl(const SMTExprRef &From,
                                     const SMTSortRef &To,
                                     const SMTExprRef &R) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::SBVtoFP, &*Context, To,
      Terms.mkTerm(Terms.mkOp(cvc5::Kind::FLOATINGPOINT_TO_FP_FROM_SBV,
                              {To->getFPExponentWidth(),
                               To->getFPSignificandWidth() + 1}),
                   {toSolverExpr<CVC5Expr>(*R).Expr,
                    toSolverExpr<CVC5Expr>(*From).Expr}));
}

SMTExprRef CVC5Solver::mkUBVToFPImpl(const SMTExprRef &From,
                                     const SMTSortRef &To,
                                     const SMTExprRef &R) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::UBVtoFP, &*Context, To,
      Terms.mkTerm(Terms.mkOp(cvc5::Kind::FLOATINGPOINT_TO_FP_FROM_UBV,
                              {To->getFPExponentWidth(),
                               To->getFPSignificandWidth() + 1}),
                   {toSolverExpr<CVC5Expr>(*R).Expr,
                    toSolverExpr<CVC5Expr>(*From).Expr}));
}

SMTExprRef CVC5Solver::mkFPToSBVImpl(const SMTExprRef &From, unsigned ToWidth) {
  // Conversion from float to integers always truncate, so we assume
  // the round mode to be toward zero
  const SMTExprRef &roundingMode = mkRM(RM::ROUND_TO_ZERO, FPEncoding::Native);
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPtoSBV, &*Context, mkBVSort(ToWidth),
      Terms.mkTerm(Terms.mkOp(cvc5::Kind::FLOATINGPOINT_TO_SBV, {ToWidth}),
                   {toSolverExpr<CVC5Expr>(*roundingMode).Expr,
                    toSolverExpr<CVC5Expr>(*From).Expr}));
}

SMTExprRef CVC5Solver::mkFPToUBVImpl(const SMTExprRef &From, unsigned ToWidth) {
  // Conversion from float to integers always truncate, so we assume
  // the round mode to be toward zero
  const SMTExprRef &roundingMode = mkRM(RM::ROUND_TO_ZERO, FPEncoding::Native);
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPtoUBV, &*Context, mkBVSort(ToWidth),
      Terms.mkTerm(Terms.mkOp(cvc5::Kind::FLOATINGPOINT_TO_UBV, {ToWidth}),
                   {toSolverExpr<CVC5Expr>(*roundingMode).Expr,
                    toSolverExpr<CVC5Expr>(*From).Expr}));
}

SMTExprRef CVC5Solver::mkFPToIntegralImpl(const SMTExprRef &From,
                                          const SMTExprRef &R) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPtoIntegral, &*Context, From->Sort,
      Terms.mkTerm(cvc5::Kind::FLOATINGPOINT_RTI,
                   {toSolverExpr<CVC5Expr>(*R).Expr,
                    toSolverExpr<CVC5Expr>(*From).Expr}));
}

SMTResult<bool> CVC5Solver::getBoolImpl(const SMTExprRef &Exp) {
  return Context->getValue(toSolverExpr<CVC5Expr>(*Exp).Expr).getBooleanValue();
}

SMTResult<std::string> CVC5Solver::getBVInBinImpl(const SMTExprRef &Exp) {
  return Context->getValue(toSolverExpr<CVC5Expr>(*Exp).Expr)
      .getBitVectorValue();
}

SMTResult<std::string> CVC5Solver::getIntImpl(const SMTExprRef &Exp) {
  if (Exp->isRealSort()) {
    SMTResult<std::pair<std::string, std::string>> result =
        getRationalImpl(Exp);
    if (!result)
      return result.error();
    if (result.value().second != "1")
      return SMTError{SMTErrorCode::InvalidModelValue, SMTBackendKind::CVC5,
                      "Real model value is not integral"};
    return result.value().first;
  }
  cvc5::Term value = Context->getValue(toSolverExpr<CVC5Expr>(*Exp).Expr);
  if (!value.isIntegerValue())
    return SMTError{SMTErrorCode::InvalidModelValue, SMTBackendKind::CVC5,
                    "Expected integer model value from CVC5"};
  return value.getIntegerValue();
}

SMTResult<std::pair<std::string, std::string>>
CVC5Solver::getRationalImpl(const SMTExprRef &Exp) {
  cvc5::Term value = Context->getValue(toSolverExpr<CVC5Expr>(*Exp).Expr);
  if (!value.isRealValue())
    return SMTError{SMTErrorCode::InvalidModelValue, SMTBackendKind::CVC5,
                    "Expected rational model value from CVC5"};
  std::string Num, Den;
  parseCVC5RationalValue(value.getRealValue(), Num, Den);
  return std::make_pair(Num, Den);
}

SMTResult<std::string> CVC5Solver::getFPInBinImpl(const SMTExprRef &Exp) {
  std::tuple<uint32_t, uint32_t, cvc5::Term> fp =
      Context->getValue(toSolverExpr<CVC5Expr>(*Exp).Expr)
          .getFloatingPointValue();
  return std::get<2>(fp).getBitVectorValue();
}

SMTResult<SMTExprRef> CVC5Solver::getArrayElementImpl(const SMTExprRef &Array,
                                                      const SMTExprRef &Index) {
  const SMTExprRef &sel = mkArraySelect(Array, Index);
  return makeExprRef<CVC5Expr>(
      sel->getKind(), &*Context, sel->Sort,
      Context->getValue(toSolverExpr<CVC5Expr>(*sel).Expr));
}

SMTResult<ArrayModel> CVC5Solver::getArrayValuesImpl(const SMTExprRef &Array) {
  const SMTSortRef &IndexSort = Array->Sort->getIndexSort();
  const SMTSortRef &ElemSort = Array->Sort->getElementSort();
  const auto wrap = [&](const cvc5::Term &Value, const SMTSortRef &Sort) {
    return makeExprRef<CVC5Expr>(valueKindForSort(Sort), &*Context, Sort,
                                 Value);
  };

  cvc5::Term Val = Context->getValue(toSolverExpr<CVC5Expr>(*Array).Expr);
  ArrayModel Result;
  while (Val.getKind() == cvc5::Kind::STORE) {
    Result.Entries.emplace_back(wrap(Val[1], IndexSort),
                                wrap(Val[2], ElemSort));
    Val = Val[0];
  }
  if (Val.getKind() == cvc5::Kind::CONST_ARRAY)
    Result.Base = wrap(Val.getConstArrayBase(), ElemSort);
  return Result;
}

SMTExprRef CVC5Solver::mkBoolImpl(const bool b) {
  return makeExprRef<CVC5Expr>(SMTExprKind::BoolConst, &*Context, mkBoolSort(),
                               Terms.mkBoolean(b));
}

SMTExprRef CVC5Solver::mkIntImpl(int64_t v) {
  return makeExprRef<CVC5Expr>(SMTExprKind::IntConst, &*Context, mkIntSort(),
                               Terms.mkInteger(v));
}

SMTExprRef CVC5Solver::mkIntImpl(const std::string &v) {
  return makeExprRef<CVC5Expr>(SMTExprKind::IntConst, &*Context, mkIntSort(),
                               Terms.mkInteger(v));
}

SMTExprRef CVC5Solver::mkRealImpl(const std::string &v) {
  return makeExprRef<CVC5Expr>(SMTExprKind::RealConst, &*Context, mkRealSort(),
                               Terms.mkReal(v));
}

SMTExprRef CVC5Solver::mkRealImpl(int64_t v) {
  return makeExprRef<CVC5Expr>(SMTExprKind::RealConst, &*Context, mkRealSort(),
                               Terms.mkReal(v));
}

SMTExprRef CVC5Solver::mkRealImpl(int64_t num, int64_t den) {
  return makeExprRef<CVC5Expr>(SMTExprKind::RealConst, &*Context, mkRealSort(),
                               Terms.mkReal(num, den));
}

SMTExprRef CVC5Solver::mkBVFromDecImpl(const int64_t Int,
                                       const SMTSortRef &Sort) {
  // mkBitVector takes an unsigned value, so a negative one above 64 bits
  // would be zero-extended. Go through the sign-extended bit string instead.
  const unsigned Width = Sort->getWidth();
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVConst, &*Context, Sort,
      Int < 0 && Width > 64
          ? Terms.mkBitVector(Width, toTwosComplementBin(Int, Width), 2)
          : Terms.mkBitVector(Width, Int));
}

SMTExprRef CVC5Solver::mkBVFromBinImpl(const std::string &Int,
                                       const SMTSortRef &Sort) {
  return makeExprRef<CVC5Expr>(SMTExprKind::BVConst, &*Context, Sort,
                               Terms.mkBitVector(Sort->getWidth(), Int, 2));
}

SMTExprRef CVC5Solver::mkSymbolImpl(const std::string &Name,
                                    const SMTSortRef &Sort) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Symbol, &*Context, Sort,
      Terms.mkConst(toSolverSort<CVC5Sort>(*Sort).Sort, Name));
}

SMTExprRef CVC5Solver::mkFPFromBinImpl(const std::string &FP, unsigned EWidth) {
  unsigned SWidth = FP.length() - EWidth - 1;
  const SMTSortRef &sort = mkFPSort(EWidth, SWidth, FPEncoding::Native);
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPConst, &*Context, sort,
      Terms.mkFloatingPoint(EWidth, SWidth + 1,
                            Terms.mkBitVector(sort->getWidth(), FP, 2)));
}

SMTExprRef CVC5Solver::mkRMImpl(const RM &R) {
  cvc5::Term e;
  switch (R) {
  default:
    fatalError("Unsupported floating-point semantics.");
  case RM::ROUND_TO_EVEN:
    e = Terms.mkRoundingMode(cvc5::RoundingMode::ROUND_NEAREST_TIES_TO_EVEN);
    break;
  case RM::ROUND_TO_AWAY:
    e = Terms.mkRoundingMode(cvc5::RoundingMode::ROUND_NEAREST_TIES_TO_AWAY);
    break;
  case RM::ROUND_TO_PLUS_INF:
    e = Terms.mkRoundingMode(cvc5::RoundingMode::ROUND_TOWARD_POSITIVE);
    break;
  case RM::ROUND_TO_MINUS_INF:
    e = Terms.mkRoundingMode(cvc5::RoundingMode::ROUND_TOWARD_NEGATIVE);
    break;
  case RM::ROUND_TO_ZERO:
    e = Terms.mkRoundingMode(cvc5::RoundingMode::ROUND_TOWARD_ZERO);
    break;
  }
  // The cached sort, so a literal carries the sort mkRMSort returns.
  return makeExprRef<CVC5Expr>(SMTExprKind::RMConst, &*Context,
                               mkRMSort(FPEncoding::Native), e);
}

SMTExprRef CVC5Solver::mkNaNImpl(const bool Sgn, const unsigned ExpWidth,
                                 const unsigned SigWidth) {
  // Camada's API passes SigWidth INCLUDING the hidden bit (FP32 → 24).
  // Camada's mkFPSort takes the trailing significand width (without the
  // hidden bit), so subtract 1 here. cvc5's own mkFloatingPointSort /
  // mkFloatingPointNaN take the hidden-bit-inclusive form, so they get the
  // raw SigWidth.
  const SMTSortRef &sort = mkFPSort(ExpWidth, SigWidth - 1, FPEncoding::Native);
  const SMTExprRef &theNaN =
      makeExprRef<CVC5Expr>(SMTExprKind::FPConst, &*Context, sort,
                            Terms.mkFloatingPointNaN(ExpWidth, SigWidth));
  return Sgn ? mkFPNeg(theNaN) : theNaN;
}

SMTExprRef CVC5Solver::mkInfImpl(const bool Sgn, const unsigned ExpWidth,
                                 const unsigned SigWidth) {
  // See mkNaNImpl above for the SigWidth - 1 rationale.
  const SMTSortRef &sort = mkFPSort(ExpWidth, SigWidth - 1, FPEncoding::Native);
  return makeExprRef<CVC5Expr>(
      SMTExprKind::FPConst, &*Context, sort,
      Sgn ? Terms.mkFloatingPointNegInf(ExpWidth, SigWidth)
          : Terms.mkFloatingPointPosInf(ExpWidth, SigWidth));
}

SMTExprRef CVC5Solver::mkBVToIEEEFPImpl(const SMTExprRef &Exp,
                                        const SMTSortRef &To) {
  return makeExprRef<CVC5Expr>(
      SMTExprKind::BVToIEEEFP, &*Context, To,
      Terms.mkTerm(Terms.mkOp(cvc5::Kind::FLOATINGPOINT_TO_FP_FROM_IEEE_BV,
                              {To->getFPExponentWidth(),
                               To->getFPSignificandWidth() + 1}),
                   {toSolverExpr<CVC5Expr>(*Exp).Expr}));
}

SMTExprRef CVC5Solver::mkIEEEFPToBVImpl(const SMTExprRef &Exp) {
  // No native fp->bv primitive: emulate it as an uninterpreted function
  // so equal FP values report equal bits (see mkIEEEFPToBVViaUF).
  return mkIEEEFPToBVViaUF(Exp);
}

// CVC5's constant array takes only a value: a symbol or a computed initializer
// is rejected by the term manager, so those go through the lazy lowering.
bool CVC5Solver::nativeConstArrayAccepts(const SMTExprRef &InitValue) const {
  const cvc5::Term &Init = toSolverExpr<CVC5Expr>(*InitValue).Expr;
  return Init.isBooleanValue() || Init.isBitVectorValue() ||
         Init.isIntegerValue() || Init.isRealValue() ||
         Init.isFloatingPointValue() || Init.isRoundingModeValue() ||
         Init.isTupleValue() || Init.isConstArray();
}

SMTExprRef CVC5Solver::mkArrayConstImpl(const SMTSortRef &IndexSort,
                                        const SMTExprRef &InitValue) {
  // Reached only for an initializer nativeConstArrayAccepts() allows; the
  // core routes everything else to the lazy lowering, or rejects an explicit
  // Native request.
  const cvc5::Term &Init = toSolverExpr<CVC5Expr>(*InitValue).Expr;
  const SMTSortRef &sort = mkArraySort(IndexSort, InitValue->Sort);
  return makeExprRef<CVC5Expr>(
      SMTExprKind::ArrayConst, &*Context, sort,
      Terms.mkConstArray(toSolverSort<CVC5Sort>(*sort).Sort, Init));
}

SMTExprRef CVC5Solver::mkForallImpl(const std::vector<SMTExprRef> &Vars,
                                    const SMTExprRef &Body) {
  std::vector<cvc5::Term> old_terms;
  std::vector<cvc5::Term> bound_vars;
  old_terms.reserve(Vars.size());
  bound_vars.reserve(Vars.size());
  for (std::size_t i = 0; i < Vars.size(); ++i) {
    const SMTExprRef &Var = Vars[i];
    old_terms.push_back(toSolverExpr<CVC5Expr>(*Var).Expr);
    bound_vars.push_back(Terms.mkVar(toSolverSort<CVC5Sort>(*Var->Sort).Sort,
                                     "__CAMADA_qvar" + std::to_string(i)));
  }
  cvc5::Term bound_list = Terms.mkTerm(cvc5::Kind::VARIABLE_LIST, bound_vars);
  cvc5::Term substituted_body =
      toSolverExpr<CVC5Expr>(*Body).Expr.substitute(old_terms, bound_vars);
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Forall, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::FORALL, {bound_list, substituted_body}));
}

SMTExprRef CVC5Solver::mkExistsImpl(const std::vector<SMTExprRef> &Vars,
                                    const SMTExprRef &Body) {
  std::vector<cvc5::Term> old_terms;
  std::vector<cvc5::Term> bound_vars;
  old_terms.reserve(Vars.size());
  bound_vars.reserve(Vars.size());
  for (std::size_t i = 0; i < Vars.size(); ++i) {
    const SMTExprRef &Var = Vars[i];
    old_terms.push_back(toSolverExpr<CVC5Expr>(*Var).Expr);
    bound_vars.push_back(Terms.mkVar(toSolverSort<CVC5Sort>(*Var->Sort).Sort,
                                     "__CAMADA_qvar" + std::to_string(i)));
  }
  cvc5::Term bound_list = Terms.mkTerm(cvc5::Kind::VARIABLE_LIST, bound_vars);
  cvc5::Term substituted_body =
      toSolverExpr<CVC5Expr>(*Body).Expr.substitute(old_terms, bound_vars);
  return makeExprRef<CVC5Expr>(
      SMTExprKind::Exists, &*Context, mkBoolSort(),
      Terms.mkTerm(cvc5::Kind::EXISTS, {bound_list, substituted_body}));
}

CheckResult CVC5Solver::checkImpl() {
  cvc5::Result res = Context->checkSat();
  if (res.isSat())
    return CheckResult::SAT;

  if (res.isUnknown())
    return CheckResult::UNKNOWN;

  return CheckResult::UNSAT;
}

bool CVC5Solver::setTimeoutImpl(uint64_t Milliseconds) {
  // tlimit-per is cvc5's per-query wall-clock limit in milliseconds;
  // 0 disables it. cvc5 allows (re)setting it at any point.
  Context->setOption("tlimit-per", std::to_string(Milliseconds));
  return true;
}

CheckResult
CVC5Solver::checkSatAssumingImpl(const std::vector<SMTExprRef> &Assumptions) {
  std::vector<cvc5::Term> assumptions;
  assumptions.reserve(Assumptions.size());
  for (const SMTExprRef &Assumption : Assumptions)
    assumptions.push_back(toSolverExpr<CVC5Expr>(*Assumption).Expr);

  cvc5::Result res = Context->checkSatAssuming(assumptions);
  if (res.isSat())
    return CheckResult::SAT;

  if (res.isUnknown())
    return CheckResult::UNKNOWN;

  return CheckResult::UNSAT;
}

SMTResult<std::vector<SMTExprRef>> CVC5Solver::getUnsatAssumptionsImpl() {
  // Guard: cvc5 throws when queried for a core it was not configured to
  // produce.
  if (!produceUnsatAssumptions())
    return unsupportedError(
        SMTBackendKind::CVC5,
        "Unsat-assumption production is off; construct with "
        "SolverConfig::UseUnsatAssumptions to extract cores");
  std::vector<cvc5::Term> core = Context->getUnsatAssumptions();
  std::vector<SMTExprRef> Result;
  for (const cvc5::Term &Term : core)
    for (const SMTExprRef &Assumption : LastAssumptions)
      if (Term == toSolverExpr<CVC5Expr>(*Assumption).Expr) {
        Result.push_back(Assumption);
        break;
      }
  return Result;
}

void CVC5Solver::resetImpl() { Context->resetAssertions(); }

// A new solver over the same term manager keeps every term. It starts with
// default options, so it takes each option set on the old one, by camada or
// by a subclass through context(), and the logic.
void CVC5Solver::renewImpl() {
  std::vector<std::pair<std::string, std::string>> Options;
  for (const std::string &Name : Context->getOptionNames())
    if (Context->getOptionInfo(Name).setByUser)
      Options.emplace_back(Name, Context->getOption(Name));
  std::optional<std::string> Logic;
  if (Context->isLogicSet())
    Logic = Context->getLogic();
  Context.emplace(Terms);
  for (const auto &[Name, Value] : Options)
    Context->setOption(Name, Value);
  if (Logic)
    Context->setLogic(*Logic);
}

void CVC5Solver::pushImpl(unsigned nscopes) { Context->push(nscopes); }

void CVC5Solver::popImpl(unsigned nscopes) { Context->pop(nscopes); }

std::string CVC5Solver::getSolverNameAndVersion() const {
  return std::string("CVC5 v").append(Context->getVersion());
}

// The declarations a standalone script needs are not recoverable from cvc5's
// assertion list directly: they are recovered by walking the asserted terms
// and collecting every CONSTANT leaf.
static void collectCVC5Symbols(const cvc5::Term &T, std::set<cvc5::Term> &Seen,
                               std::vector<cvc5::Term> &Out) {
  if (!Seen.insert(T).second)
    return;
  if (T.getKind() == cvc5::Kind::CONSTANT) {
    Out.push_back(T);
    return;
  }
  for (const cvc5::Term &Child : T)
    collectCVC5Symbols(Child, Seen, Out);
}

void CVC5Solver::dumpImpl(std::string &Out) {
  // A replayable script, not a bare term list: without the declarations and
  // the (assert ...) wrappers the output cannot be fed back to any solver,
  // which is the only reason to dump it.
  std::set<cvc5::Term> Seen;
  std::vector<cvc5::Term> Symbols;
  auto const &Assertions = Context->getAssertions();
  for (auto const &A : Assertions)
    collectCVC5Symbols(A, Seen, Symbols);

  Out.clear();
  Out += "(set-info :smt-lib-version 2.6)\n";
  // The logic the solver actually runs under, asked of cvc5 rather than
  // guessed: isLogicSet() guards getLogic(), which asserts otherwise. Falls
  // back to the caller's choice, and emits nothing when neither knows -- a
  // script with no (set-logic) replays against a solver that defaults
  // sensibly, where a made-up one would name a fragment nothing agreed to.
  if (Context->isLogicSet())
    Out += "(set-logic " + Context->getLogic() + ")\n";
  else if (!logic().empty())
    Out += "(set-logic " + logic() + ")\n";

  for (const cvc5::Term &Sym : Symbols) {
    cvc5::Sort Srt = Sym.getSort();
    if (Srt.isFunction()) {
      Out += "(declare-fun " + Sym.toString() + " (";
      const std::vector<cvc5::Sort> Dom = Srt.getFunctionDomainSorts();
      for (std::size_t I = 0; I < Dom.size(); ++I) {
        if (I != 0)
          Out += " ";
        Out += Dom[I].toString();
      }
      Out += ") " + Srt.getFunctionCodomainSort().toString() + ")\n";
    } else {
      Out += "(declare-const " + Sym.toString() + " " + Srt.toString() + ")\n";
    }
  }

  for (auto const &A : Assertions)
    Out += "(assert " + A.toString() + ")\n";

  Out += "(check-sat)\n";
}

void CVC5Solver::dumpModelImpl(std::string &Out) {
  // Print each symbol's value, not each assertion's: evaluating an
  // asserted formula under its own model yields "true", which is not a
  // model. cvc5's native getModel() takes an explicit term list and is
  // marked experimental upstream, so build the bindings from the symbols
  // the common layer already tracks.
  Out.clear();
  // Reserved __CAMADA_ names are kept: for the Camada-lowered encodings
  // they ARE the model content -- a tuple's fields and an Ackermann
  // array's reads live nowhere else, and filtering them left cvc5 dumping
  // nothing for those sorts while Bitwuzla dumped the bindings.
  //
  // Sorted, because SymbolExprCache hashes on a pointer and would order
  // the bindings differently from run to run; a dump a caller diffs or
  // logs has to be reproducible.
  std::vector<std::pair<std::string, std::string>> Bindings;
  Bindings.reserve(SymbolExprCache.size());
  for (const auto &[Name, Entries] : SymbolExprCache)
    for (const auto &[Sort, Exp] : Entries) {
      // The cache also holds Camada-owned nodes (encoded tuples, tuple-array
      // bundles, Ackermann arrays) that carry no cvc5 term at all; casting
      // one yields a garbage Term and a SIGSEGV inside getValue. Skip them --
      // the backend symbols backing their fields and reads are separate
      // cache entries and print on their own. BitwuzlaSolver::dumpModelImpl
      // guards the same hazard the same way.
      const auto *CE = dynamic_cast<const CVC5Expr *>(Exp.get());
      if (CE == nullptr)
        continue;
      Bindings.emplace_back(Name, Context->getValue(CE->Expr).toString());
    }
  std::sort(Bindings.begin(), Bindings.end());
  for (const auto &[Name, Value] : Bindings) {
    Out += Name;
    Out += " = ";
    Out += Value;
    Out += "\n";
  }
}

} // namespace camada

#endif
