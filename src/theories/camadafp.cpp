/**************************************************************************
 *
 * Licensed to the Apache Software Foundation Impl(ASF) under one
 * or more contributor license agreements.  See the NOTICE file
 * distributed with this work for additional information
 * regarding copyright ownership.  The ASF licenses this file
 * to you under the Apache License, Version 2.0 Impl(the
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

#include "../camadaerrors.h"
#include "../core/camadaimpl.h"

#include <algorithm>
#include <bitset>
#include <cstdlib>
#include <cstring>

namespace camada {
namespace {

/// Position of the most significant set bit, i.e. floor(log2(V)) for
/// V >= 1. Mirrors Z3's `unsigned log2(unsigned)` from util.h, which the
/// guards ported from fpa2bv_converter are written against. Spelling it
/// out matters: with <cmath> included a bare log2() binds to the
/// floating-point overload, which answers 4.17 where the integer one
/// answers 4, and that mismatch silently disabled toIntegral's
/// already-an-integer branch for binary16. Keep the arithmetic integral
/// so the guards cannot drift on a libm whose log2 is not correctly
/// rounded.
static inline unsigned log2i(unsigned V) {
  assert(V != 0 && "log2i is undefined at zero");
  unsigned R = 0;
  while (V >>= 1)
    ++R;
  return R;
}

template <typename FPType, typename IntType> FPType IntAsFP(const IntType Int) {
  assert(sizeof(FPType) == sizeof(IntType) &&
         "Cannot convert int to floating-point");

  FPType Result;
  std::memcpy(&Result, &Int, sizeof(IntType));
  return Result;
}

template <typename FPType, typename IntType> IntType FPAsInt(const FPType FP) {
  assert(sizeof(FPType) == sizeof(IntType) &&
         "Cannot convert int to floating-point");

  IntType Result;
  std::memcpy(&Result, &FP, sizeof(FPType));
  return Result;
}

} // namespace

static inline SMTExprRef mkBVZero1(SMTSolver &S) {
  return static_cast<SMTSolverImpl &>(S).cachedSmallBVExpr(0, 1);
}
static inline SMTExprRef mkBVOne1(SMTSolver &S) {
  return static_cast<SMTSolverImpl &>(S).cachedSmallBVExpr(1, 1);
}
static inline SMTExprRef mkBVZero2(SMTSolver &S) {
  return static_cast<SMTSolverImpl &>(S).cachedSmallBVExpr(0, 2);
}
static inline SMTExprRef mkBVZero3(SMTSolver &S) {
  return static_cast<SMTSolverImpl &>(S).cachedSmallBVExpr(0, 3);
}
static inline SMTExprRef mkBVZero4(SMTSolver &S) {
  return static_cast<SMTSolverImpl &>(S).cachedSmallBVExpr(0, 4);
}
static inline SMTExprRef mkRMLit(SMTSolver &S, RM R) {
  return static_cast<SMTSolverImpl &>(S).getRMExpr(R);
}
static inline SMTExprRef getFPSpecial(SMTSolver &S, unsigned EWidth,
                                      unsigned SWidth, FPSpecialValueKind Kind,
                                      bool Sign) {
  return static_cast<SMTSolverImpl &>(S).getFPSpecialExpr(EWidth, SWidth, Kind,
                                                          Sign);
}
static inline SMTExprRef mkFPNaN(SMTSolver &S, unsigned EWidth, unsigned SWidth,
                                 bool Sign) {
  return getFPSpecial(S, EWidth, SWidth, FPSpecialValueKind::NaN, Sign);
}
static inline SMTExprRef mkFPZero(SMTSolver &S, unsigned EWidth,
                                  unsigned SWidth, bool Sign) {
  return getFPSpecial(S, EWidth, SWidth, FPSpecialValueKind::Zero, Sign);
}
static inline SMTExprRef mkFPInf(SMTSolver &S, unsigned EWidth, unsigned SWidth,
                                 bool Sign) {
  return getFPSpecial(S, EWidth, SWidth, FPSpecialValueKind::Inf, Sign);
}
static inline SMTExprRef mkFPOne(SMTSolver &S, unsigned EWidth, unsigned SWidth,
                                 bool Sign) {
  return getFPSpecial(S, EWidth, SWidth, FPSpecialValueKind::One, Sign);
}
static inline SMTExprRef extractSgn(SMTSolver &S, const SMTExprRef &Exp) {
  return S.mkBVExtract(Exp->getWidth() - 1, Exp->getWidth() - 1, Exp);
}

static inline SMTExprRef extractExp(SMTSolver &S, const SMTExprRef &Exp) {
  unsigned int expTop = Exp->getWidth() - 2;
  unsigned int expBot = Exp->Sort->getFPSignificandBits() - 2;
  return S.mkBVExtract(expTop, expBot + 1, Exp);
}

static inline SMTExprRef extractSig(SMTSolver &S, const SMTExprRef &Exp) {
  return S.mkBVExtract(Exp->Sort->getFPSignificandBits() - 2, 0, Exp);
}

static inline SMTExprRef extractExpSig(SMTSolver &S, const SMTExprRef &Exp) {
  return S.mkBVExtract(Exp->getWidth() - 2, 0, Exp);
}

/// The NaN an operation returns when one of its operands is already NaN:
/// that operand, with the significand's leading bit forced to 1. IEEE-754
/// recommends propagating an input NaN's payload (6.2) and requires the
/// result be quiet (6.2.3), so a signalling operand comes back quieted and
/// a quiet one is unchanged. Forcing the bit is a no-op on a format whose
/// significand is one bit wide, where that bit is the only NaN there is.
static inline SMTExprRef quietNaNOf(SMTSolver &S, const SMTExprRef &Exp) {
  const unsigned Width = Exp->getWidth();
  const unsigned QuietBit = Exp->Sort->getFPSignificandBits() - 2;
  SMTExprRef Mask =
      S.mkBVShl(S.mkBVFromDec(1, Width), S.mkBVFromDec(QuietBit, Width));
  return S.mkBVToIEEEFP(S.mkBVOr(S.mkIEEEFPToBV(Exp), Mask), Exp->Sort);
}

// Two's-complement bit string of +-(2^Pow + Add) at the given width,
// computed entirely in string arithmetic. Every constant this file needs
// has that shape, and the previous int64 helpers (1ULL << N) capped the
// representable widths — undefined at N >= 64 — which silently broke
// wide formats (binary128 significands, x87-extended sqrt). |Add| is
// tiny at every call site (0, -1 or -2), so the ripple loops below run
// at most twice.
static std::string pow2Bits(unsigned Pow, int64_t Add, bool Negated,
                            unsigned Width) {
  std::string Bits(Width, '0');
  if (Pow < Width)
    Bits[Width - 1 - Pow] = '1';
  auto increment = [&Bits] {
    for (auto It = Bits.rbegin(); It != Bits.rend(); ++It) {
      if (*It == '0') {
        *It = '1';
        return;
      }
      *It = '0';
    }
  };
  auto decrement = [&Bits] {
    for (auto It = Bits.rbegin(); It != Bits.rend(); ++It) {
      if (*It == '1') {
        *It = '0';
        return;
      }
      *It = '1';
    }
  };
  for (; Add > 0; --Add)
    increment();
  for (; Add < 0; ++Add)
    decrement();
  if (Negated) {
    for (char &C : Bits)
      C = C == '0' ? '1' : '0';
    increment();
  }
  return Bits;
}

SMTExprRef mkMinExp(SMTSolver &S, unsigned int ExpWidth) {
  return S.mkBVFromBin(pow2Bits(ExpWidth - 1, -2, true, ExpWidth), ExpWidth);
}

SMTExprRef mkMaxExp(SMTSolver &S, unsigned int ExpWidth) {
  return S.mkBVFromBin(pow2Bits(ExpWidth - 1, -1, false, ExpWidth), ExpWidth);
}

static inline SMTExprRef mkTopExp(SMTSolver &S, unsigned int ExpWidth) {
  return S.mkBVFromBin(pow2Bits(ExpWidth, -1, false, ExpWidth), ExpWidth);
}

static inline SMTExprRef mkBotExp(SMTSolver &S, unsigned int ExpWidth) {
  return S.mkBVFromDec(0, ExpWidth);
}

static inline SMTExprRef mkIsPos(SMTSolver &S, const SMTExprRef &Exp) {
  SMTExprRef sgn = extractSgn(S, Exp);
  SMTExprRef zero = S.mkBVFromDec(0, sgn->getWidth());
  return S.mkEqual(sgn, zero);
}

static inline SMTExprRef mkIsNeg(SMTSolver &S, const SMTExprRef &Exp) {
  SMTExprRef sgn = extractSgn(S, Exp);
  SMTExprRef one = S.mkBVFromDec(1, sgn->getWidth());
  return S.mkEqual(sgn, one);
}

// Assembles sign | exponent | significand into a BV-encoded float.
static inline SMTExprRef packFP(SMTSolver &S, const SMTExprRef &Sgn,
                                const SMTExprRef &Exp, const SMTExprRef &Sig) {
  return S.mkBVToIEEEFP(
      S.mkBVConcat(Sgn, S.mkBVConcat(Exp, Sig)),
      S.mkFPSort(Exp->getWidth(), Sig->getWidth(), FPEncoding::BV));
}

static inline SMTExprRef mkSgnBit(SMTSolver &S, bool Negative) {
  return Negative ? mkBVOne1(S) : mkBVZero1(S);
}

static inline SMTExprRef mkFPZeroBits(SMTSolver &S, bool Negative,
                                      unsigned EWidth, unsigned SWidth) {
  return packFP(S, mkSgnBit(S, Negative), mkBotExp(S, EWidth),
                S.mkBVFromDec(0, SWidth - 1));
}

static inline SMTExprRef mkFPInfBits(SMTSolver &S, bool Negative,
                                     unsigned EWidth, unsigned SWidth) {
  return packFP(S, mkSgnBit(S, Negative), mkTopExp(S, EWidth),
                S.mkBVFromDec(0, SWidth - 1));
}

// Each special value has one bit pattern, so one bit-equality tests it.
static inline SMTExprRef mkIsSpecial(SMTSolver &S, const SMTExprRef &Exp,
                                     FPSpecialValueKind Kind, bool Sign) {
  return S.mkEqual(Exp,
                   getFPSpecial(S, Exp->Sort->getFPExponentWidth(),
                                Exp->Sort->getFPSignificandBits(), Kind, Sign));
}

static inline SMTExprRef mkIsPZero(SMTSolver &S, const SMTExprRef &Exp) {
  return mkIsSpecial(S, Exp, FPSpecialValueKind::Zero, false);
}

static inline SMTExprRef mkIsNZero(SMTSolver &S, const SMTExprRef &Exp) {
  return mkIsSpecial(S, Exp, FPSpecialValueKind::Zero, true);
}

static inline SMTExprRef mkIsPInf(SMTSolver &S, const SMTExprRef &Exp) {
  return mkIsSpecial(S, Exp, FPSpecialValueKind::Inf, false);
}

static inline SMTExprRef mkIsNInf(SMTSolver &S, const SMTExprRef &Exp) {
  return mkIsSpecial(S, Exp, FPSpecialValueKind::Inf, true);
}

// 1.0: the biased exponent of 2^0 is the bias itself, which is mkMaxExp.
static inline SMTExprRef mkOne(SMTSolver &S, const SMTExprRef &Sgn,
                               unsigned int EWidth, unsigned int SWidth) {
  return packFP(S, Sgn, mkMaxExp(S, EWidth), S.mkBVFromDec(0, SWidth - 1));
}

SMTExprRef SMTSolverImpl::getFPSpecialExpr(unsigned ExpWidth, unsigned SigWidth,
                                           FPSpecialValueKind Kind, bool Sign) {
  FPSpecialExprCacheKey Key{ExpWidth, SigWidth, Kind, Sign};
  auto It = FPSpecialExprCache.find(Key);
  if (It != FPSpecialExprCache.end())
    return It->second;

  SMTExprRef Special;
  switch (Kind) {
  case FPSpecialValueKind::NaN:
    Special = mkNaN(Sign, ExpWidth, SigWidth, FPEncoding::BV);
    break;
  case FPSpecialValueKind::Zero:
    Special = mkFPZeroBits(*this, Sign, ExpWidth, SigWidth);
    break;
  case FPSpecialValueKind::Inf:
    Special = mkFPInfBits(*this, Sign, ExpWidth, SigWidth);
    break;
  case FPSpecialValueKind::One:
    Special = mkOne(*this, mkSgnBit(*this, Sign), ExpWidth, SigWidth);
    break;
  }

  FPSpecialExprCache.emplace(Key, Special);
  return Special;
}

// The bias (2^(EWidth-1) - 1) is the same constant as the maximum normal
// exponent.
static inline SMTExprRef mkBias(SMTSolver &S, const SMTExprRef &e) {
  return S.mkBVAdd(e, mkMaxExp(S, e->getWidth()));
}

static inline SMTExprRef mkUnbias(SMTSolver &S, const SMTExprRef &Src) {
  return S.mkBVSub(Src, mkMaxExp(S, Src->getWidth()));
}

// Resize to an exact width, extending or truncating as needed. The encoding
// repeatedly has to line up an exponent-derived term with a significand-
// derived one, and writing that as mkBVZeroExt(e, sbits - ebits) underflows
// whenever ebits > sbits -- an unsigned wrap to a huge extension. These pick
// the direction from the two widths instead, so formats with a wide exponent
// over a narrow significand encode like any other.
static SMTExprRef fitBVZeroExt(SMTSolver &S, const SMTExprRef &Src,
                               unsigned Width) {
  unsigned Have = Src->getWidth();
  if (Have == Width)
    return Src;
  return Have < Width ? S.mkBVZeroExt(Src, Width - Have)
                      : S.mkBVExtract(Width - 1, 0, Src);
}

static SMTExprRef fitBVSignExt(SMTSolver &S, const SMTExprRef &Src,
                               unsigned Width) {
  unsigned Have = Src->getWidth();
  if (Have == Width)
    return Src;
  return Have < Width ? S.mkBVSignExt(Src, Width - Have)
                      : S.mkBVExtract(Width - 1, 0, Src);
}

/* Recurses into BOTH halves and selects with one ite per level, so every
 * zero-test examines a static slice of the original input. The obvious
 * alternative -- a narrowing loop that keeps muxing a "current" half -- emits
 * fewer nodes, but each step's condition then tests the previous step's mux
 * output; that sequential dependence defeats the solvers' rewriting and
 * measurably slows bit-blasted FP formulas. The tree form rewrites toward a
 * priority encoder instead. */
static SMTExprRef mkLeadingZeros(SMTSolver &S, const SMTExprRef &Src,
                                 unsigned int MaxBits) {
  std::size_t bv_sz = Src->getWidth();
  if (bv_sz == 0)
    return S.mkBVFromDec(0, MaxBits);

  if (bv_sz == 1) {
    SMTExprRef eq = S.mkEqual(Src, mkBVZero1(S));
    return S.mkIte(eq, S.mkBVFromDec(1, MaxBits), S.mkBVFromDec(0, MaxBits));
  }

  SMTExprRef H = S.mkBVExtract(bv_sz - 1, bv_sz / 2, Src);
  SMTExprRef L = S.mkBVExtract(bv_sz / 2 - 1, 0, Src);

  const unsigned H_size = H->getWidth();

  SMTExprRef lzH = mkLeadingZeros(S, H, MaxBits);
  SMTExprRef lzL = mkLeadingZeros(S, L, MaxBits);

  SMTExprRef H_is_zero = S.mkEqual(H, S.mkBVFromDec(0, H_size));
  SMTExprRef sum = S.mkBVAdd(S.mkBVFromDec(H_size, MaxBits), lzL);
  return S.mkIte(H_is_zero, sum, lzH);
}

static inline SMTExprRef mkIsRM(SMTSolver &S, const SMTExprRef &RME,
                                const RM &R) {
  return S.mkEqual(RME, mkRMLit(S, R));
}

static inline SMTExprRef mkRoundingDecision(SMTSolver &S, const SMTExprRef &R,
                                            const SMTExprRef &Sgn,
                                            const SMTExprRef &Last,
                                            const SMTExprRef &Round,
                                            const SMTExprRef &Sticky) {
  // The rounding-mode literals are cached per solver, so fetching them here
  // costs a lookup, not a term.
  const SMTExprRef RMNeg = mkRMLit(S, RM::ROUND_TO_MINUS_INF);
  const SMTExprRef RMPos = mkRMLit(S, RM::ROUND_TO_PLUS_INF);
  const SMTExprRef RMAway = mkRMLit(S, RM::ROUND_TO_AWAY);
  const SMTExprRef RMEven = mkRMLit(S, RM::ROUND_TO_EVEN);
  assert(Sgn->getWidth() == 1 && "mkRoundingDecision: Sgn must be 1-bit");
  assert(Last->getWidth() == 1 && "mkRoundingDecision: Last must be 1-bit");
  assert(Round->getWidth() == 1 && "mkRoundingDecision: Round must be 1-bit");
  assert(Sticky->getWidth() == 1 && "mkRoundingDecision: Sticky must be 1-bit");
  SMTExprRef last_or_sticky = S.mkBVOr(Last, Sticky);
  SMTExprRef round_or_sticky = S.mkBVOr(Round, Sticky);

  SMTExprRef not_round = S.mkBVNot(Round);
  SMTExprRef not_lors = S.mkBVNot(last_or_sticky);
  SMTExprRef not_rors = S.mkBVNot(round_or_sticky);
  SMTExprRef not_sgn = S.mkBVNot(Sgn);

  SMTExprRef inc_teven = S.mkBVNot(S.mkBVOr(not_round, not_lors));
  const SMTExprRef &inc_taway = Round;
  SMTExprRef inc_pos = S.mkBVNot(S.mkBVOr(Sgn, not_rors));
  SMTExprRef inc_neg = S.mkBVNot(S.mkBVOr(not_sgn, not_rors));

  SMTExprRef nil_1 = mkBVZero1(S);

  SMTExprRef rm_is_to_neg = S.mkEqual(R, RMNeg);
  SMTExprRef rm_is_to_pos = S.mkEqual(R, RMPos);
  SMTExprRef rm_is_away = S.mkEqual(R, RMAway);
  SMTExprRef rm_is_even = S.mkEqual(R, RMEven);

  SMTExprRef inc_c4 = S.mkIte(rm_is_to_neg, inc_neg, nil_1);
  SMTExprRef inc_c3 = S.mkIte(rm_is_to_pos, inc_pos, inc_c4);
  SMTExprRef inc_c2 = S.mkIte(rm_is_away, inc_taway, inc_c3);
  return S.mkIte(rm_is_even, inc_teven, inc_c2);
}

static inline void unpack(SMTSolver &S, const SMTExprRef &Src, SMTExprRef &Sgn,
                          SMTExprRef &Sig, SMTExprRef &Exp, SMTExprRef &LZ,
                          bool Normalize) {
  unsigned SWidth = Src->Sort->getFPSignificandBits();
  unsigned EWidth = Src->Sort->getFPExponentWidth();

  // Extract parts
  Sgn = extractSgn(S, Src);
  Exp = extractExp(S, Src);
  Sig = extractSig(S, Src);

  assert(Sgn->getWidth() == 1);
  assert(Exp->getWidth() == EWidth);
  assert(Sig->getWidth() == SWidth - 1);

  SMTExprRef zero_e = S.mkBVFromDec(0, EWidth);
  SMTExprRef top_e = mkTopExp(S, EWidth);
  SMTExprRef exp_is_zero = S.mkEqual(Exp, zero_e);
  SMTExprRef exp_is_top = S.mkEqual(Exp, top_e);
  SMTExprRef is_normal = S.mkNot(S.mkOr(exp_is_zero, exp_is_top));

  SMTExprRef normal_sig = S.mkBVConcat(mkBVOne1(S), Sig);
  SMTExprRef normal_exp = mkUnbias(S, Exp);

  SMTExprRef denormal_sig = S.mkBVZeroExt(Sig, 1);
  SMTExprRef denormal_exp = mkMinExp(S, EWidth);
  if (Normalize) {
    SMTExprRef zero_s = S.mkBVFromDec(0, SWidth);
    SMTExprRef is_sig_zero = S.mkEqual(zero_s, denormal_sig);

    SMTExprRef lz_d = mkLeadingZeros(S, denormal_sig, EWidth);

    SMTExprRef norm_or_zero = S.mkOr(is_normal, is_sig_zero);
    LZ = S.mkIte(norm_or_zero, zero_e, lz_d);
    SMTExprRef shift = S.mkIte(is_sig_zero, zero_e, LZ);
    assert(shift->getWidth() == EWidth);

    if (EWidth <= SWidth) {
      SMTExprRef q = S.mkBVZeroExt(shift, SWidth - EWidth);
      denormal_sig = S.mkBVShl(denormal_sig, q);
    } else {
      // the maximum shift is `SWidth', because after that the mantissa
      // would be zero anyways. So we can safely cut the shift variable down,
      // as long as we check the higher bits.
      SMTExprRef zero_ems = S.mkBVFromDec(0, EWidth - SWidth);
      SMTExprRef SWidth_s = S.mkBVFromDec(SWidth, SWidth);
      SMTExprRef sh = S.mkBVExtract(EWidth - 1, SWidth, shift);
      SMTExprRef is_sh_zero = S.mkEqual(zero_ems, sh);
      SMTExprRef short_shift = S.mkBVExtract(SWidth - 1, 0, shift);
      SMTExprRef sl = S.mkIte(is_sh_zero, short_shift, SWidth_s);
      denormal_sig = S.mkBVShl(denormal_sig, sl);
    }
  } else
    LZ = zero_e;

  Sig = S.mkIte(is_normal, normal_sig, denormal_sig);
  Exp = S.mkIte(is_normal, normal_exp, denormal_exp);

  assert(Sgn->getWidth() == 1);
  assert(Exp->getWidth() == EWidth);
  assert(Sig->getWidth() == SWidth);
}

// A subnormal's exp - lz reaches emin - (sbits - 1), which takes ebits + 2
// signed bits instead of ebits + 1 once sbits > 2^(ebits-1) + 3.
static bool expLzNeedsWideBits(unsigned ebits, unsigned sbits) {
  return ebits < 31 && sbits > (1u << (ebits - 1)) + 3;
}

// The product exponent (a_exp - a_lz) + (b_exp - b_lz) in ebits + 2 bits.
// Where it can fall below -2^(ebits+1), the least value that width holds,
// it is computed a bit wider and clamped there: the true and the clamped
// product both lie under a quarter of the least subnormal, so they round
// identically, alone or added to any finite c.
static SMTExprRef productExp(SMTSolverImpl &S, const SMTExprRef &AExp,
                             const SMTExprRef &ALz, const SMTExprRef &BExp,
                             const SMTExprRef &BLz, unsigned ebits,
                             unsigned sbits) {
  unsigned X = expLzNeedsWideBits(ebits, sbits) ? 3 : 2;
  SMTExprRef Exp =
      S.mkBVAdd(S.mkBVSub(S.mkBVSignExt(AExp, X), S.mkBVZeroExt(ALz, X)),
                S.mkBVSub(S.mkBVSignExt(BExp, X), S.mkBVZeroExt(BLz, X)));
  if (X == 2)
    return Exp;
  SMTExprRef Min = S.mkBVFromBin("11" + std::string(ebits + 1, '0'), ebits + 3);
  return S.mkBVExtract(ebits + 1, 0, S.mkIte(S.mkBVSle(Exp, Min), Min, Exp));
}

SMTSortRef SMTSolverImpl::mkRMSortImpl() { return mkBVRMSortImpl(); }

SMTSortRef SMTSolverImpl::mkIntSortImpl() {
  unsupportedFeature("Integer arithmetic");
}

SMTSortRef SMTSolverImpl::mkRealSortImpl() {
  unsupportedFeature("Real arithmetic");
}

SMTSortRef SMTSolverImpl::mkFPSortImpl(const unsigned ExpWidth,
                                       const unsigned SigWidth) {
  return mkBVFPSortImpl(ExpWidth, SigWidth);
}

SMTExprRef SMTSolverImpl::mkFPAbsImpl(const SMTExprRef &Exp) {
  // Extract everything but the sign bit
  SMTExprRef ew_sw = extractExpSig(*this, Exp);

  // Concat that with '0'
  SMTExprRef zero = mkBVZero1(*this);
  SMTExprRef result = mkBVToIEEEFP(mkBVConcat(zero, ew_sw), Exp->Sort);
  return rewrapAs(result, SMTExprKind::FPAbs);
}

SMTExprRef SMTSolverImpl::mkFPNegImpl(const SMTExprRef &Exp,
                                      FPNegBehavior Behavior) {
  SMTExprRef result;
  if (Behavior == FPNegBehavior::FlipSignBit) {
    SMTExprRef ew_sw = extractExpSig(*this, Exp);
    SMTExprRef sgn = extractSgn(*this, Exp);
    result = mkBVToIEEEFP(mkBVConcat(mkBVNot(sgn), ew_sw), Exp->Sort);
  } else {
    // Preserve NaNs, negate everything else.
    SMTExprRef sgn = extractSgn(*this, Exp);
    SMTExprRef exp = extractExp(*this, Exp);
    SMTExprRef sig = extractSig(*this, Exp);
    SMTExprRef x_is_nan = mkFPIsNaN(Exp);
    SMTExprRef nsgn = mkBVNot(sgn);
    SMTExprRef nx =
        mkBVToIEEEFP(mkBVConcat(nsgn, mkBVConcat(exp, sig)), Exp->Sort);
    result = mkIte(x_is_nan, Exp, nx);
  }

  return rewrapAs(result, SMTExprKind::FPNeg);
}

SMTExprRef SMTSolverImpl::mkFPIsInfiniteImpl(const SMTExprRef &Exp) {
  unsigned eWidth = Exp->Sort->getFPExponentWidth();
  unsigned sWidth = Exp->Sort->getFPSignificandBits();
  SMTExprRef pInf = mkFPInf(*this, eWidth, sWidth, false);
  SMTExprRef nInf = mkFPInf(*this, eWidth, sWidth, true);
  SMTExprRef result = mkOr(mkEqual(Exp, pInf), mkEqual(Exp, nInf));
  return rewrapAs(result, SMTExprKind::FPIsInfinite);
}

SMTExprRef SMTSolverImpl::mkFPIsNaNImpl(const SMTExprRef &Exp) {
  // Extract the exponent and significand
  SMTExprRef exp = extractExp(*this, Exp);
  SMTExprRef sig = extractSig(*this, Exp);

  // exp == 1^n , sig != 0
  SMTExprRef topExp = mkTopExp(*this, exp->getWidth());

  SMTExprRef zero = mkBVFromDec(0, sig->getWidth());
  SMTExprRef sigIsNotZero = mkNot(mkEqual(sig, zero));
  SMTExprRef expIsTop = mkEqual(exp, topExp);
  SMTExprRef result = mkAnd(expIsTop, sigIsNotZero);
  return rewrapAs(result, SMTExprKind::FPIsNaN);
}

SMTExprRef SMTSolverImpl::mkFPIsSubnormalImpl(const SMTExprRef &Exp) {
  // Extract the exponent
  SMTExprRef exp = extractExp(*this, Exp);

  SMTExprRef zero = mkBVFromDec(0, exp->getWidth());
  SMTExprRef zExp = mkEqual(exp, zero);
  SMTExprRef isZero = mkFPIsZero(Exp);
  SMTExprRef nIsZero = mkNot(isZero);
  SMTExprRef result = mkAnd(nIsZero, zExp);
  return rewrapAs(result, SMTExprKind::FPIsSubnormal);
}

// Shifts a significand left so its leading one lands in the top position,
// lowering the exponent by the same amount but never below the minimum
// normal exponent (any further shortfall is what makes a subnormal). Exp is
// the ebits+2 signed working exponent. LzCorrection is subtracted from the
// raw leading-zero count for callers whose significand carries guard bits
// above the binary point.
static void renormalize(SMTSolverImpl &S, SMTExprRef &Exp, SMTExprRef &Sig,
                        unsigned ebits, unsigned LzCorrection) {
  const unsigned exp_sz = ebits + 2;
  SMTExprRef zero_e2 = S.mkBVFromDec(0, exp_sz);
  SMTExprRef min_exp = S.mkBVSignExt(mkMinExp(S, ebits), 2);
  SMTExprRef sig_lz = mkLeadingZeros(S, Sig, exp_sz);
  if (LzCorrection != 0)
    sig_lz = S.mkBVSub(sig_lz, S.mkBVFromDec(LzCorrection, exp_sz));
  SMTExprRef max_exp_delta = S.mkBVSub(Exp, min_exp);
  SMTExprRef sig_lz_capped =
      S.mkIte(S.mkBVSle(sig_lz, max_exp_delta), sig_lz, max_exp_delta);
  SMTExprRef renorm_delta =
      S.mkIte(S.mkBVSle(zero_e2, sig_lz_capped), sig_lz_capped, zero_e2);
  assert(renorm_delta->getWidth() == exp_sz);
  Exp = S.mkBVSub(Exp, renorm_delta);
  Sig = S.mkBVShl(Sig, fitBVZeroExt(S, renorm_delta, Sig->getWidth()));
}

SMTExprRef SMTSolverImpl::mkFPIsNormalImpl(const SMTExprRef &Exp) {
  // Normal iff the exponent is neither all zeros (zero, subnormal) nor all
  // ones (infinity, NaN).
  SMTExprRef exp = extractExp(*this, Exp);
  unsigned W = exp->getWidth();
  SMTExprRef result = mkAnd(mkNot(mkEqual(exp, mkBotExp(*this, W))),
                            mkNot(mkEqual(exp, mkTopExp(*this, W))));
  return rewrapAs(result, SMTExprKind::FPIsNormal);
}

SMTExprRef SMTSolverImpl::mkFPIsZeroImpl(const SMTExprRef &Exp) {
  // Both -0 and 0 should return true

  // Extract everything but the sign bit
  SMTExprRef ew_sw = extractExpSig(*this, Exp);

  // Then compare it with zero of the same size
  SMTExprRef result = mkEqual(ew_sw, mkBVFromDec(0, Exp->getWidth() - 1));
  return rewrapAs(result, SMTExprKind::FPIsZero);
}

SMTExprRef SMTSolverImpl::mkFPIsNegativeImpl(const SMTExprRef &Exp) {
  // NaN has no sign in SMT-LIB: it is neither negative nor positive, so the
  // sign bit alone is not enough.
  SMTExprRef result = mkAnd(mkNot(mkFPIsNaN(Exp)), mkIsNeg(*this, Exp));
  return rewrapAs(result, SMTExprKind::FPIsNegative);
}

SMTExprRef SMTSolverImpl::mkFPIsPositiveImpl(const SMTExprRef &Exp) {
  SMTExprRef result = mkAnd(mkNot(mkFPIsNaN(Exp)), mkIsPos(*this, Exp));
  return rewrapAs(result, SMTExprKind::FPIsPositive);
}

SMTExprRef SMTSolverImpl::mkFPMulImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS,
                                      const SMTExprRef &R) {
  assert(LHS->getWidth() == RHS->getWidth());
  assert(LHS->Sort->getFPExponentWidth() == RHS->Sort->getFPExponentWidth());

  unsigned ebits = LHS->Sort->getFPExponentWidth();
  unsigned sbits = LHS->Sort->getFPSignificandBits();

  SMTExprRef nan = mkFPNaN(*this, ebits, sbits, false);
  SMTExprRef nzero = mkFPZero(*this, ebits, sbits, true);
  SMTExprRef pzero = mkFPZero(*this, ebits, sbits, false);
  SMTExprRef ninf = mkFPInf(*this, ebits, sbits, true);
  SMTExprRef pinf = mkFPInf(*this, ebits, sbits, false);

  SMTExprRef x_is_nan = mkFPIsNaN(LHS);
  SMTExprRef x_is_zero = mkFPIsZero(LHS);
  SMTExprRef x_is_pos = mkIsPos(*this, LHS);
  SMTExprRef y_is_nan = mkFPIsNaN(RHS);
  SMTExprRef y_is_zero = mkFPIsZero(RHS);
  SMTExprRef y_is_pos = mkIsPos(*this, RHS);

  // (x is NaN) || (y is NaN) -> that operand's NaN, quieted (see
  // quietNaNOf). `nan` is kept for the invalid cases below, where neither
  // operand was a NaN.
  SMTExprRef c1 = mkOr(x_is_nan, y_is_nan);
  SMTExprRef v1 =
      mkIte(x_is_nan, quietNaNOf(*this, LHS), quietNaNOf(*this, RHS));

  // (x is +oo) -> if (y is 0) then NaN else inf with y's sign.
  SMTExprRef c2 = mkIsPInf(*this, LHS);
  SMTExprRef y_sgn_inf = mkIte(y_is_pos, pinf, ninf);
  SMTExprRef v2 = mkIte(y_is_zero, nan, y_sgn_inf);

  // (y is +oo) -> if (x is 0) then NaN else inf with x's sign.
  SMTExprRef c3 = mkIsPInf(*this, RHS);
  SMTExprRef x_sgn_inf = mkIte(x_is_pos, pinf, ninf);
  SMTExprRef v3 = mkIte(x_is_zero, nan, x_sgn_inf);

  // (x is -oo) -> if (y is 0) then NaN else inf with -y's sign.
  SMTExprRef c4 = mkIsNInf(*this, LHS);
  SMTExprRef neg_y_sgn_inf = mkIte(y_is_pos, ninf, pinf);
  SMTExprRef v4 = mkIte(y_is_zero, nan, neg_y_sgn_inf);

  // (y is -oo) -> if (x is 0) then NaN else inf with -x's sign.
  SMTExprRef c5 = mkIsNInf(*this, RHS);
  SMTExprRef neg_x_sgn_inf = mkIte(x_is_pos, ninf, pinf);
  SMTExprRef v5 = mkIte(x_is_zero, nan, neg_x_sgn_inf);

  // (x is 0) || (y is 0) -> x but with sign = x.sign ^ y.sign
  SMTExprRef c6 = mkOr(x_is_zero, y_is_zero);
  SMTExprRef sign_xor = mkXor(x_is_pos, y_is_pos);
  SMTExprRef v6 = mkIte(sign_xor, nzero, pzero);

  // else comes the actual multiplication.
  SMTExprRef a_sgn, a_sig, a_exp, a_lz;
  SMTExprRef b_sgn, b_sig, b_exp, b_lz;
  // Normalized. round() renormalizes the significand, but it cannot
  // recover an exponent that was never right: an unnormalized subnormal
  // reports an exponent understated by its leading-zero count, and the
  // a_lz/b_lz subtractions below are what correct it.
  unpack(*this, LHS, a_sgn, a_sig, a_exp, a_lz, true);
  unpack(*this, RHS, b_sgn, b_sig, b_exp, b_lz, true);

  SMTExprRef a_sig_ext = mkBVZeroExt(a_sig, sbits);
  SMTExprRef b_sig_ext = mkBVZeroExt(b_sig, sbits);

  SMTExprRef res_sgn, res_sig, res_exp;
  res_sgn = mkBVXor(a_sgn, b_sgn);

  res_exp = productExp(*this, a_exp, a_lz, b_exp, b_lz, ebits, sbits);

  SMTExprRef product = mkBVMul(a_sig_ext, b_sig_ext);

  assert(product->getWidth() == 2 * sbits);

  SMTExprRef h_p = mkBVExtract(2 * sbits - 1, sbits, product);
  SMTExprRef l_p = mkBVExtract(sbits - 1, 0, product);

  SMTExprRef rbits;
  if (sbits >= 4) {
    SMTExprRef sticky = mkBVRedOr(mkBVExtract(sbits - 4, 0, product));
    rbits = mkBVConcat(mkBVExtract(sbits - 1, sbits - 3, product), sticky);
  } else
    rbits = mkBVConcat(l_p, mkBVFromDec(0, 4 - sbits));

  assert(rbits->getWidth() == 4);
  res_sig = mkBVConcat(h_p, rbits);

  SMTExprRef v7 = round(R, res_sgn, res_sig, res_exp, ebits, sbits);

  // And finally, we tie them together.
  SMTExprRef result = mkIte(c6, v6, v7);
  result = mkIte(c5, v5, result);
  result = mkIte(c4, v4, result);
  result = mkIte(c3, v3, result);
  result = mkIte(c2, v2, result);
  result = mkIte(c1, v1, result);
  return rewrapAs(result, SMTExprKind::FPMul);
}

SMTExprRef SMTSolverImpl::mkFPDivImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS,
                                      const SMTExprRef &R) {
  assert(LHS->getWidth() == RHS->getWidth());
  assert(LHS->Sort->getFPExponentWidth() == RHS->Sort->getFPExponentWidth());

  unsigned ebits = LHS->Sort->getFPExponentWidth();
  unsigned sbits = LHS->Sort->getFPSignificandBits();

  SMTExprRef nan = mkFPNaN(*this, ebits, sbits, false);
  SMTExprRef nzero = mkFPZero(*this, ebits, sbits, true);
  SMTExprRef pzero = mkFPZero(*this, ebits, sbits, false);
  SMTExprRef ninf = mkFPInf(*this, ebits, sbits, true);
  SMTExprRef pinf = mkFPInf(*this, ebits, sbits, false);

  SMTExprRef x_is_nan = mkFPIsNaN(LHS);
  SMTExprRef x_is_zero = mkFPIsZero(LHS);
  SMTExprRef x_is_pos = mkIsPos(*this, LHS);
  SMTExprRef x_is_inf = mkFPIsInfinite(LHS);
  SMTExprRef y_is_nan = mkFPIsNaN(RHS);
  SMTExprRef y_is_zero = mkFPIsZero(RHS);
  SMTExprRef y_is_pos = mkIsPos(*this, RHS);
  SMTExprRef y_is_inf = mkFPIsInfinite(RHS);

  // (x is NaN) || (y is NaN) -> that operand's NaN, quieted (see
  // quietNaNOf). `nan` is kept for the invalid cases below, where neither
  // operand was a NaN.
  SMTExprRef c1 = mkOr(x_is_nan, y_is_nan);
  SMTExprRef v1 =
      mkIte(x_is_nan, quietNaNOf(*this, LHS), quietNaNOf(*this, RHS));

  // (x is +oo) -> if (y is oo) then NaN else inf with y's sign.
  SMTExprRef c2 = mkIsPInf(*this, LHS);
  SMTExprRef y_sgn_inf = mkIte(y_is_pos, pinf, ninf);
  SMTExprRef v2 = mkIte(y_is_inf, nan, y_sgn_inf);

  // (y is +oo) -> if (x is oo) then NaN else 0 with sign x.sgn ^ y.sgn
  SMTExprRef c3 = mkIsPInf(*this, RHS);
  SMTExprRef signs_xor = mkXor(x_is_pos, y_is_pos);
  SMTExprRef xy_zero = mkIte(signs_xor, nzero, pzero);
  SMTExprRef v3 = mkIte(x_is_inf, nan, xy_zero);

  // (x is -oo) -> if (y is oo) then NaN else inf with -y's sign.
  SMTExprRef c4 = mkIsNInf(*this, LHS);
  SMTExprRef neg_y_sgn_inf = mkIte(y_is_pos, ninf, pinf);
  SMTExprRef v4 = mkIte(y_is_inf, nan, neg_y_sgn_inf);

  // (y is -oo) -> if (x is oo) then NaN else 0 with sign x.sgn ^ y.sgn
  SMTExprRef c5 = mkIsNInf(*this, RHS);
  SMTExprRef v5 = mkIte(x_is_inf, nan, xy_zero);

  // (y is 0) -> if (x is 0) then NaN else inf with xor sign.
  const SMTExprRef &c6 = y_is_zero;
  SMTExprRef sgn_inf = mkIte(signs_xor, ninf, pinf);
  SMTExprRef v6 = mkIte(x_is_zero, nan, sgn_inf);

  // (x is 0) -> result is zero with sgn = x.sgn^y.sgn
  // This is a special case to avoid problems with the unpacking of zero.
  const SMTExprRef &c7 = x_is_zero;
  SMTExprRef v7 = mkIte(signs_xor, nzero, pzero);

  // else comes the actual division.
  SMTExprRef a_sgn, a_sig, a_exp, a_lz;
  SMTExprRef b_sgn, b_sig, b_exp, b_lz;
  // Normalized, for the same reason as multiply: an unnormalized
  // subnormal reports an understated exponent that round() cannot fix.
  unpack(*this, LHS, a_sgn, a_sig, a_exp, a_lz, true);
  unpack(*this, RHS, b_sgn, b_sig, b_exp, b_lz, true);

  unsigned extra_bits = sbits + 2;
  SMTExprRef a_sig_ext = mkBVConcat(a_sig, mkBVFromDec(0, sbits + extra_bits));
  SMTExprRef b_sig_ext = mkBVZeroExt(b_sig, sbits + extra_bits);

  SMTExprRef a_exp_ext = mkBVSignExt(a_exp, 2);
  SMTExprRef b_exp_ext = mkBVSignExt(b_exp, 2);

  SMTExprRef res_sgn = mkBVXor(a_sgn, b_sgn);

  SMTExprRef a_lz_ext = mkBVZeroExt(a_lz, 2);
  SMTExprRef b_lz_ext = mkBVZeroExt(b_lz, 2);

  SMTExprRef res_exp =
      mkBVSub(mkBVSub(a_exp_ext, a_lz_ext), mkBVSub(b_exp_ext, b_lz_ext));

  // b_sig_ext can't be 0 here, so it's safe to use OP_BUDIV_I
  SMTExprRef quotient = mkBVUDiv(a_sig_ext, b_sig_ext);

  assert(quotient->getWidth() == (sbits + sbits + extra_bits));

  SMTExprRef sticky = mkBVRedOr(mkBVExtract(extra_bits - 2, 0, quotient));
  SMTExprRef res_sig = mkBVConcat(
      mkBVExtract(extra_bits + sbits + 1, extra_bits - 1, quotient), sticky);

  // Bits above the rounded result signal a quotient too large for the
  // format. The slice spans [2*sbits+extra_bits-1 : extra_bits+sbits+2],
  // which is empty for sbits < 3 -- there are no such bits, so overflow is
  // impossible and an extract there would invert.
  SMTExprRef too_large =
      sbits >= 3
          ? mkEqual(mkBVRedOr(mkBVExtract(sbits + sbits + extra_bits - 1,
                                          extra_bits + sbits + 2, quotient)),
                    mkBVOne1(*this))
          : mkBool(false);
  SMTExprRef c8 = too_large;
  SMTExprRef v8 = mkIte(signs_xor, ninf, pinf);

  assert(res_sig->getWidth() == (sbits + 4));

  SMTExprRef res_sig_lz = mkLeadingZeros(*this, res_sig, sbits + 4);
  SMTExprRef res_sig_shift_amount =
      mkBVSub(res_sig_lz, mkBVFromDec(1, sbits + 4));
  SMTExprRef shift_cond = mkBVUle(res_sig_lz, mkBVFromDec(1, sbits + 4));
  SMTExprRef res_sig_shifted = mkBVShl(res_sig, res_sig_shift_amount);
  // The shift amount is (sbits+4) wide and the exponent (ebits+2); either
  // can be the narrower, so fit rather than extract. The amount is a leading
  // -zero count less one, so it is small and non-negative here, and a
  // zero-extension preserves it.
  SMTExprRef res_exp_shifted =
      mkBVSub(res_exp, fitBVZeroExt(*this, res_sig_shift_amount, ebits + 2));
  res_sig = mkIte(shift_cond, res_sig, res_sig_shifted);
  res_exp = mkIte(shift_cond, res_exp, res_exp_shifted);

  SMTExprRef v9 = round(R, res_sgn, res_sig, res_exp, ebits, sbits);

  // And finally, we tie them together.
  SMTExprRef result = mkIte(c8, v8, v9);
  result = mkIte(c7, v7, result);
  result = mkIte(c6, v6, result);
  result = mkIte(c5, v5, result);
  result = mkIte(c4, v4, result);
  result = mkIte(c3, v3, result);
  result = mkIte(c2, v2, result);
  result = mkIte(c1, v1, result);
  return rewrapAs(result, SMTExprKind::FPDiv);
}

SMTExprRef SMTSolverImpl::mkFPRemImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  unsigned ebits = LHS->Sort->getFPExponentWidth();
  unsigned sbits = LHS->Sort->getFPSignificandBits();

  SMTExprRef nan = mkFPNaN(*this, ebits, sbits, false);
  SMTExprRef nzero = mkFPZero(*this, ebits, sbits, true);
  SMTExprRef pzero = mkFPZero(*this, ebits, sbits, false);

  SMTExprRef x_is_nan = mkFPIsNaN(LHS);
  SMTExprRef x_is_zero = mkFPIsZero(LHS);
  SMTExprRef x_is_inf = mkFPIsInfinite(LHS);
  SMTExprRef y_is_nan = mkFPIsNaN(RHS);
  SMTExprRef y_is_zero = mkFPIsZero(RHS);
  SMTExprRef y_is_inf = mkFPIsInfinite(RHS);

  // (x is NaN) || (y is NaN) -> that operand's NaN, quieted (see
  // quietNaNOf). `nan` is kept for the invalid cases below, where neither
  // operand was a NaN.
  SMTExprRef c1 = mkOr(x_is_nan, y_is_nan);
  SMTExprRef v1 =
      mkIte(x_is_nan, quietNaNOf(*this, LHS), quietNaNOf(*this, RHS));

  // (x is +-oo) -> NaN
  const SMTExprRef &c2 = x_is_inf;
  const SMTExprRef &v2 = nan;

  // (y is +-oo) -> x
  const SMTExprRef &c3 = y_is_inf;
  const SMTExprRef &v3 = LHS;

  // (y is 0) -> NaN.
  const SMTExprRef &c4 = y_is_zero;
  const SMTExprRef &v4 = nan;

  // (x is 0) -> x
  const SMTExprRef &c5 = x_is_zero;
  const SMTExprRef &v5 = pzero;

  // exp(x) < exp(y) - 1 -> x, since then |x| < |y|/2 already and the IEEE
  // remainder, which lies in [-|y|/2, |y|/2], is x itself.
  SMTExprRef x_sgn = extractSgn(*this, LHS);
  SMTExprRef x_exp = extractExp(*this, LHS);
  SMTExprRef y_exp = extractExp(*this, RHS);

  // else the actual remainder.
  // max. exponent difference is (2^ebits) - 3
  SMTExprRef zero_ebits = mkBVFromDec(0, ebits);
  SMTExprRef one_ebits = mkBVFromDec(1, ebits);
  SMTExprRef y_exp_m1 = mkBVSub(y_exp, one_ebits);
  SMTExprRef xe_lt_yem1 = mkBVUlt(x_exp, y_exp_m1);
  SMTExprRef ye_neq_zero = mkNot(mkEqual(y_exp, zero_ebits));
  SMTExprRef c6 = mkAnd(ye_neq_zero, xe_lt_yem1);
  const SMTExprRef &v6 = LHS;

  SMTExprRef a_sgn, a_sig, a_exp, a_lz;
  SMTExprRef b_sgn, b_sig, b_exp, b_lz;
  unpack(*this, LHS, a_sgn, a_sig, a_exp, a_lz, true);
  unpack(*this, RHS, b_sgn, b_sig, b_exp, b_lz, true);

  SMTExprRef a_exp_ext = mkBVSignExt(a_exp, 2);
  SMTExprRef b_exp_ext = mkBVSignExt(b_exp, 2);
  SMTExprRef a_lz_ext = mkBVZeroExt(a_lz, 2);
  SMTExprRef b_lz_ext = mkBVZeroExt(b_lz, 2);

  // ebits+2 bits hold the maximal normalized difference
  // (2^ebits - 3) + (sbits - 1) only while sbits <= 2^ebits + 3; every IEEE
  // format satisfies this, and the classic encoding had the same bound.
  SMTExprRef exp_diff =
      mkBVSub(mkBVSub(a_exp_ext, a_lz_ext), mkBVSub(b_exp_ext, b_lz_ext));
  SMTExprRef neg_exp_diff = mkBVNeg(exp_diff);
  SMTExprRef zero_ebits_p2 = mkBVFromDec(0, ebits + 2);
  SMTExprRef one_ebits_p2 = mkBVFromDec(1, ebits + 2);
  SMTExprRef two_ebits_p2 = mkBVFromDec(2, ebits + 2);
  SMTExprRef exp_diff_is_neg = mkBVSle(exp_diff, zero_ebits_p2);

  // The classic (Z3-style) encoding shifts the dividend significand left by
  // up to 2^ebits bits and divides, creating enormous bit-vectors. Instead,
  // compute the same remainder with modular arithmetic over ~2*sbits-bit
  // values: with d = exp_diff, M = b_sig, the candidate remainder is
  // (a_sig * 2^d) mod M, and 2^d mod 2M is computed by square-and-multiply
  // over the bits of d. Reducing modulo 2M instead of M also yields the
  // integer quotient's parity, needed for the ties-to-even adjustment below:
  // (a_sig * 2^d) mod 2M == (q mod 2)*M + r.
  //
  // Both significands carry a factor of 8 (three low guard bits) so the
  // negative-d path keeps fractional bits, mirroring the classic encoding.

  // d <= 0: |x| < 2|y| at these scales, so the integer quotient is 0 or 1
  // and the remainder needs only a compare-and-subtract. The shift below is
  // well-defined for any d: bvlshr yields 0 once the amount reaches the
  // width. This path's value is discarded by the ite when d > 0.
  const unsigned wn = sbits + 4;
  const unsigned wshift = std::max(wn, ebits + 2);
  SMTExprRef a8 = mkBVZeroExt(mkBVConcat(a_sig, mkBVZero3(*this)), 1);
  SMTExprRef b8 = mkBVZeroExt(mkBVConcat(b_sig, mkBVZero3(*this)), 1);
  SMTExprRef shifted_neg = mkBVLshr(
      wshift > wn ? mkBVZeroExt(a8, wshift - wn) : a8,
      wshift > ebits + 2 ? mkBVZeroExt(neg_exp_diff, wshift - (ebits + 2))
                         : neg_exp_diff);
  if (wshift > wn)
    shifted_neg = mkBVExtract(wn - 1, 0, shifted_neg);
  SMTExprRef q_one_neg = mkBVUge(shifted_neg, b8);
  SMTExprRef rem_neg = mkIte(q_one_neg, mkBVSub(shifted_neg, b8), shifted_neg);
  SMTExprRef even_neg = mkNot(q_one_neg);

  // d > 0: square-and-multiply over the bits of d. d is positive here, so
  // its sign bit is clear and bits [ebits:0] cover the whole value.
  const unsigned w2 = sbits + 2;
  const unsigned W = 2 * sbits + 3;
  SMTExprRef one_W = mkBVFromDec(1, W);
  SMTExprRef m2_W =
      mkBVZeroExt(mkBVConcat(b_sig, mkBVZero1(*this)), W - (sbits + 1));
  // Processing MSB-first, after consuming the top `lead` bits the
  // accumulator is 2^(d >> (ebits+1-lead)), which stays within [1, 2M] (and
  // congruent mod 2M) as long as 2^lead - 1 <= sbits. Those first rounds
  // therefore collapse into a single shift of 1, skipping their
  // multiply/remainder pairs.
  unsigned lead = 0;
  while (lead < ebits + 1 && ((1ull << (lead + 1)) - 1) <= sbits)
    ++lead;
  SMTExprRef acc;
  if (lead > 0) {
    SMTExprRef top_bits = mkBVExtract(ebits, ebits + 1 - lead, exp_diff);
    acc = mkBVShl(mkBVFromDec(1, w2), mkBVZeroExt(top_bits, w2 - lead));
  } else {
    acc = mkBVFromDec(1, w2);
  }
  for (int i = static_cast<int>(ebits) - static_cast<int>(lead); i >= 0; --i) {
    SMTExprRef sq = mkBVMul(mkBVZeroExt(acc, W - w2), mkBVZeroExt(acc, W - w2));
    SMTExprRef bit_set =
        mkEqual(mkBVExtract(static_cast<unsigned>(i), static_cast<unsigned>(i),
                            exp_diff),
                mkBVOne1(*this));
    SMTExprRef dbl = mkIte(bit_set, mkBVShl(sq, one_W), sq);
    acc = mkBVExtract(w2 - 1, 0, mkBVURem(dbl, m2_W));
  }
  SMTExprRef prod =
      mkBVMul(mkBVZeroExt(a_sig, W - sbits), mkBVZeroExt(acc, W - w2));
  SMTExprRef r2 = mkBVExtract(w2 - 1, 0, mkBVURem(prod, m2_W));
  SMTExprRef m_w2 = mkBVZeroExt(b_sig, 2);
  SMTExprRef q_odd_pos = mkBVUge(r2, m_w2);
  SMTExprRef r_pos = mkIte(q_odd_pos, mkBVSub(r2, m_w2), r2);
  SMTExprRef rem_pos =
      mkBVConcat(mkBVExtract(sbits, 0, r_pos), mkBVZero3(*this));
  SMTExprRef even_pos = mkNot(q_odd_pos);

  SMTExprRef huge_div_is_even = mkIte(exp_diff_is_neg, even_neg, even_pos);

  // Round the remainder candidate to the target format first.
  SMTExprRef rndd_sgn = a_sgn;
  SMTExprRef rndd_exp = mkBVSub(b_exp_ext, b_lz_ext);
  SMTExprRef rndd_sig = mkIte(exp_diff_is_neg, rem_neg, rem_pos);
  SMTExprRef rne_bv = mkRM(RM::ROUND_TO_EVEN, FPEncoding::BV);
  SMTExprRef rndd_sig_lz = mkLeadingZeros(*this, rndd_sig, ebits + 2);

  SMTExprRef rndd_exp_eq_y_exp = mkEqual(rndd_sig_lz, one_ebits_p2);
  SMTExprRef rndd_exp_eq_y_exp_m1 = mkEqual(rndd_sig_lz, two_ebits_p2);

  SMTExprRef y_sig_ext = mkBVConcat(mkBVZeroExt(b_sig, 2), mkBVZero2(*this));
  SMTExprRef y_sig_le_rndd_sig = mkBVSle(y_sig_ext, rndd_sig);
  SMTExprRef y_sig_eq_rndd_sig = mkEqual(y_sig_ext, rndd_sig);

  // Adjust ties to match IEEE remainder: remainder(x, y) = x - n*y where n is
  // the nearest integral quotient, with ties going to the even n.
  SMTExprRef adj_cnd =
      mkOr(mkOr(mkAnd(rndd_exp_eq_y_exp, y_sig_le_rndd_sig),
                mkAnd(mkAnd(rndd_exp_eq_y_exp_m1, y_sig_le_rndd_sig),
                      mkNot(y_sig_eq_rndd_sig))),
           mkAnd(mkAnd(rndd_exp_eq_y_exp_m1, y_sig_eq_rndd_sig),
                 mkNot(huge_div_is_even)));

  SMTExprRef rndd = round(rne_bv, rndd_sgn, rndd_sig, rndd_exp, ebits, sbits);
  SMTExprRef add_cnd = mkNot(mkEqual(rndd_sgn, b_sgn));
  SMTExprRef adjusted_rhs = mkIte(add_cnd, RHS, mkFPNeg(RHS));
  SMTExprRef adjusted = mkFPAdd(rndd, adjusted_rhs, rne_bv);
  SMTExprRef v7 = mkIte(adj_cnd, adjusted, rndd);

  SMTExprRef result = mkIte(c6, v6, v7);
  result = mkIte(c5, v5, result);
  result = mkIte(c4, v4, result);
  result = mkIte(c3, v3, result);
  result = mkIte(c2, v2, result);
  result = mkIte(c1, v1, result);

  // IEEE remainder keeps the sign of the dividend, including signed zero.
  SMTExprRef result_is_zero = mkFPIsZero(result);
  SMTExprRef zeros = mkIte(mkEqual(x_sgn, mkBVZero1(*this)), pzero, nzero);
  result = mkIte(result_is_zero, zeros, result);
  return rewrapAs(result, SMTExprKind::FPRem);
}

static inline void addCore(SMTSolver &S, unsigned int SWidth,
                           unsigned int EWidth, const SMTExprRef &CSgn,
                           const SMTExprRef &CSig, const SMTExprRef &CExp,
                           const SMTExprRef &DSgn, const SMTExprRef &DSig,
                           const SMTExprRef &DExp, SMTExprRef &ResSgn,
                           SMTExprRef &ResSig, SMTExprRef &ResExp) {
  // c/d are now such that c_exp >= d_exp.
  SMTExprRef exp_delta = S.mkBVSub(CExp, DExp);

  if (log2i(SWidth + 2) < EWidth + 2) {
    // cap the delta
    SMTExprRef cap = S.mkBVFromDec(SWidth + 2, EWidth + 2);
    SMTExprRef cap_le_delta = S.mkBVUle(cap, S.mkBVZeroExt(exp_delta, 2));
    SMTExprRef exp_delta_ext = S.mkBVZeroExt(exp_delta, 2);
    exp_delta = S.mkIte(cap_le_delta, cap, exp_delta_ext);
    exp_delta = S.mkBVExtract(EWidth - 1, 0, exp_delta);
  }

  // Three extra bits for c/d
  SMTExprRef new_CSig = S.mkBVConcat(CSig, mkBVZero3(S));
  SMTExprRef new_DSig = S.mkBVConcat(DSig, mkBVZero3(S));

  // Alignment shift with sticky bit computation.
  SMTExprRef big_d_sig = S.mkBVConcat(new_DSig, S.mkBVFromDec(0, SWidth + 3));

  // exp_delta is capped at SWidth + 2 whenever EWidth could hold more, so it
  // fits the shifter even when the exponent is wider than the significand.
  SMTExprRef shifted_big =
      S.mkBVLshr(big_d_sig, fitBVZeroExt(S, exp_delta, 2 * (SWidth + 3)));
  SMTExprRef shifted_d_sig =
      S.mkBVExtract((2 * (SWidth + 3) - 1), (SWidth + 3), shifted_big);

  SMTExprRef sticky_raw = S.mkBVExtract(SWidth + 2, 0, shifted_big);
  SMTExprRef nil_sbit3 = S.mkBVFromDec(0, SWidth + 3);
  SMTExprRef one_sbit3 = S.mkBVFromDec(1, SWidth + 3);
  SMTExprRef sticky_eq = S.mkEqual(sticky_raw, nil_sbit3);
  SMTExprRef sticky = S.mkIte(sticky_eq, nil_sbit3, one_sbit3);

  shifted_d_sig = S.mkBVOr(shifted_d_sig, sticky);

  SMTExprRef eq_sgn = S.mkEqual(CSgn, DSgn);

  // two extra bits for catching the overflow.
  new_CSig = S.mkBVZeroExt(new_CSig, 2);
  shifted_d_sig = S.mkBVZeroExt(shifted_d_sig, 2);

  assert(new_CSig->getWidth() == SWidth + 5);
  assert(shifted_d_sig->getWidth() == SWidth + 5);

  SMTExprRef c_plus_d = S.mkBVAdd(new_CSig, shifted_d_sig);
  SMTExprRef c_minus_d = S.mkBVSub(new_CSig, shifted_d_sig);
  SMTExprRef sum = S.mkIte(eq_sgn, c_plus_d, c_minus_d);

  SMTExprRef sign_bv = S.mkBVExtract(SWidth + 4, SWidth + 4, sum);
  SMTExprRef n_sum = S.mkBVNeg(sum);

  SMTExprRef not_c_sgn = S.mkBVNot(CSgn);
  SMTExprRef not_d_sgn = S.mkBVNot(DSgn);
  SMTExprRef not_sign_bv = S.mkBVNot(sign_bv);
  SMTExprRef res_sgn_c1 = S.mkBVAnd(S.mkBVAnd(not_c_sgn, DSgn), sign_bv);
  SMTExprRef res_sgn_c2 = S.mkBVAnd(S.mkBVAnd(CSgn, not_d_sgn), not_sign_bv);
  SMTExprRef res_sgn_c3 = S.mkBVAnd(CSgn, DSgn);
  ResSgn = S.mkBVOr(S.mkBVOr(res_sgn_c1, res_sgn_c2), res_sgn_c3);

  SMTExprRef one_1 = mkBVOne1(S);
  SMTExprRef res_sig_eq = S.mkEqual(sign_bv, one_1);
  SMTExprRef sig_abs = S.mkIte(res_sig_eq, n_sum, sum);

  ResSig = S.mkBVExtract(SWidth + 3, 0, sig_abs);
  ResExp = S.mkBVSignExt(CExp, 2); // rounder requires 2 extra bits!
}

SMTExprRef SMTSolverImpl::mkFPAddImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS,
                                      const SMTExprRef &R) {
  assert(LHS->getWidth() == RHS->getWidth());
  assert(LHS->Sort->getFPExponentWidth() == RHS->Sort->getFPExponentWidth());

  unsigned ebits = LHS->Sort->getFPExponentWidth();
  unsigned sbits = LHS->Sort->getFPSignificandBits();

  SMTExprRef nan = mkFPNaN(*this, ebits, sbits, false);
  SMTExprRef nzero = mkFPZero(*this, ebits, sbits, true);
  SMTExprRef pzero = mkFPZero(*this, ebits, sbits, false);

  SMTExprRef x_is_nan = mkFPIsNaN(LHS);
  SMTExprRef x_is_zero = mkFPIsZero(LHS);
  SMTExprRef x_is_neg = mkIsNeg(*this, LHS);
  SMTExprRef x_is_inf = mkFPIsInfinite(LHS);
  SMTExprRef y_is_nan = mkFPIsNaN(RHS);
  SMTExprRef y_is_zero = mkFPIsZero(RHS);
  SMTExprRef y_is_neg = mkIsNeg(*this, RHS);
  SMTExprRef y_is_inf = mkFPIsInfinite(RHS);

  SMTExprRef c1 = mkOr(x_is_nan, y_is_nan);
  // IEEE-754 propagates an input NaN's payload; the first NaN operand
  // wins, matching every hardware FPU. `nan` stays for the genuinely
  // invalid cases below, where neither operand was a NaN.
  SMTExprRef v1 =
      mkIte(x_is_nan, quietNaNOf(*this, LHS), quietNaNOf(*this, RHS));

  const SMTExprRef &c2 = x_is_inf;
  const SMTExprRef &nx = x_is_neg;
  const SMTExprRef &ny = y_is_neg;
  SMTExprRef nx_xor_ny = mkXor(nx, ny);
  SMTExprRef inf_xor = mkAnd(y_is_inf, nx_xor_ny);
  SMTExprRef v2 = mkIte(inf_xor, nan, LHS);

  const SMTExprRef &c3 = y_is_inf;
  SMTExprRef xy_is_neg = mkXor(x_is_neg, y_is_neg);
  SMTExprRef v3_and = mkAnd(x_is_inf, xy_is_neg);
  SMTExprRef v3 = mkIte(v3_and, nan, RHS);

  SMTExprRef c4 = mkAnd(x_is_zero, y_is_zero);
  SMTExprRef signs_and = mkAnd(x_is_neg, y_is_neg);
  SMTExprRef signs_xor = mkXor(x_is_neg, y_is_neg);
  SMTExprRef rm_is_to_neg = mkIsRM(*this, R, RM::ROUND_TO_MINUS_INF);
  SMTExprRef rm_and_xor = mkAnd(rm_is_to_neg, signs_xor);
  SMTExprRef neg_cond = mkOr(signs_and, rm_and_xor);
  SMTExprRef v4 = mkIte(neg_cond, nzero, pzero);
  SMTExprRef v4_and = mkAnd(x_is_neg, y_is_neg);
  v4 = mkIte(v4_and, LHS, v4);

  const SMTExprRef &c5 = x_is_zero;
  const SMTExprRef &v5 = RHS;

  const SMTExprRef &c6 = y_is_zero;
  const SMTExprRef &v6 = LHS;

  // Actual addition.
  SMTExprRef a_sgn, a_sig, a_exp, a_lz;
  SMTExprRef b_sgn, b_sig, b_exp, b_lz;
  unpack(*this, LHS, a_sgn, a_sig, a_exp, a_lz, false);
  unpack(*this, RHS, b_sgn, b_sig, b_exp, b_lz, false);

  SMTExprRef swap_cond = mkBVSle(a_exp, b_exp);

  SMTExprRef c_sgn = mkIte(swap_cond, b_sgn, a_sgn);
  SMTExprRef c_sig = mkIte(swap_cond, b_sig, a_sig); // has sbits
  SMTExprRef c_exp = mkIte(swap_cond, b_exp, a_exp); // has ebits
  SMTExprRef d_sgn = mkIte(swap_cond, a_sgn, b_sgn);
  SMTExprRef d_sig = mkIte(swap_cond, a_sig, b_sig); // has sbits
  SMTExprRef d_exp = mkIte(swap_cond, a_exp, b_exp); // has ebits

  SMTExprRef res_sgn, res_sig, res_exp;
  addCore(*this, sbits, ebits, c_sgn, c_sig, c_exp, d_sgn, d_sig, d_exp,
          res_sgn, res_sig, res_exp);

  SMTExprRef nil_sbit4 = mkBVFromDec(0, sbits + 4);
  SMTExprRef is_zero_sig = mkEqual(res_sig, nil_sbit4);

  SMTExprRef zero_case = mkIte(rm_is_to_neg, nzero, pzero);

  SMTExprRef rounded = round(R, res_sgn, res_sig, res_exp, ebits, sbits);

  SMTExprRef v7 = mkIte(is_zero_sig, zero_case, rounded);

  SMTExprRef result = mkIte(c6, v6, v7);
  result = mkIte(c5, v5, result);
  result = mkIte(c4, v4, result);
  result = mkIte(c3, v3, result);
  result = mkIte(c2, v2, result);
  result = mkIte(c1, v1, result);
  return rewrapAs(result, SMTExprKind::FPAdd);
}

SMTExprRef SMTSolverImpl::mkFPSubImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS,
                                      const SMTExprRef &R) {
  SMTExprRef result = mkFPAdd(LHS, mkFPNeg(RHS), R);
  return rewrapAs(result, SMTExprKind::FPSub);
}

SMTExprRef SMTSolverImpl::mkFPSqrtImpl(const SMTExprRef &Exp,
                                       const SMTExprRef &RM) {
  unsigned ebits = Exp->Sort->getFPExponentWidth();
  unsigned sbits = Exp->Sort->getFPSignificandBits();

  SMTExprRef nan = mkFPNaN(*this, ebits, sbits, false);

  SMTExprRef x_is_nan = mkFPIsNaN(Exp);

  SMTExprRef zero1 = mkBVZero1(*this);
  SMTExprRef one1 = mkBVOne1(*this);

  // (x is NaN) -> that NaN, quieted (see quietNaNOf). `nan` below is for
  // the invalid case, a negative non-NaN operand.
  const SMTExprRef &c1 = x_is_nan;
  SMTExprRef v1 = quietNaNOf(*this, Exp);

  // (x is +oo) -> +oo
  SMTExprRef c2 = mkIsPInf(*this, Exp);
  const SMTExprRef &v2 = Exp;

  // (x is +-0) -> +-0
  SMTExprRef c3 = mkFPIsZero(Exp);
  const SMTExprRef &v3 = Exp;

  // (x < 0) -> NaN
  SMTExprRef c4 = mkIsNeg(*this, Exp);
  const SMTExprRef &v4 = nan;

  // else comes the actual square root.

  SMTExprRef a_sgn, a_sig, a_exp, a_lz;
  unpack(*this, Exp, a_sgn, a_sig, a_exp, a_lz, true);

  assert(a_sig->getWidth() == sbits);
  assert(a_exp->getWidth() == ebits);

  const SMTExprRef res_sgn = zero1;

  unsigned X = expLzNeedsWideBits(ebits, sbits) ? 2 : 1;
  SMTExprRef real_exp = mkBVSub(mkBVSignExt(a_exp, X), mkBVZeroExt(a_lz, X));
  SMTExprRef res_exp =
      mkBVSignExt(mkBVExtract(ebits + X - 1, 1, real_exp), 3 - X);

  SMTExprRef e_is_odd = mkEqual(mkBVExtract(0, 0, real_exp), one1);

  SMTExprRef a_z = mkBVConcat(a_sig, zero1);
  SMTExprRef z_a = mkBVConcat(zero1, a_sig);
  SMTExprRef sig_prime = mkIte(e_is_odd, a_z, z_a);
  assert(sig_prime->getWidth() == sbits + 1);

  // This is algorithm 10.2 in the Handbook of Floating-Point Arithmetic
  SMTExprRef Q =
      mkBVFromBin(pow2Bits(sbits + 3, 0, false, sbits + 5), sbits + 5);
  SMTExprRef R = mkBVSub(mkBVConcat(sig_prime, mkBVZero4(*this)), Q);
  SMTExprRef S = Q;

  SMTExprRef T;
  for (unsigned i = 0; i < sbits + 3; i++) {
    S = mkBVConcat(zero1, mkBVExtract(sbits + 4, 1, S));

    SMTExprRef twoQ_plus_S =
        mkBVAdd(mkBVConcat(Q, zero1), mkBVConcat(zero1, S));
    T = mkBVSub(mkBVConcat(R, zero1), twoQ_plus_S);

    assert(Q->getWidth() == sbits + 5);
    assert(R->getWidth() == sbits + 5);
    assert(S->getWidth() == sbits + 5);
    assert(T->getWidth() == sbits + 6);

    SMTExprRef T_lsds5 = mkBVExtract(sbits + 5, sbits + 5, T);
    SMTExprRef t_lt_0 = mkEqual(T_lsds5, one1);

    SMTExprRef Q_or_S = mkBVOr(Q, S);
    Q = mkIte(t_lt_0, Q, Q_or_S);
    SMTExprRef R_shftd = mkBVConcat(mkBVExtract(sbits + 3, 0, R), zero1);
    SMTExprRef T_lsds4 = mkBVExtract(sbits + 4, 0, T);
    R = mkIte(t_lt_0, R_shftd, T_lsds4);
  }

  SMTExprRef zero_sbits5 = mkBVFromDec(0, sbits + 5);
  SMTExprRef is_exact = mkEqual(R, zero_sbits5);

  SMTExprRef last = mkBVExtract(0, 0, Q);
  SMTExprRef rest = mkBVExtract(sbits + 3, 1, Q);
  SMTExprRef rest_ext = mkBVZeroExt(rest, 1);
  SMTExprRef last_ext = mkBVZeroExt(last, sbits + 3);
  SMTExprRef one_sbits4 = mkBVFromDec(1, sbits + 4);
  SMTExprRef sticky = mkIte(is_exact, last_ext, one_sbits4);
  SMTExprRef res_sig = mkBVOr(rest_ext, sticky);

  assert(res_sig->getWidth() == sbits + 4);

  SMTExprRef v5 = round(RM, res_sgn, res_sig, res_exp, ebits, sbits);

  // And finally, we tie them together.
  SMTExprRef result = mkIte(c4, v4, v5);
  result = mkIte(c3, v3, result);
  result = mkIte(c2, v2, result);
  result = mkIte(c1, v1, result);
  return rewrapAs(result, SMTExprKind::FPSqrt);
}

SMTExprRef SMTSolverImpl::mkFPFMAImpl(const SMTExprRef &X, const SMTExprRef &Y,
                                      const SMTExprRef &Z,
                                      const SMTExprRef &R) {
  assert(X->getWidth() == Y->getWidth());
  assert(X->Sort->getFPExponentWidth() == Y->Sort->getFPExponentWidth());

  unsigned ebits = X->Sort->getFPExponentWidth();
  unsigned sbits = X->Sort->getFPSignificandBits();

  SMTExprRef nan = mkFPNaN(*this, ebits, sbits, false);
  SMTExprRef nzero = mkFPZero(*this, ebits, sbits, true);
  SMTExprRef pzero = mkFPZero(*this, ebits, sbits, false);
  SMTExprRef ninf = mkFPInf(*this, ebits, sbits, true);
  SMTExprRef pinf = mkFPInf(*this, ebits, sbits, false);

  SMTExprRef x_is_nan = mkFPIsNaN(X);
  SMTExprRef x_is_zero = mkFPIsZero(X);
  SMTExprRef x_is_pos = mkIsPos(*this, X);
  SMTExprRef x_is_neg = mkIsNeg(*this, X);
  SMTExprRef x_is_inf = mkFPIsInfinite(X);
  SMTExprRef y_is_nan = mkFPIsNaN(Y);
  SMTExprRef y_is_zero = mkFPIsZero(Y);
  SMTExprRef y_is_pos = mkIsPos(*this, Y);
  SMTExprRef y_is_neg = mkIsNeg(*this, Y);
  SMTExprRef y_is_inf = mkFPIsInfinite(Y);
  SMTExprRef z_is_nan = mkFPIsNaN(Z);
  SMTExprRef z_is_zero = mkFPIsZero(Z);
  SMTExprRef z_is_neg = mkIsNeg(*this, Z);
  SMTExprRef z_is_inf = mkFPIsInfinite(Z);

  SMTExprRef rm_is_to_neg = mkIsRM(*this, R, RM::ROUND_TO_MINUS_INF);

  SMTExprRef inf_xor = mkXor(x_is_neg, y_is_neg);
  inf_xor = mkXor(inf_xor, z_is_neg);
  SMTExprRef inf_cond = mkAnd(z_is_inf, inf_xor);

  // (x is NaN) || (y is NaN) || (z is NaN) -> that operand's NaN, quieted
  // (see quietNaNOf), first one winning. `nan` is kept for the invalid
  // cases below, where no operand was a NaN.
  SMTExprRef c1 = mkOr(mkOr(x_is_nan, y_is_nan), z_is_nan);
  SMTExprRef v1 =
      mkIte(x_is_nan, quietNaNOf(*this, X),
            mkIte(y_is_nan, quietNaNOf(*this, Y), quietNaNOf(*this, Z)));

  // (x is +oo) -> if (y is 0) then NaN else inf with y's sign.
  SMTExprRef c2 = mkAnd(x_is_inf, x_is_pos);
  SMTExprRef y_sgn_inf = mkIte(y_is_pos, pinf, ninf);
  SMTExprRef inf_or = mkOr(y_is_zero, inf_cond);
  SMTExprRef v2 = mkIte(inf_or, nan, y_sgn_inf);

  // (y is +oo) -> if (x is 0) then NaN else inf with x's sign.
  SMTExprRef c3 = mkAnd(y_is_inf, y_is_pos);
  SMTExprRef x_sgn_inf = mkIte(x_is_pos, pinf, ninf);
  inf_or = mkOr(x_is_zero, inf_cond);
  SMTExprRef v3 = mkIte(inf_or, nan, x_sgn_inf);

  // (x is -oo) -> if (y is 0) then NaN else inf with -y's sign.
  SMTExprRef c4 = mkAnd(x_is_inf, x_is_neg);
  SMTExprRef neg_y_sgn_inf = mkIte(y_is_pos, ninf, pinf);
  inf_or = mkOr(y_is_zero, inf_cond);
  SMTExprRef v4 = mkIte(inf_or, nan, neg_y_sgn_inf);

  // (y is -oo) -> if (x is 0) then NaN else inf with -x's sign.
  SMTExprRef c5 = mkAnd(y_is_inf, y_is_neg);
  SMTExprRef neg_x_sgn_inf = mkIte(x_is_pos, ninf, pinf);
  inf_or = mkOr(x_is_zero, inf_cond);
  SMTExprRef v5 = mkIte(inf_or, nan, neg_x_sgn_inf);

  // z is +-INF -> z.
  const SMTExprRef &c6 = z_is_inf;
  const SMTExprRef &v6 = Z;

  // (x is 0) || (y is 0) -> z
  SMTExprRef c7 = mkOr(x_is_zero, y_is_zero);
  SMTExprRef xy_sgn = mkXor(x_is_neg, y_is_neg);

  SMTExprRef xyz_sgn = mkXor(xy_sgn, z_is_neg);
  SMTExprRef c71 = mkAnd(z_is_zero, xyz_sgn);

  SMTExprRef zero_cond = mkIte(rm_is_to_neg, nzero, pzero);
  SMTExprRef v7 = mkIte(c71, zero_cond, Z);

  // else comes the fused multiplication.
  SMTExprRef one_1 = mkBVOne1(*this);

  SMTExprRef a_sgn, a_sig, a_exp, a_lz;
  SMTExprRef b_sgn, b_sig, b_exp, b_lz;
  SMTExprRef c_sgn, c_sig, c_exp, c_lz;
  // Normalized, unlike mul and div: swap_cond below compares the product's
  // exponent against the addend's, and unnormalized exponents understate a
  // subnormal by its leading-zero count, misaligning the addend.
  unpack(*this, X, a_sgn, a_sig, a_exp, a_lz, true);
  unpack(*this, Y, b_sgn, b_sig, b_exp, b_lz, true);
  unpack(*this, Z, c_sgn, c_sig, c_exp, c_lz, true);

  SMTExprRef c_lz_ext = mkBVZeroExt(c_lz, 2);

  SMTExprRef a_sig_ext = mkBVZeroExt(a_sig, sbits);
  SMTExprRef b_sig_ext = mkBVZeroExt(b_sig, sbits);

  SMTExprRef c_exp_ext = mkBVSignExt(c_exp, 2);

  SMTExprRef mul_sgn = mkBVXor(a_sgn, b_sgn);

  SMTExprRef mul_exp =
      productExp(*this, a_exp, a_lz, b_exp, b_lz, ebits, sbits);

  SMTExprRef mul_sig = mkBVMul(a_sig_ext, b_sig_ext);

  assert(mul_sig->getWidth() == 2 * sbits);
  assert(mul_exp->getWidth() == ebits + 2);

  // The product has the form [-1][0].[2*sbits - 2].

  // Extend c
  SMTExprRef c_sig_ext =
      mkBVZeroExt(mkBVConcat(c_sig, mkBVFromDec(0, sbits + 2)), 1);
  c_exp_ext = mkBVSub(c_exp_ext, c_lz_ext);
  mul_sig = mkBVConcat(mul_sig, mkBVZero3(*this));

  assert(mul_sig->getWidth() == 2 * sbits + 3);
  assert(c_sig_ext->getWidth() == 2 * sbits + 3);

  SMTExprRef swap_cond = mkBVSle(mul_exp, c_exp_ext);

  SMTExprRef e_sgn = mkIte(swap_cond, c_sgn, mul_sgn);
  SMTExprRef e_sig = mkIte(swap_cond, c_sig_ext, mul_sig); // has 2 * sbits + 3
  SMTExprRef e_exp = mkIte(swap_cond, c_exp_ext, mul_exp); // has ebits + 2
  SMTExprRef f_sgn = mkIte(swap_cond, mul_sgn, c_sgn);
  SMTExprRef f_sig = mkIte(swap_cond, mul_sig, c_sig_ext); // has 2 * sbits + 3
  SMTExprRef f_exp = mkIte(swap_cond, mul_exp, c_exp_ext); // has ebits + 2

  assert(e_sig->getWidth() == 2 * sbits + 3);
  assert(f_sig->getWidth() == 2 * sbits + 3);
  assert(e_exp->getWidth() == ebits + 2);
  assert(f_exp->getWidth() == ebits + 2);

  SMTExprRef exp_delta = mkBVSub(e_exp, f_exp);

  // cap the delta

  SMTExprRef cap = mkBVFromDec(2 * sbits + 3, ebits + 2);
  SMTExprRef cap_le_delta = mkBVUle(cap, exp_delta);
  exp_delta = mkIte(cap_le_delta, cap, exp_delta);
  assert(exp_delta->getWidth() == ebits + 2);

  // Alignment shift with sticky bit computation.
  // The delta is capped at 2*sbits+3 just above, so it always fits the
  // shifted value's width; fit rather than zero-extend, since ebits+2 can
  // exceed 3*sbits+3 when the exponent is wide next to a narrow significand.
  SMTExprRef shifted_big =
      mkBVLshr(mkBVConcat(f_sig, mkBVFromDec(0, sbits)),
               fitBVZeroExt(*this, exp_delta, 3 * sbits + 3));
  SMTExprRef shifted_f_sig = mkBVExtract(3 * sbits + 2, sbits, shifted_big);
  SMTExprRef alignment_sticky_raw = mkBVExtract(sbits - 1, 0, shifted_big);
  SMTExprRef alignment_sticky = mkBVRedOr(alignment_sticky_raw);
  assert(shifted_f_sig->getWidth() == 2 * sbits + 3);

  // Significant addition.
  // Two extra bits for the sign and for catching overflows.
  e_sig = mkBVZeroExt(e_sig, 2);
  shifted_f_sig = mkBVZeroExt(shifted_f_sig, 2);

  SMTExprRef eq_sgn = mkEqual(e_sgn, f_sgn);

  assert(e_sig->getWidth() == 2 * sbits + 5);
  assert(shifted_f_sig->getWidth() == 2 * sbits + 5);

  /* Jam the alignment sticky into the aligned operand before the one
   * add/sub. e_sig is always even (mul_sig and c_sig_ext both carry
   * trailing zeros), so the sum/difference LSB equals shifted_f_sig's LSB
   * and this is exactly equivalent to the conditional post-add/sub on an
   * even result -- without chaining a second full-width adder onto the
   * first. Same shape as addCore. */
  SMTExprRef sticky_wide = mkBVZeroExt(alignment_sticky, 2 * sbits + 4);
  shifted_f_sig = mkBVOr(shifted_f_sig, sticky_wide);
  SMTExprRef e_plus_f = mkBVAdd(e_sig, shifted_f_sig);
  SMTExprRef e_minus_f = mkBVSub(e_sig, shifted_f_sig);

  SMTExprRef sum = mkIte(eq_sgn, e_plus_f, e_minus_f);
  assert(sum->getWidth() == 2 * sbits + 5);

  SMTExprRef sign_bv = mkBVExtract(2 * sbits + 4, 2 * sbits + 4, sum);
  SMTExprRef n_sum = mkBVNeg(sum);

  SMTExprRef res_sig_eq = mkEqual(sign_bv, one_1);
  SMTExprRef sig_abs = mkIte(res_sig_eq, n_sum, sum);

  SMTExprRef not_e_sgn = mkBVNot(e_sgn);
  SMTExprRef not_f_sgn = mkBVNot(f_sgn);
  SMTExprRef not_sign_bv = mkBVNot(sign_bv);

  SMTExprRef res_sgn_c1 = mkBVAnd(mkBVAnd(not_e_sgn, f_sgn), sign_bv);
  SMTExprRef res_sgn_c2 = mkBVAnd(mkBVAnd(e_sgn, not_f_sgn), not_sign_bv);
  SMTExprRef res_sgn_c3 = mkBVAnd(e_sgn, f_sgn);
  SMTExprRef res_sgn = mkBVOr(mkBVOr(res_sgn_c1, res_sgn_c2), res_sgn_c3);

  // Result could have overflown into 4.xxx.
  assert(sig_abs->getWidth() == 2 * sbits + 5);
  SMTExprRef extra = mkBVExtract(2 * sbits + 4, 2 * sbits + 3, sig_abs);
  SMTExprRef extra_is_zero = mkEqual(extra, mkBVZero2(*this));

  SMTExprRef res_exp =
      mkIte(extra_is_zero, e_exp, mkBVAdd(e_exp, mkBVFromDec(1, ebits + 2)));

  // Renormalize; sig_abs carries two guard bits above the point.
  assert(sig_abs->getWidth() == 2 * sbits + 5);
  renormalize(*this, res_exp, sig_abs, ebits, 2);

  unsigned too_short = 0;
  if (sbits < 5) {
    too_short = 6 - sbits + 1;
    sig_abs = mkBVConcat(sig_abs, mkBVFromDec(0, too_short));
  }

  SMTExprRef sticky_h1 = mkBVExtract(sbits + too_short - 2, 0, sig_abs);
  SMTExprRef sig_abs_h1 =
      mkBVExtract(2 * sbits + too_short + 4, sbits - 1 + too_short, sig_abs);
  SMTExprRef sticky_h1_red = mkBVZeroExt(mkBVRedOr(sticky_h1), sbits + 5);
  SMTExprRef sig_abs_h1_f = mkBVOr(sig_abs_h1, sticky_h1_red);
  SMTExprRef res_sig_1 = mkBVExtract(sbits + 3, 0, sig_abs_h1_f);
  assert(sticky_h1->getWidth() == sbits + too_short - 1);
  assert(sig_abs_h1->getWidth() == sbits + 6);
  assert(sticky_h1_red->getWidth() == sbits + 6);
  assert(sig_abs_h1_f->getWidth() == sbits + 6);
  assert(res_sig_1->getWidth() == sbits + 4);

  SMTExprRef sig_abs_h2 =
      mkBVExtract(2 * sbits + too_short + 4, sbits + too_short, sig_abs);
  // h2 drops one bit more than h1, so it needs its own sticky over that
  // wider range. Reusing sticky_h1 loses bit (sbits + too_short - 1): the
  // rounder then sees an exact tie where the value is actually above the
  // halfway point and rounds to even instead of up.
  SMTExprRef sticky_h2 = mkBVExtract(sbits + too_short - 1, 0, sig_abs);
  SMTExprRef sticky_h2_red = mkBVZeroExt(mkBVRedOr(sticky_h2), sbits + 4);
  SMTExprRef sig_abs_h2_f = mkBVZeroExt(mkBVOr(sig_abs_h2, sticky_h2_red), 1);
  SMTExprRef res_sig_2 = mkBVExtract(sbits + 3, 0, sig_abs_h2_f);
  assert(sig_abs_h2->getWidth() == sbits + 5);
  assert(sticky_h2_red->getWidth() == sbits + 5);
  assert(sig_abs_h2_f->getWidth() == sbits + 6);
  assert(res_sig_2->getWidth() == sbits + 4);

  SMTExprRef res_sig = mkIte(extra_is_zero, res_sig_1, res_sig_2);

  assert(res_sig->getWidth() == sbits + 4);

  SMTExprRef nil_sbits4 = mkBVFromDec(0, sbits + 4);
  SMTExprRef is_zero_sig = mkEqual(res_sig, nil_sbits4);

  SMTExprRef zero_case = mkIte(rm_is_to_neg, nzero, pzero);

  SMTExprRef rounded = round(R, res_sgn, res_sig, res_exp, ebits, sbits);

  SMTExprRef v8 = mkIte(is_zero_sig, zero_case, rounded);

  // And finally, we tie them together.
  SMTExprRef result = mkIte(c7, v7, v8);
  result = mkIte(c6, v6, result);
  result = mkIte(c5, v5, result);
  result = mkIte(c4, v4, result);
  result = mkIte(c3, v3, result);
  result = mkIte(c2, v2, result);
  result = mkIte(c1, v1, result);
  return rewrapAs(result, SMTExprKind::FPFMA);
}

// fp.lt, or fp.leq when OrEqual: equal magnitudes then compare true, and so
// do two zeros of any sign.
static SMTExprRef mkFPLess(SMTSolver &S, const SMTExprRef &LHS,
                           const SMTExprRef &RHS, bool OrEqual) {
  SMTExprRef x_is_nan = S.mkFPIsNaN(LHS);
  SMTExprRef y_is_nan = S.mkFPIsNaN(RHS);
  SMTExprRef c1 = S.mkOr(x_is_nan, y_is_nan);
  SMTExprRef x_is_zero = S.mkFPIsZero(LHS);
  SMTExprRef y_is_zero = S.mkFPIsZero(RHS);
  SMTExprRef c2 = S.mkAnd(x_is_zero, y_is_zero);

  SMTExprRef x_sgn = extractSgn(S, LHS);
  SMTExprRef x_sig = extractSig(S, LHS);
  SMTExprRef x_exp = extractExp(S, LHS);

  SMTExprRef y_sgn = extractSgn(S, RHS);
  SMTExprRef y_sig = extractSig(S, RHS);
  SMTExprRef y_exp = extractExp(S, RHS);

  SMTExprRef one_1 = mkBVOne1(S);
  SMTExprRef nil_1 = mkBVZero1(S);
  SMTExprRef c3 = S.mkEqual(x_sgn, one_1);

  SMTExprRef y_sgn_eq_0 = S.mkEqual(y_sgn, nil_1);
  SMTExprRef y_lt_x_exp = S.mkBVUlt(y_exp, x_exp);
  SMTExprRef y_lt_x_sig =
      (OrEqual ? S.mkBVUle(y_sig, x_sig) : S.mkBVUlt(y_sig, x_sig));
  SMTExprRef y_eq_x_exp = S.mkEqual(y_exp, x_exp);
  SMTExprRef y_le_x_sig_exp = S.mkAnd(y_eq_x_exp, y_lt_x_sig);
  SMTExprRef t3_or = S.mkOr(y_lt_x_exp, y_le_x_sig_exp);
  SMTExprRef t3 = S.mkIte(y_sgn_eq_0, S.mkBool(true), t3_or);

  SMTExprRef y_sgn_eq_1 = S.mkEqual(y_sgn, one_1);
  SMTExprRef x_lt_y_exp = S.mkBVUlt(x_exp, y_exp);
  SMTExprRef x_eq_y_exp = S.mkEqual(x_exp, y_exp);
  SMTExprRef x_lt_y_sig =
      (OrEqual ? S.mkBVUle(x_sig, y_sig) : S.mkBVUlt(x_sig, y_sig));
  SMTExprRef x_le_y_sig_exp = S.mkAnd(x_eq_y_exp, x_lt_y_sig);
  SMTExprRef t4_or = S.mkOr(x_lt_y_exp, x_le_y_sig_exp);
  SMTExprRef t4 = S.mkIte(y_sgn_eq_1, S.mkBool(false), t4_or);

  SMTExprRef c3t3t4 = S.mkIte(c3, t3, t4);
  SMTExprRef c2else = S.mkIte(c2, S.mkBool(OrEqual), c3t3t4);
  return S.mkIte(c1, S.mkBool(false), c2else);
}

SMTExprRef SMTSolverImpl::mkFPLtImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return rewrapAs(mkFPLess(*this, LHS, RHS, false), SMTExprKind::FPLt);
}

SMTExprRef SMTSolverImpl::mkFPLeImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return rewrapAs(mkFPLess(*this, LHS, RHS, true), SMTExprKind::FPLe);
}

SMTExprRef SMTSolverImpl::mkFPEqualImpl(const SMTExprRef &LHS,
                                        const SMTExprRef &RHS) {
  // +0 and -0 should return true
  SMTExprRef isZeroLHS = mkFPIsZero(LHS);
  SMTExprRef isZeroRHS = mkFPIsZero(RHS);
  SMTExprRef bothZero = mkAnd(isZeroLHS, isZeroRHS);

  // Check if they are NaN
  SMTExprRef isNanLHS = mkFPIsNaN(LHS);
  SMTExprRef isNanRHS = mkFPIsNaN(RHS);
  SMTExprRef nan = mkOr(isNanLHS, isNanRHS);

  // Otherwise compare them bitwise
  SMTExprRef are_equal = mkEqual(LHS, RHS);

  // They are equal if they are either +0 and -0 (and vice-versa) or bitwise
  // equal and neither is NaN
  SMTExprRef result = mkAnd(mkOr(bothZero, are_equal), mkNot(nan));
  return rewrapAs(result, SMTExprKind::FPEqual);
}

SMTExprRef SMTSolverImpl::mkFPToFPImpl(const SMTExprRef &From,
                                       const SMTSortRef &To,
                                       const SMTExprRef &R) {
  unsigned from_sbits = From->Sort->getFPSignificandBits();
  unsigned from_ebits = From->Sort->getFPExponentWidth();
  unsigned to_sbits = To->getFPSignificandBits();
  unsigned to_ebits = To->getFPExponentWidth();

  if (from_sbits == to_sbits && from_ebits == to_ebits)
    return From;

  SMTExprRef pinf = mkFPInf(*this, to_ebits, to_sbits, false);
  SMTExprRef ninf = mkFPInf(*this, to_ebits, to_sbits, true);

  // NaN -> NaN, quieted, with the payload moved the way hardware moves it:
  // the significand field is left-aligned, so widening pads it on the
  // right and narrowing drops its low bits. A payload narrowed to zero
  // stays a NaN because the quiet bit is set after the move.
  SMTExprRef c1 = mkFPIsNaN(From);
  SMTExprRef payload = extractSig(*this, From);
  if (from_sbits < to_sbits)
    payload = mkBVConcat(payload, mkBVFromDec(0, to_sbits - from_sbits));
  else if (from_sbits > to_sbits)
    payload = mkBVExtract(from_sbits - 2, from_sbits - to_sbits, payload);
  SMTExprRef v1 = quietNaNOf(
      *this,
      mkBVToIEEEFP(mkBVConcat(extractSgn(*this, From),
                              mkBVConcat(mkTopExp(*this, to_ebits), payload)),
                   To));

  // +0 -> +0
  SMTExprRef c2 = mkIsPZero(*this, From);
  SMTExprRef v2 = mkFPZero(*this, to_ebits, to_sbits, false);

  // -0 -> -0
  SMTExprRef c3 = mkIsNZero(*this, From);
  SMTExprRef v3 = mkFPZero(*this, to_ebits, to_sbits, true);

  // +oo -> +oo
  SMTExprRef c4 = mkIsPInf(*this, From);
  const SMTExprRef &v4 = pinf;

  // -oo -> -oo
  SMTExprRef c5 = mkIsNInf(*this, From);
  const SMTExprRef &v5 = ninf;

  // otherwise: the actual conversion with rounding.
  SMTExprRef sgn, sig, exp, lz;
  // Normalized: collapsing the low bits into a sticky below would otherwise
  // fold away the significant bits of a subnormal source.
  unpack(*this, From, sgn, sig, exp, lz, true);

  SMTExprRef res_sgn = sgn;

  assert(sgn->getWidth() == 1);
  assert(sig->getWidth() == from_sbits);
  assert(exp->getWidth() == from_ebits);
  assert(lz->getWidth() == from_ebits);

  SMTExprRef res_sig;
  if (from_sbits < (to_sbits + 3)) {
    // make sure that sig has at least to_sbits + 3
    res_sig = mkBVConcat(sig, mkBVFromDec(0, to_sbits + 3 - from_sbits));
  } else if (from_sbits > (to_sbits + 3)) {
    // collapse the extra bits into a sticky bit.
    SMTExprRef high =
        mkBVExtract(from_sbits - 1, from_sbits - to_sbits - 2, sig);
    assert(high->getWidth() == to_sbits + 2);
    SMTExprRef low = mkBVExtract(from_sbits - to_sbits - 3, 0, sig);
    SMTExprRef sticky = mkBVRedOr(low);
    assert(sticky->getWidth() == 1);
    res_sig = mkBVConcat(high, sticky);
    assert(res_sig->getWidth() == to_sbits + 3);
  } else
    res_sig = sig;

  // extra zero in the front for the rounder.
  res_sig = mkBVZeroExt(res_sig, 1);
  assert(res_sig->getWidth() == to_sbits + 4);

  SMTExprRef res_exp;
  unsigned exp_lz_bits =
      from_ebits + (expLzNeedsWideBits(from_ebits, from_sbits) ? 2 : 1);
  if (exp_lz_bits <= to_ebits + 2) {
    res_exp = mkBVSignExt(exp, to_ebits - from_ebits + 2);

    // subtract lz for subnormal numbers.
    SMTExprRef lz_ext = mkBVZeroExt(lz, to_ebits - from_ebits + 2);
    res_exp = mkBVSub(res_exp, lz_ext);
  } else {
    // Clamped even when from_ebits is to_ebits + 2, or to_ebits + 1 for a
    // wide source: exp - lz of a subnormal source then needs more bits than
    // to_ebits + 2, and would wrap.

    // subtract lz for subnormal numbers.
    // lz is unsigned (the narrow branch above zero-extends it too).
    SMTExprRef exp_sub_lz = mkBVSub(mkBVSignExt(exp, 2), mkBVZeroExt(lz, 2));

    // check whether exponent is within roundable (to_ebits+2) range.
    SMTExprRef max_exp = mkBVConcat(
        mkBVFromBin(pow2Bits(to_ebits, -1, false, to_ebits + 1), to_ebits + 1),
        mkBVZero1(*this));
    // -(2^(to_ebits+1)) + 2 == -(2^(to_ebits+1) - 2)
    SMTExprRef min_exp = mkBVFromBin(
        pow2Bits(to_ebits + 1, -2, true, to_ebits + 2), to_ebits + 2);

    SMTExprRef first_ovf_exp = mkBVFromBin(
        pow2Bits(to_ebits + 1, -1, false, from_ebits + 2), from_ebits + 2);
    SMTExprRef first_udf_exp =
        mkBVConcat(mkBVNeg(mkBVFromDec(1, from_ebits + 1 - to_ebits)),
                   mkBVFromDec(1, to_ebits + 1));

    SMTExprRef exp_in_range = mkBVExtract(to_ebits + 1, 0, exp_sub_lz);
    assert(exp_in_range->getWidth() == to_ebits + 2);

    SMTExprRef ovf_cond = mkBVSle(first_ovf_exp, exp_sub_lz);
    SMTExprRef udf_cond = mkBVSle(exp_sub_lz, first_udf_exp);

    res_exp = exp_in_range;
    res_exp = mkIte(ovf_cond, max_exp, res_exp);
    res_exp = mkIte(udf_cond, min_exp, res_exp);
  }

  assert(res_exp->getWidth() == to_ebits + 2);

  SMTExprRef rounded = round(R, res_sgn, res_sig, res_exp, to_ebits, to_sbits);

  // And finally, we tie them together.
  SMTExprRef result = mkIte(c5, v5, rounded);
  result = mkIte(c4, v4, result);
  result = mkIte(c3, v3, result);
  result = mkIte(c2, v2, result);
  result = mkIte(c1, v1, result);
  return rewrapAs(result, SMTExprKind::FPtoFP);
}

// Shared body of the two bit-vector to float conversions. Magnitude is the
// non-negative value to convert and SgnBit the resulting sign; the signed
// form passes |x| and x's top bit, the unsigned form passes x and 0.
//
// ((_ to_fp_unsigned eb sb) RM (_ BitVec m)) semantics: let n be the value
// of the operand; the result is +infinity if n is too large for a finite
// (_ FloatingPoint eb sb), otherwise the finite y with fp.to_real(y) closest
// to n under RM. The signed form is the same over the operand's two's
// complement value.
SMTExprRef SMTSolverImpl::bvToFPCore(const SMTExprRef &From,
                                     const SMTExprRef &Magnitude,
                                     const SMTExprRef &SgnBit,
                                     const SMTSortRef &To, const SMTExprRef &R,
                                     SMTExprKind Kind) {
  unsigned ebits = To->getFPExponentWidth();
  unsigned sbits = To->getFPSignificandBits();
  unsigned bv_sz = From->getWidth();

  // Special case: x == 0 -> +0 (the sign is dropped even for a signed
  // operand, since only the magnitude can be zero).
  SMTExprRef is_zero = mkEqual(From, mkBVFromDec(0, bv_sz));
  SMTExprRef pzero = mkFPZero(*this, ebits, sbits, false);

  // x is [bv_sz-1] . [bv_sz-2 ... 0] * 2^(bv_sz-1)
  // bv_sz-1 is the "1.0" bit for the rounder.
  SMTExprRef lz = mkLeadingZeros(*this, Magnitude, bv_sz);
  SMTExprRef shifted_sig = mkBVShl(Magnitude, lz);

  // shifted_sig is [bv_sz-1] . [bv_sz-2 ... 0] * 2^(bv_sz-1) * 2^(-lz)
  unsigned sig_sz = sbits + 4; // we want extra rounding bits.

  SMTExprRef sig_4, sticky;
  if (sig_sz <= bv_sz) {
    // one short
    sig_4 = mkBVExtract(bv_sz - 1, bv_sz - sig_sz + 1, shifted_sig);

    SMTExprRef sig_rest = mkBVExtract(bv_sz - sig_sz, 0, shifted_sig);
    sticky = mkBVRedOr(sig_rest);
    sig_4 = mkBVConcat(sig_4, sticky);
  } else {
    unsigned extra_bits = sig_sz - bv_sz;
    SMTExprRef extra_zeros = mkBVFromDec(0, extra_bits);
    sig_4 = mkBVConcat(shifted_sig, extra_zeros);
    lz = mkBVAdd(mkBVConcat(extra_zeros, lz), mkBVFromDec(extra_bits, sig_sz));
    bv_sz = bv_sz + extra_bits;
  }
  assert(sig_4->getWidth() == sig_sz);

  SMTExprRef s_exp = mkBVSub(mkBVFromDec(bv_sz - 2, bv_sz), lz);

  // s_exp = (bv_sz-2) + (-lz) signed
  assert(s_exp->getWidth() == bv_sz);

  unsigned exp_sz = ebits + 2; // (+2 for rounder)
  // s_exp is bv_sz wide and exp_sz is ebits+2; either can be the narrower,
  // so fit rather than extract. s_exp is a signed exponent, so widening
  // sign-extends.
  SMTExprRef exp_2 = fitBVSignExt(*this, s_exp, exp_sz);

  // The exponent is at most bv_sz, i.e., we need ld(bv_sz)+1 ebits.
  // exp < bv_sz (+sign bit which is [0])
  unsigned exp_worst_case_sz = log2i(bv_sz) + 1;

  // `<=`, not `<`: round() reads the exponent as signed, so a value
  // needing the full exp_sz bits is already unrepresentable and must be
  // clamped before round() consumes it. The boundary case is a binary16
  // target from a 64-bit operand, where both sides are 7.
  if (exp_sz <= exp_worst_case_sz) {
    // Take the maximum legal exponent; this
    // allows us to keep the most precision.
    SMTExprRef max_exp = mkMaxExp(*this, exp_sz);
    // Compare in whichever of the two widths is larger, so a target
    // exponent wider than the source does not underflow the extension.
    const unsigned cmp_w = std::max(bv_sz, exp_sz);
    SMTExprRef max_exp_bvsz = fitBVZeroExt(*this, max_exp, cmp_w);

    SMTExprRef exp_too_large =
        mkBVSle(mkBVAdd(max_exp_bvsz, mkBVFromDec(1, cmp_w)),
                fitBVSignExt(*this, s_exp, cmp_w));
    SMTExprRef zero_sig_sz = mkBVFromDec(0, sig_sz);
    sig_4 = mkIte(exp_too_large, zero_sig_sz, sig_4);
    exp_2 = mkIte(exp_too_large, max_exp, exp_2);
  }

  assert(sig_4->getWidth() == sbits + 4);
  assert(exp_2->getWidth() == ebits + 2);

  SMTExprRef v2 = round(R, SgnBit, sig_4, exp_2, ebits, sbits);
  SMTExprRef result = mkIte(is_zero, pzero, v2);
  return rewrapAs(result, Kind);
}

SMTExprRef SMTSolverImpl::mkSBVToFPImpl(const SMTExprRef &From,
                                        const SMTSortRef &To,
                                        const SMTExprRef &R) {
  SMTExprRef is_neg_bit = extractSgn(*this, From);
  SMTExprRef is_neg = mkEqual(is_neg_bit, mkBVOne1(*this));
  SMTExprRef x_abs = mkIte(is_neg, mkBVNeg(From), From);
  return bvToFPCore(From, x_abs, is_neg_bit, To, R, SMTExprKind::SBVtoFP);
}

SMTExprRef SMTSolverImpl::mkUBVToFPImpl(const SMTExprRef &From,
                                        const SMTSortRef &To,
                                        const SMTExprRef &R) {
  return bvToFPCore(From, From, mkBVZero1(*this), To, R, SMTExprKind::UBVtoFP);
}

SMTExprRef SMTSolverImpl::mkToBV(const SMTExprRef &Exp, bool isSigned,
                                 unsigned int ToWidth) {
  SMTExprRef rm = mkRM(RM::ROUND_TO_ZERO, FPEncoding::BV);
  SMTSortRef xs = Exp->Sort;

  unsigned ebits = xs->getFPExponentWidth();
  unsigned sbits = xs->getFPSignificandBits();
  unsigned bv_sz = ToWidth;

  SMTExprRef bv0 = mkBVZero1(*this);
  SMTExprRef bv1 = mkBVOne1(*this);

  SMTExprRef x_is_nan = mkFPIsNaN(Exp);
  SMTExprRef x_is_inf = mkFPIsInfinite(Exp);
  SMTExprRef x_is_zero = mkFPIsZero(Exp);
  SMTExprRef x_is_neg = mkIsNeg(*this, Exp);

  // NaN, Inf, or negative (except -0) -> unspecified
  SMTExprRef c1 = mkOr(x_is_nan, x_is_inf);
  // SMT-LIB leaves the result unspecified but still a function of the
  // operand: equal operands give equal results, different ones may differ.
  // One fresh symbol per width would force every undefined conversion in the
  // formula to agree. Read it from an array indexed by the operand's bits
  // instead (arrays work on every backend; uninterpreted functions do not),
  // with every NaN on one index since SMT-LIB has a single NaN. Reserved
  // name, so no user symbol can be this array.
  unsigned from_w = ebits + sbits; // sbits counts the hidden bit
  SMTExprRef canon_nan = mkIEEEFPToBV(mkFPNaN(*this, ebits, sbits, false));
  SMTExprRef index = mkIte(x_is_nan, canon_nan, mkIEEEFPToBV(Exp));
  SMTExprRef unspec_fn = mkSymbolUnchecked(
      std::string("__CAMADA_unspec_fp_to_") + (isSigned ? "s" : "u") + "bv" +
          std::to_string(ebits) + "_" + std::to_string(sbits) + "_" +
          std::to_string(ToWidth),
      mkArraySort(mkBVSort(from_w), mkBVSort(ToWidth)));
  SMTExprRef unspec_v = mkArraySelect(unspec_fn, index);
  const SMTExprRef &v1 = unspec_v;

  // +-0 -> 0
  const SMTExprRef &c2 = x_is_zero;
  SMTExprRef v2 = mkBVFromDec(0, ToWidth);

  // Otherwise...
  SMTExprRef sgn, sig, exp, lz;
  unpack(*this, Exp, sgn, sig, exp, lz, true);

  // sig is of the form +- [1].[sig] * 2^(exp-lz)
  assert(sgn->getWidth() == 1);
  assert(sig->getWidth() == sbits);
  assert(exp->getWidth() == ebits);
  assert(lz->getWidth() == ebits);

  unsigned sig_sz = sbits;
  if (sig_sz < (bv_sz + 3))
    sig = mkBVConcat(sig, mkBVFromDec(0, bv_sz - sig_sz + 3));
  sig_sz = sig->getWidth();
  assert(sig_sz >= (bv_sz + 3));

  // x is of the form +- [1].[sig][r][g][s] ... and at least bv_sz + 3 long
  SMTExprRef exp_m_lz = mkBVSub(mkBVSignExt(exp, 2), mkBVZeroExt(lz, 2));

  // big_sig is +- [... bv_sz+2 bits ...][1].[r][ ... sbits-1  ... ]
  SMTExprRef big_sig = mkBVConcat(mkBVZeroExt(sig, bv_sz + 2), bv0);
  unsigned big_sig_sz = sig_sz + 1 + bv_sz + 2;
  assert(big_sig->getWidth() == big_sig_sz);

  SMTExprRef is_neg_shift = mkBVSle(exp_m_lz, mkBVFromDec(0, ebits + 2));
  SMTExprRef shift = mkIte(is_neg_shift, mkBVNeg(exp_m_lz), exp_m_lz);
  if (ebits + 2 < big_sig_sz)
    shift = mkBVZeroExt(shift, big_sig_sz - ebits - 2);
  else if (ebits + 2 > big_sig_sz) {
    // Keep the low big_sig_sz bits, saturating if any upper bit is set.
    SMTExprRef upper = mkBVExtract(ebits + 1, big_sig_sz, shift);
    shift = mkBVExtract(big_sig_sz - 1, 0, shift);
    shift = mkIte(mkEqual(upper, mkBVFromDec(0, upper->getWidth())), shift,
                  mkBVFromDec(big_sig_sz - 1, big_sig_sz));
  }
  assert(shift->getWidth() == big_sig->getWidth());

  SMTExprRef shift_limit = mkBVFromDec(bv_sz + 2, shift->getWidth());
  shift = mkIte(mkBVUle(shift, shift_limit), shift, shift_limit);

  SMTExprRef big_sig_shifted =
      mkIte(is_neg_shift, mkBVLshr(big_sig, shift), mkBVShl(big_sig, shift));
  SMTExprRef int_part =
      mkBVExtract(big_sig_sz - 1, big_sig_sz - (bv_sz + 3), big_sig_shifted);
  assert(int_part->getWidth() == bv_sz + 3);
  SMTExprRef last = mkBVExtract(big_sig_sz - (bv_sz + 3),
                                big_sig_sz - (bv_sz + 3), big_sig_shifted);
  SMTExprRef round = mkBVExtract(big_sig_sz - (bv_sz + 4),
                                 big_sig_sz - (bv_sz + 4), big_sig_shifted);
  SMTExprRef stickies =
      mkBVExtract(big_sig_sz - (bv_sz + 5), 0, big_sig_shifted);
  SMTExprRef sticky = mkBVRedOr(stickies);

  SMTExprRef rounding_decision =
      mkRoundingDecision(*this, rm, sgn, last, round, sticky);
  assert(rounding_decision->getWidth() == 1);

  SMTExprRef inc = mkBVZeroExt(rounding_decision, bv_sz + 2);
  SMTExprRef pre_rounded = mkBVAdd(int_part, inc);

  SMTExprRef incd = mkEqual(rounding_decision, bv1);
  SMTExprRef pr_is_zero = mkEqual(pre_rounded, mkBVFromDec(0, bv_sz + 3));
  SMTExprRef ovfl = mkAnd(incd, pr_is_zero);

  SMTExprRef ul, in_range;
  if (!isSigned) {
    ul = mkBVZeroExt(mkBVNeg(mkBVFromDec(1, bv_sz)), 3);
    in_range =
        mkAnd(mkAnd(mkOr(mkNot(x_is_neg),
                         mkEqual(pre_rounded, mkBVFromDec(0, bv_sz + 3))),
                    mkNot(ovfl)),
              mkBVUle(pre_rounded, ul));
  } else {
    // Bounds of the signed target: ll = -2^(bv_sz-1), ul = 2^(bv_sz-1)-1,
    // built as bit strings rather than by concatenating a (bv_sz-1)-wide
    // value, which is a zero-width sort when bv_sz is 1.
    std::string LlBits(bv_sz + 3, '1');
    LlBits.replace(4, bv_sz - 1, bv_sz - 1, '0');
    SMTExprRef ll = mkBVFromBin(LlBits, mkBVSort(bv_sz + 3));
    std::string UlBits(bv_sz + 3, '0');
    UlBits.replace(4, bv_sz - 1, bv_sz - 1, '1');
    ul = mkBVFromBin(UlBits, mkBVSort(bv_sz + 3));
    ovfl = mkOr(ovfl, mkBVSle(pre_rounded, mkBVNeg(mkBVFromDec(1, bv_sz + 3))));
    pre_rounded = mkIte(x_is_neg, mkBVNeg(pre_rounded), pre_rounded);
    in_range = mkAnd(mkAnd(mkNot(ovfl), mkBVSle(ll, pre_rounded)),
                     mkBVSle(pre_rounded, ul));
  }

  SMTExprRef rounded = mkBVExtract(bv_sz - 1, 0, pre_rounded);

  SMTExprRef result = mkIte(mkNot(in_range), unspec_v, rounded);
  result = mkIte(c2, v2, result);
  return mkIte(c1, v1, result);
}

SMTExprRef SMTSolverImpl::mkFPToSBVImpl(const SMTExprRef &From,
                                        unsigned ToWidth) {
  SMTExprRef result = mkToBV(From, true, ToWidth);
  return rewrapAs(result, SMTExprKind::FPtoSBV);
}

SMTExprRef SMTSolverImpl::mkFPToUBVImpl(const SMTExprRef &From,
                                        unsigned ToWidth) {
  SMTExprRef result = mkToBV(From, false, ToWidth);
  return rewrapAs(result, SMTExprKind::FPtoUBV);
}

SMTExprRef SMTSolverImpl::mkFPToIntegralImpl(const SMTExprRef &From,
                                             const SMTExprRef &R) {
  unsigned ebits = From->Sort->getFPExponentWidth();
  unsigned sbits = From->Sort->getFPSignificandBits();
  SMTExprRef rm_is_rta = mkIsRM(*this, R, RM::ROUND_TO_AWAY);
  SMTExprRef rm_is_rte = mkIsRM(*this, R, RM::ROUND_TO_EVEN);
  SMTExprRef rm_is_rtp = mkIsRM(*this, R, RM::ROUND_TO_PLUS_INF);
  SMTExprRef rm_is_rtn = mkIsRM(*this, R, RM::ROUND_TO_MINUS_INF);
  SMTExprRef rm_is_rtz = mkIsRM(*this, R, RM::ROUND_TO_ZERO);

  SMTExprRef nzero = mkFPZero(*this, ebits, sbits, true);
  SMTExprRef pzero = mkFPZero(*this, ebits, sbits, false);

  // (x is NaN) -> that NaN, quieted (see quietNaNOf).
  SMTExprRef c1 = mkFPIsNaN(From);
  SMTExprRef v1 = quietNaNOf(*this, From);

  // (x is +-oo) -> x
  SMTExprRef c2 = mkFPIsInfinite(From);
  const SMTExprRef &v2 = From;

  // (x is +-0) -> x ; -0.0 -> -0.0, says IEEE754, Sec 5.9.
  SMTExprRef c3 = mkFPIsZero(From);
  const SMTExprRef &v3 = From;

  SMTExprRef one_1 = mkBVOne1(*this);
  SMTExprRef zero_1 = mkBVZero1(*this);

  SMTExprRef a_sgn, a_sig, a_exp, a_lz;
  unpack(*this, From, a_sgn, a_sig, a_exp, a_lz, true);

  SMTExprRef sgn_eq_1 = mkEqual(a_sgn, one_1);
  const SMTExprRef &x_is_neg = sgn_eq_1;
  SMTExprRef xzero = mkIte(sgn_eq_1, nzero, pzero);

  // exponent < 0 -> 0/1
  SMTExprRef x_is_denormal = mkFPIsSubnormal(From);
  SMTExprRef exp_h = mkBVExtract(ebits - 1, ebits - 1, a_exp);
  SMTExprRef exp_lt_zero = mkEqual(exp_h, one_1);
  SMTExprRef c4 = mkOr(exp_lt_zero, x_is_denormal);

  SMTExprRef pone = mkFPOne(*this, ebits, sbits, false);
  SMTExprRef none = mkFPOne(*this, ebits, sbits, true);
  SMTExprRef xone = mkIte(sgn_eq_1, none, pone);

  // The half/tie tests need the true exponent. For a subnormal, unpack
  // returns the format's minimum exponent and shifts the significand left by
  // a_lz, so the true exponent is a_exp - a_lz. With 2 exponent bits the
  // minimum exponent is 0, and comparing it unadjusted would round every
  // subnormal to +-1 in the nearest modes (Z3 7fe3c16d7, Z3Prover/z3#11139).
  SMTExprRef real_exp = mkBVSub(mkBVSignExt(a_exp, 1), mkBVZeroExt(a_lz, 1));
  SMTExprRef pow_2_sbitsm1 =
      mkBVFromBin(pow2Bits(sbits - 1, 0, false, sbits), sbits);
  SMTExprRef m1 = mkBVNeg(mkBVFromDec(1, ebits + 1));
  SMTExprRef t1 = mkEqual(a_sig, pow_2_sbitsm1);
  SMTExprRef t2 = mkEqual(real_exp, m1);
  SMTExprRef tie = mkAnd(t1, t2);

  SMTExprRef c421 = mkAnd(tie, rm_is_rte);
  SMTExprRef c422 = mkAnd(tie, rm_is_rta);
  SMTExprRef c423 = mkBVSle(real_exp, mkBVNeg(mkBVFromDec(2, ebits + 1)));

  SMTExprRef v42 = xone;
  v42 = mkIte(c423, xzero, v42);
  v42 = mkIte(c422, xone, v42);
  v42 = mkIte(c421, xzero, v42);

  SMTExprRef v4_rtp = mkIte(x_is_neg, nzero, pone);
  SMTExprRef v4_rtn = mkIte(x_is_neg, none, pzero);

  SMTExprRef v4 = mkIte(rm_is_rtp, v4_rtp, v42);
  v4 = mkIte(rm_is_rtn, v4_rtn, v4);
  v4 = mkIte(rm_is_rtz, xzero, v4);

  // exponent >= sbits-1 -> x is already an integer, return it unchanged.
  //
  // The comparison is signed over ebits bits, so it is only meaningful
  // when sbits-1 is representable as a positive signed ebits-bit value.
  // This is Z3's guard verbatim; log2i is the integer log2 it is written
  // against (floor(log2(n)) + 1 is n's bit length, and bitlen(n) <= k iff
  // n <= 2^k - 1, so the test is exact). A floating-point log2 reads
  // 4.17 > 4 for binary16 and wrongly disables the branch, leaving large
  // binary16 values to fall through the rounding path and come back
  // wrong.
  SMTExprRef exp_is_large = (ebits >= 2 && log2i(sbits - 1) + 1 <= ebits - 1)
                                ? mkBVSle(mkBVFromDec(sbits - 1, ebits), a_exp)
                                : mkBool(false);
  const SMTExprRef &c5 = exp_is_large;
  const SMTExprRef &v5 = From;

  // Actual conversion with rounding.
  // exponent >= 0 && exponent < sbits - 1
  SMTExprRef res_sgn = a_sgn;
  SMTExprRef res_exp = a_exp;

  assert(a_sig->getWidth() == sbits);
  assert(a_exp->getWidth() == ebits);

  SMTExprRef zero_s = mkBVFromDec(0, sbits);

  // The shift amount is (sbits-1) - exponent. It is applied to a 2*sbits
  // concat, so it has to be sbits wide there, but computing it in sbits
  // truncates the exponent when ebits > sbits. Compute it wide enough to
  // hold both, then narrow: the branch guarding this code has already
  // established 0 <= exponent < sbits-1, so the value fits.
  const unsigned shift_w = std::max(sbits, ebits) + 1;
  SMTExprRef shift_wide = mkBVSub(mkBVFromDec(sbits - 1, shift_w),
                                  fitBVZeroExt(*this, a_exp, shift_w));
  SMTExprRef shift = fitBVZeroExt(*this, shift_wide, sbits);
  SMTExprRef shifted_sig =
      mkBVLshr(mkBVConcat(a_sig, zero_s), mkBVConcat(zero_s, shift));
  SMTExprRef div = mkBVExtract(2 * sbits - 1, sbits, shifted_sig);
  SMTExprRef rem = mkBVExtract(sbits - 1, 0, shifted_sig);

  assert(shift->getWidth() == sbits);
  assert(div->getWidth() == sbits);
  assert(rem->getWidth() == sbits);

  SMTExprRef div_p1 = mkBVAdd(div, mkBVFromDec(1, sbits));

  SMTExprRef tie_pttrn = mkBVConcat(one_1, mkBVFromDec(0, sbits - 1));
  SMTExprRef tie2 = mkEqual(rem, tie_pttrn);
  SMTExprRef div_last = mkBVExtract(0, 0, div);
  SMTExprRef div_last_eq_1 = mkEqual(div_last, one_1);
  SMTExprRef rte_and_dl_eq_1 = mkAnd(rm_is_rte, div_last_eq_1);
  SMTExprRef rte_and_dl_eq_1_or_rta = mkOr(rte_and_dl_eq_1, rm_is_rta);
  SMTExprRef tie_pttrn_ule_rem = mkBVUle(tie_pttrn, rem);
  SMTExprRef tie2_c = mkIte(tie2, rte_and_dl_eq_1_or_rta, tie_pttrn_ule_rem);
  SMTExprRef v51 = mkIte(tie2_c, div_p1, div);

  SMTExprRef rem_eq_0 = mkEqual(rem, zero_s);
  SMTExprRef sgn_eq_zero = mkEqual(res_sgn, zero_1);
  SMTExprRef c521 = mkNot(rem_eq_0);
  c521 = mkAnd(c521, sgn_eq_zero);
  SMTExprRef v52 = mkIte(c521, div_p1, div);

  SMTExprRef sgn_eq_one = mkEqual(res_sgn, one_1);
  SMTExprRef c531 = mkNot(rem_eq_0);
  c531 = mkAnd(c531, sgn_eq_one);
  SMTExprRef v53 = mkIte(c531, div_p1, div);

  SMTExprRef c51 = mkOr(rm_is_rte, rm_is_rta);
  const SMTExprRef &c52 = rm_is_rtp;
  const SMTExprRef &c53 = rm_is_rtn;

  SMTExprRef res_sig = div;
  res_sig = mkIte(c53, v53, res_sig);
  res_sig = mkIte(c52, v52, res_sig);
  res_sig = mkIte(c51, v51, res_sig);

  assert(res_exp->getWidth() == ebits);
  assert(shift->getWidth() == sbits);

  SMTExprRef e_shift = fitBVSignExt(*this, shift_wide, ebits + 2);
  assert(e_shift->getWidth() == ebits + 2);
  res_exp = mkBVAdd(mkBVZeroExt(res_exp, 2), e_shift);

  assert(res_sgn->getWidth() == 1);
  assert(res_sig->getWidth() == sbits);
  assert(res_exp->getWidth() == ebits + 2);

  // Renormalize
  assert(res_sig->getWidth() == sbits);
  renormalize(*this, res_exp, res_sig, ebits, 0);

  res_exp = mkBVExtract(ebits - 1, 0, res_exp);
  res_exp = mkBias(*this, res_exp);
  res_sig = mkBVExtract(sbits - 2, 0, res_sig);
  SMTExprRef v6 = packFP(*this, res_sgn, res_exp, res_sig);

  // And finally, we tie them together.
  SMTExprRef result = mkIte(c5, v5, v6);
  result = mkIte(c4, v4, result);
  result = mkIte(c3, v3, result);
  result = mkIte(c2, v2, result);
  result = mkIte(c1, v1, result);
  return rewrapAs(result, SMTExprKind::FPtoIntegral);
}

SMTResult<std::string> SMTSolverImpl::getFPInBinImpl(const SMTExprRef &Exp) {
  return getBVInBin(Exp);
}

SMTExprRef SMTSolverImpl::mkFPFromBinImpl(const std::string &FP,
                                          unsigned EWidth) {
  SMTExprRef theExp = mkBVFromBin(FP, mkBVSort(FP.length()));
  return rewrapExprImpl(
      *theExp, mkFPSort(EWidth, FP.length() - EWidth - 1, FPEncoding::BV),
      SMTExprKind::FPConst);
}

SMTExprRef SMTSolverImpl::mkRMImpl(const RM &R) {
  SMTExprRef theExp = mkBVFromDec(static_cast<int64_t>(R), mkBVSort(3));
  return rewrapExprImpl(*theExp, mkRMSort(FPEncoding::BV),
                        SMTExprKind::RMConst);
}

SMTExprRef SMTSolverImpl::mkNaNImpl(const bool Sgn, const unsigned ExpWidth,
                                    const unsigned SigWidth) {
  // Always the same quiet NaN (IEEE-754 7.2): sgn = Sgn, exp = all 1,
  // sig = 10...0.
  SMTExprRef theExp =
      packFP(*this, mkSgnBit(*this, Sgn), mkTopExp(*this, ExpWidth),
             mkBVFromBin("1" + std::string(SigWidth - 2, '0'), SigWidth - 1));
  return rewrapAs(theExp, SMTExprKind::FPConst);
}

SMTExprRef SMTSolverImpl::mkInfImpl(const bool Sgn, const unsigned ExpWidth,
                                    const unsigned SigWidth) {
  SMTExprRef theExp = mkFPInfBits(*this, Sgn, ExpWidth, SigWidth);
  return rewrapAs(theExp, SMTExprKind::FPConst);
}

SMTExprRef SMTSolverImpl::mkBVToIEEEFPImpl(const SMTExprRef &Exp,
                                           const SMTSortRef &To) {
  return rewrapExprImpl(*Exp, To, SMTExprKind::BVToIEEEFP);
}

SMTExprRef SMTSolverImpl::mkIEEEFPToBVImpl(const SMTExprRef &Exp) {
  // In the encoded-FP fallback, FP values are represented as bitvectors.
  // Retag the expression to a plain BV sort so downstream BV operations and
  // equality checks do not see a distinct BVFP sort kind.
  return rewrapExprImpl(*Exp, mkBVSort(Exp->getWidth()),
                        SMTExprKind::IEEEFPToBV);
}

SMTExprRef SMTSolverImpl::round(const SMTExprRef &R, const SMTExprRef &Sgn,
                                SMTExprRef &Sig, SMTExprRef &Exp,
                                unsigned EWidth, unsigned SWidth) {
  // Assumptions: sig is of the form f[-1:0] . f[1:SWidth-1]
  // [guard,round,sticky],
  // i.e., it has 2 + (SWidth-1) + 3 = SWidth + 4 bits, where the first one is
  // in sgn. Furthermore, note that sig is an unsigned bit-vector, while exp is
  // signed.

  // The leading-zero count of the (SWidth + 4)-bit significand is used in
  // (EWidth + 2)-bit signed arithmetic below, so it must fit as a positive
  // value. mkFPSort rejects such formats for the BV encoding; this backstop
  // catches BVFP sorts minted through backend-internal routes (e.g.
  // MathSAT's bvfpView) that bypass the public sort constructor.
  fatalErrorIf(EWidth < 31 && SWidth + 4 > (1u << (EWidth + 1)) - 1,
               "Floating-point format unsupported by the BV rounder: the "
               "significand is too wide for the exponent width");

  assert(R->getWidth() == 3);
  assert(Sgn->getWidth() == 1);
  assert(Sig->getWidth() >= 5);
  assert(Exp->getWidth() >= 4);

  assert(Sig->getWidth() == SWidth + 4);
  assert(Exp->getWidth() == EWidth + 2);

  // Round() makes width-dependent extracts that underflow for degenerate
  // sorts (th_exp reads Exp[EWidth-1] and rest_sig reads Sig[SWidth-2:0]).
  // Camada's public mkFPSort enforces user-visible widths >= 1, and BVFP
  // sorts store SigWidth = user_sig + 1, so the invariants below hold for
  // every reachable FP arithmetic call today. The asserts encode the
  // contract for any future caller.
  assert(EWidth >= 1 && "round() requires EWidth >= 1");
  assert(SWidth >= 2 && "round() requires SWidth >= 2");

  SMTExprRef e_min = mkMinExp(*this, EWidth);
  SMTExprRef e_max = mkMaxExp(*this, EWidth);

  SMTExprRef one_1 = mkBVOne1(*this);
  SMTExprRef h_exp = mkBVExtract(EWidth + 1, EWidth + 1, Exp);
  SMTExprRef sh_exp = mkBVExtract(EWidth, EWidth, Exp);
  SMTExprRef th_exp = mkBVExtract(EWidth - 1, EWidth - 1, Exp);
  SMTExprRef e3 = mkEqual(h_exp, one_1);
  SMTExprRef e2 = mkEqual(sh_exp, one_1);
  SMTExprRef e1 = mkEqual(th_exp, one_1);
  SMTExprRef e21 = mkOr(e2, e1);
  SMTExprRef ne3 = mkNot(e3);
  SMTExprRef e_top_three = mkAnd(ne3, e21);

  SMTExprRef ext_emax = mkBVZeroExt(e_max, 2);
  SMTExprRef t_sig = mkBVExtract(SWidth + 3, SWidth + 3, Sig);
  SMTExprRef e_eq_emax = mkEqual(ext_emax, Exp);
  SMTExprRef sigm1 = mkEqual(t_sig, one_1);
  SMTExprRef e_eq_emax_and_sigm1 = mkAnd(e_eq_emax, sigm1);
  SMTExprRef OVF1 = mkOr(e_top_three, e_eq_emax_and_sigm1);

  // Yes: the backstop just above rejects any format where SWidth + 4 does
  // not fit, so by this point the count is guaranteed to. mkFPSort enforces
  // the same bound earlier for sorts built through the public constructor,
  // in terms of the user-visible SigWidth (SWidth - 1 here):
  // 2*SWidth + 5 <= 2^(EWidth+1) - 1, which is stricter than what the
  // rounder needs. Either way the ceiling is 2^(EWidth+1) - 1, the largest
  // positive value an (EWidth + 2)-bit signed vector holds. Both checks are
  // conditioned on EWidth < 31 to keep the shift itself in range.
  SMTExprRef lz = mkLeadingZeros(*this, Sig, EWidth + 2);

  SMTExprRef t = mkBVAdd(Exp, mkBVFromDec(1, EWidth + 2));
  t = mkBVSub(t, lz);
  t = mkBVSub(t, mkBVSignExt(e_min, 2));
  SMTExprRef TINY = mkBVSle(t, mkBVFromDec(-1, EWidth + 2));

  SMTExprRef beta = mkBVAdd(mkBVSub(Exp, lz), mkBVFromDec(1, EWidth + 2));

  SMTExprRef sigma_add = mkBVSub(Exp, mkBVSignExt(e_min, 2));
  sigma_add = mkBVAdd(sigma_add, mkBVFromDec(1, EWidth + 2));
  SMTExprRef sigma = mkIte(TINY, sigma_add, lz);

  // Normalization shift
  std::size_t sig_size = Sig->getWidth();
  assert(sig_size == SWidth + 4);
  assert(sigma->getWidth() == EWidth + 2);
  std::size_t sigma_size = EWidth + 2;

  SMTExprRef sigma_neg = mkBVNeg(sigma);
  SMTExprRef sigma_cap = mkBVFromDec(SWidth + 2, sigma_size);
  SMTExprRef sigma_le_cap = mkBVUle(sigma_neg, sigma_cap);
  SMTExprRef sigma_neg_capped = mkIte(sigma_le_cap, sigma_neg, sigma_cap);
  SMTExprRef sigma_lt_zero = mkBVSle(sigma, mkBVFromDec(-1, sigma_size));

  SMTExprRef sig_ext = mkBVConcat(Sig, mkBVFromDec(0, sig_size));
  // Both amounts fit the shifter: the right shift is capped at SWidth + 2,
  // and the left one is only used when sigma >= 0, where it is at most the
  // leading-zero count of Sig. Fitting rather than padding keeps formats
  // whose exponent is wider than 2 * sig_size encodable.
  SMTExprRef rs_sig =
      mkBVLshr(sig_ext, fitBVZeroExt(*this, sigma_neg_capped, 2 * sig_size));
  SMTExprRef ls_sig =
      mkBVShl(sig_ext, fitBVZeroExt(*this, sigma, 2 * sig_size));
  SMTExprRef big_sh_sig = mkIte(sigma_lt_zero, rs_sig, ls_sig);
  assert(big_sh_sig->getWidth() == 2 * sig_size);

  std::size_t sig_extract_low_bit = (2 * sig_size - 1) - (SWidth + 2) + 1;
  Sig = mkBVExtract(2 * sig_size - 1, sig_extract_low_bit, big_sh_sig);
  assert(Sig->getWidth() == SWidth + 2);

  SMTExprRef sticky =
      mkBVRedOr(mkBVExtract(sig_extract_low_bit - 1, 0, big_sh_sig));

  // put the sticky bit into the significand.
  SMTExprRef ext_sticky = mkBVZeroExt(sticky, SWidth + 1);
  Sig = mkBVOr(Sig, ext_sticky);
  assert(Sig->getWidth() == SWidth + 2);

  SMTExprRef ext_emin = mkBVZeroExt(e_min, 2);
  Exp = mkIte(TINY, ext_emin, beta);

  // Significand rounding
  sticky = mkBVExtract(0, 0, Sig); // new sticky bit!
  SMTExprRef round = mkBVExtract(1, 1, Sig);
  SMTExprRef last = mkBVExtract(2, 2, Sig);

  Sig = mkBVExtract(SWidth + 1, 2, Sig);

  SMTExprRef inc = mkRoundingDecision(*this, R, Sgn, last, round, sticky);
  assert(inc->getWidth() == 1);

  Sig = mkBVAdd(mkBVZeroExt(Sig, 1), mkBVZeroExt(inc, SWidth));

  // Post normalization
  assert(Sig->getWidth() == SWidth + 1);
  t_sig = mkBVExtract(SWidth, SWidth, Sig);
  SMTExprRef SIGovf = mkEqual(t_sig, one_1);

  SMTExprRef hallbut1_sig = mkBVExtract(SWidth, 1, Sig);
  SMTExprRef lallbut1_sig = mkBVExtract(SWidth - 1, 0, Sig);
  Sig = mkIte(SIGovf, hallbut1_sig, lallbut1_sig);

  assert(Exp->getWidth() == EWidth + 2);

  SMTExprRef exp_p1 = mkBVAdd(Exp, mkBVFromDec(1, EWidth + 2));
  Exp = mkIte(SIGovf, exp_p1, Exp);

  assert(Sig->getWidth() == SWidth);
  assert(Exp->getWidth() == EWidth + 2);
  assert(e_max->getWidth() == EWidth);

  // Exponent adjustment and rounding
  SMTExprRef biased_exp = mkBias(*this, mkBVExtract(EWidth - 1, 0, Exp));

  // AdjustExp
  assert(OVF1->Sort->isBoolSort());

  SMTExprRef exp_redand = mkBVRedAnd(biased_exp);
  SMTExprRef preOVF2 = mkEqual(exp_redand, one_1);
  SMTExprRef OVF2 = mkAnd(SIGovf, preOVF2);
  SMTExprRef pem2m1 =
      mkBVFromBin(pow2Bits(EWidth - 2, -1, false, EWidth), EWidth);
  biased_exp = mkIte(OVF2, pem2m1, biased_exp);
  SMTExprRef OVF = mkOr(OVF1, OVF2);

  assert(OVF2->Sort->isBoolSort());
  assert(OVF->Sort->isBoolSort());

  // ExpRnd
  SMTExprRef top_exp = mkTopExp(*this, EWidth);
  SMTExprRef bot_exp = mkBotExp(*this, EWidth);

  SMTExprRef nil_1 = mkBVZero1(*this);
  SMTExprRef rm_zero = getRMExpr(RM::ROUND_TO_ZERO);
  SMTExprRef rm_is_to_zero = mkEqual(R, rm_zero);
  SMTExprRef rm_is_to_neg = mkIsRM(*this, R, RM::ROUND_TO_MINUS_INF);
  SMTExprRef rm_is_to_pos = mkIsRM(*this, R, RM::ROUND_TO_PLUS_INF);
  SMTExprRef rm_zero_or_neg = mkOr(rm_is_to_zero, rm_is_to_neg);
  SMTExprRef rm_zero_or_pos = mkOr(rm_is_to_zero, rm_is_to_pos);

  SMTExprRef sgn_is_zero = mkEqual(Sgn, nil_1);

  SMTExprRef max_sig =
      mkBVFromBin(pow2Bits(SWidth - 1, -1, false, SWidth - 1), SWidth - 1);
  SMTExprRef max_exp = mkBVConcat(
      mkBVFromBin(pow2Bits(EWidth - 1, -1, false, EWidth - 1), EWidth - 1),
      mkBVZero1(*this));
  SMTExprRef inf_sig = mkBVFromDec(0, SWidth - 1);
  const SMTExprRef &inf_exp = top_exp;

  SMTExprRef ovfl_to_max = mkIte(sgn_is_zero, rm_zero_or_neg, rm_zero_or_pos);
  SMTExprRef ovfl_exp = mkIte(ovfl_to_max, max_exp, inf_exp);
  t_sig = mkBVExtract(SWidth - 1, SWidth - 1, Sig);
  SMTExprRef n_d_check = mkEqual(t_sig, nil_1);
  SMTExprRef n_d_exp = mkIte(n_d_check, bot_exp /* denormal */, biased_exp);
  Exp = mkIte(OVF, ovfl_exp, n_d_exp);

  SMTExprRef ovfl_sig = mkIte(ovfl_to_max, max_sig, inf_sig);
  SMTExprRef rest_sig = mkBVExtract(SWidth - 2, 0, Sig);
  Sig = mkIte(OVF, ovfl_sig, rest_sig);

  assert(Sgn->getWidth() == 1);
  assert(Sig->getWidth() == SWidth - 1);
  assert(Exp->getWidth() == EWidth);

  return packFP(*this, Sgn, Exp, Sig);
}

SMTResult<int64_t> SMTSolverImpl::getBVImpl(const SMTExprRef &Exp) {
  const unsigned Width = Exp->getWidth();
  if (Width > 64)
    return SMTError{SMTErrorCode::InvalidUsage, Exp->getBackendKind(),
                    "Bit-vector is wider than 64 bits; use getBVInBin"};
  SMTResult<std::string> result = getBVInBin(Exp);
  if (!result)
    return result.error();
  uint64_t res = std::strtoull(result.value().c_str(), nullptr, 2);
  // Sign-extend from the top bit. Both shifts are undefined at width 64
  // (1ULL << 64), which used to collapse every negative 64-bit value to
  // -1, so a full-width value is already in its final form.
  if (Width < 64 && (res & (1ULL << (Width - 1))))
    res |= ~((1ULL << Width) - 1);
  return static_cast<int64_t>(res);
}

SMTResult<RM> SMTSolverImpl::getRMImpl(const SMTExprRef &Exp) {
  // A native rounding mode is an opaque backend term whose printed form
  // differs per solver, so identify it by asking the solver which of the
  // five it equals. mkRM caches the constants, so this is five cached
  // terms and five model evaluations rather than any solving.
  if (!Exp->Sort->isBVRMSort()) {
    for (const RM Mode :
         {RM::ROUND_TO_EVEN, RM::ROUND_TO_AWAY, RM::ROUND_TO_PLUS_INF,
          RM::ROUND_TO_MINUS_INF, RM::ROUND_TO_ZERO}) {
      SMTResult<bool> Same =
          getBool(mkEqual(Exp, mkRM(Mode, FPEncoding::Native)));
      if (!Same)
        return Same.error();
      if (Same.value())
        return Mode;
    }
    return SMTError{SMTErrorCode::InvalidModelValue, Exp->getBackendKind(),
                    "Rounding-mode model value matched none of the five "
                    "IEEE-754 rounding modes"};
  }

  // The BV encoding stores the mode as the RM enum in three bits, so the
  // model value decodes straight back.
  SMTResult<std::string> Bits = getBVInBinImpl(Exp);
  if (!Bits)
    return Bits.error();
  const uint64_t Value = std::strtoull(Bits.value().c_str(), nullptr, 2);
  if (Value > static_cast<uint64_t>(RM::ROUND_TO_ZERO))
    return SMTError{SMTErrorCode::InvalidModelValue, Exp->getBackendKind(),
                    "Rounding-mode model value is not one of the five "
                    "IEEE-754 rounding modes"};
  return static_cast<RM>(Value);
}

SMTResult<uint64_t> SMTSolverImpl::getBVUnsignedImpl(const SMTExprRef &Exp) {
  if (Exp->getWidth() > 64)
    return SMTError{SMTErrorCode::InvalidUsage, Exp->getBackendKind(),
                    "Bit-vector is wider than 64 bits; use getBVInBin"};
  SMTResult<std::string> result = getBVInBin(Exp);
  if (!result)
    return result.error();
  return std::strtoull(result.value().c_str(), nullptr, 2);
}

SMTResult<float> SMTSolverImpl::getFP32Impl(const SMTExprRef &Exp) {
  if (Exp->Sort->getFPExponentWidth() != 8 ||
      Exp->Sort->getFPSignificandWidth() != 23)
    return SMTError{SMTErrorCode::InvalidUsage, Exp->getBackendKind(),
                    "Expected an IEEE-754 binary32 expression; use "
                    "getFPInBin for other formats"};
  SMTResult<std::string> result = getFPInBin(Exp);
  if (!result)
    return result.error();
  return IntAsFP<float, uint32_t>(
      std::strtoul(result.value().c_str(), nullptr, 2));
}

SMTResult<double> SMTSolverImpl::getFP64Impl(const SMTExprRef &Exp) {
  if (Exp->Sort->getFPExponentWidth() != 11 ||
      Exp->Sort->getFPSignificandWidth() != 52)
    return SMTError{SMTErrorCode::InvalidUsage, Exp->getBackendKind(),
                    "Expected an IEEE-754 binary64 expression; use "
                    "getFPInBin for other formats"};
  SMTResult<std::string> result = getFPInBin(Exp);
  if (!result)
    return result.error();
  return IntAsFP<double, uint64_t>(
      std::strtoull(result.value().c_str(), nullptr, 2));
}

SMTExprRef SMTSolverImpl::mkFP32Impl(const float Float, FPEncoding Encoding) {
  uint32_t fp = FPAsInt<float, uint32_t>(Float);
  return mkFPFromBin(std::bitset<32>(fp).to_string(), 8, Encoding);
}

SMTExprRef SMTSolverImpl::mkFP64Impl(const double Double, FPEncoding Encoding) {
  uint64_t fp = FPAsInt<double, uint64_t>(Double);
  return mkFPFromBin(std::bitset<64>(fp).to_string(), 11, Encoding);
}

} // namespace camada
