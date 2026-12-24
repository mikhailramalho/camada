#pragma once

#include "camada.h"

#include <catch2/catch_test_macros.hpp>
#include <cmath>
#include <functional>
#include <limits>
#include <tuple>
#include <utility>

// mkIEEEFPToBV on a backend without a native op mints an uninterpreted
// function and ties it to the operand. That tie names terms the current
// model has no value for, so the model dies -- and the next getter must
// say so rather than reaching a backend that has already discarded it.
// Building the term after a check aborted on Bitwuzla and cvc5.
inline void
ieee_fp_to_bv_after_check_reports(const camada::SMTSolverRef &solver) {
  auto bvsort = solver->mkBVSort(32);
  auto x = solver->mkSymbol("ieeeuf_x", bvsort);
  auto f = solver->mkSymbol("ieeeuf_f",
                            solver->mkFP32Sort(camada::FPEncoding::Native));
  solver->addConstraint(solver->mkEqual(x, solver->mkBVFromDec(5, 32)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  REQUIRE(solver->getBVInBin(x).value() == "00000000000000000000000000000101");

  (void)solver->mkIEEEFPToBV(f);

  // Either the model survived (a backend with a native op never asserts a
  // tie) or it did not -- but it must be reported, never thrown.
  auto After = solver->getBVInBin(x);
  if (!After)
    REQUIRE(After.error().Code == camada::SMTErrorCode::InvalidUsage);
  else
    REQUIRE(After.value() == "00000000000000000000000000000101");
}

inline void fp_native_bv_predicate_parity(const camada::SMTSolverRef &solver) {
  // Parity between the native and BV encodings needs a native one to compare.
  if (!solver->supports(camada::SolverFeature::NativeFloatingPoint))
    return;

  const auto check_predicate = [&](const std::string &name, auto predicate) {
    solver->reset();

    auto bits = solver->mkSymbol(name + "_bits", solver->mkBVSort(32));
    auto native_fp = solver->mkBVToIEEEFP(
        bits, solver->mkFP32Sort(camada::FPEncoding::Native));
    auto bv_fp =
        solver->mkBVToIEEEFP(bits, solver->mkFP32Sort(camada::FPEncoding::BV));

    auto native_pred = predicate(native_fp);
    auto bv_pred = predicate(bv_fp);

    REQUIRE(native_pred->getKind() == bv_pred->getKind());
    solver->addConstraint(solver->mkNot(solver->mkEqual(native_pred, bv_pred)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  };

  check_predicate("is_nan", [&](const camada::SMTExprRef &fp) {
    return solver->mkFPIsNaN(fp);
  });
  check_predicate("is_inf", [&](const camada::SMTExprRef &fp) {
    return solver->mkFPIsInfinite(fp);
  });
  check_predicate("is_zero", [&](const camada::SMTExprRef &fp) {
    return solver->mkFPIsZero(fp);
  });
  check_predicate("is_denormal", [&](const camada::SMTExprRef &fp) {
    return solver->mkFPIsSubnormal(fp);
  });
  check_predicate("is_normal", [&](const camada::SMTExprRef &fp) {
    return solver->mkFPIsNormal(fp);
  });
  check_predicate("is_negative", [&](const camada::SMTExprRef &fp) {
    return solver->mkFPIsNegative(fp);
  });
  check_predicate("is_positive", [&](const camada::SMTExprRef &fp) {
    return solver->mkFPIsPositive(fp);
  });
}

// The FPNegBehavior distinction is observable under the BV encoding and
// not on a native FP sort, where both modes yield the backend's canonical
// NaN. fp_neg_nan_native_bv_parity below compares with FP equality, under
// which every NaN is equal to every other, so it cannot see this; the
// comparison here is on IEEE bits.
inline void fp_neg_nan_payload_bits(const camada::SMTSolverRef &solver) {
  // A qNaN with a payload and the sign bit clear.
  const std::string Nan = "01111111110101010101010101010101";
  const std::string Flipped = "11111111110101010101010101010101";

  const auto bits_of = [&](camada::FPEncoding Enc,
                           camada::FPNegBehavior Behavior) {
    solver->reset();
    auto x = solver->mkFPFromBin(Nan, 8, Enc);
    auto neg = solver->mkFPNeg(x, Behavior);
    auto rb = solver->mkSymbol("neg_bits", solver->mkBVSort(32));
    solver->addConstraint(solver->mkEqual(rb, solver->mkIEEEFPToBV(neg)));
    REQUIRE(solver->check() == camada::CheckResult::SAT);
    auto v = solver->getBVInBin(rb);
    REQUIRE(v);
    return v.value();
  };

  // Under BV the two modes differ, and each does what it says.
  REQUIRE(bits_of(camada::FPEncoding::BV, camada::FPNegBehavior::FlipSignBit) ==
          Flipped);
  REQUIRE(bits_of(camada::FPEncoding::BV,
                  camada::FPNegBehavior::PreserveNaNPayload) == Nan);

  if (!solver->supports(camada::SolverFeature::NativeFloatingPoint))
    return;

  // On a native sort the two agree, which is the documented limitation:
  // the payload is the backend's, not the operand's.
  REQUIRE(
      bits_of(camada::FPEncoding::Native, camada::FPNegBehavior::FlipSignBit) ==
      bits_of(camada::FPEncoding::Native,
              camada::FPNegBehavior::PreserveNaNPayload));
}

inline void fp_sign_predicate_semantics(const camada::SMTSolverRef &solver) {
  // NaN has no sign in SMT-LIB: it is neither negative nor positive, even
  // when its sign bit is set. A plain sign-bit test gets that case wrong.
  const auto holds = [&](camada::FPEncoding Enc, const std::string &Bits,
                         bool Negative) {
    solver->reset();
    auto x = solver->mkFPFromBin(Bits, 8, Enc);
    auto pred =
        Negative ? solver->mkFPIsNegative(x) : solver->mkFPIsPositive(x);
    solver->addConstraint(pred);
    return solver->check() == camada::CheckResult::SAT;
  };

  const std::string NegNan = "11111111110000000000000000000000";
  const std::string PosOne = "00111111100000000000000000000000";
  const std::string NegZero = "10000000000000000000000000000000";
  const std::string NegInf = "11111111100000000000000000000000";
  const std::string PosInf = "01111111100000000000000000000000";

  for (auto Enc : {camada::FPEncoding::Native, camada::FPEncoding::BV}) {
    REQUIRE_FALSE(holds(Enc, NegNan, true));
    REQUIRE_FALSE(holds(Enc, NegNan, false));
    REQUIRE(holds(Enc, PosOne, false));
    REQUIRE_FALSE(holds(Enc, PosOne, true));
    REQUIRE(holds(Enc, NegZero, true));
    REQUIRE_FALSE(holds(Enc, NegZero, false));
    REQUIRE(holds(Enc, NegInf, true));
    REQUIRE_FALSE(holds(Enc, NegInf, false));
    REQUIRE(holds(Enc, PosInf, false));
    REQUIRE_FALSE(holds(Enc, PosInf, true));
  }
}

inline void fp_neg_nan_native_bv_parity(const camada::SMTSolverRef &solver) {
  // Parity between the native and BV encodings needs a native one to compare.
  if (!solver->supports(camada::SolverFeature::NativeFloatingPoint))
    return;

  const auto check_neg = [&](const std::string &name,
                             camada::FPNegBehavior behavior) {
    solver->reset();

    auto bits = solver->mkSymbol(name + "_bits", solver->mkBVSort(32));
    auto native_fp = solver->mkBVToIEEEFP(
        bits, solver->mkFP32Sort(camada::FPEncoding::Native));
    auto bv_fp =
        solver->mkBVToIEEEFP(bits, solver->mkFP32Sort(camada::FPEncoding::BV));

    auto native_neg = solver->mkFPNeg(native_fp, behavior);
    auto bv_neg = solver->mkFPNeg(bv_fp, behavior);
    auto flipped_bits =
        solver->mkBVConcat(solver->mkBVNot(solver->mkBVExtract(31, 31, bits)),
                           solver->mkBVExtract(30, 0, bits));
    auto expected_bits =
        behavior == camada::FPNegBehavior::FlipSignBit
            ? flipped_bits
            : solver->mkIte(solver->mkFPIsNaN(bv_fp), bits, flipped_bits);
    auto expected_native = solver->mkBVToIEEEFP(expected_bits, native_fp->Sort);
    auto expected_bv = solver->mkBVToIEEEFP(expected_bits, bv_fp->Sort);

    INFO(name);
    solver->addConstraint(
        solver->mkNot(solver->mkEqual(native_neg, expected_native)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);

    solver->reset();
    bits = solver->mkSymbol(name + "_bits_bv_expected", solver->mkBVSort(32));
    bv_fp =
        solver->mkBVToIEEEFP(bits, solver->mkFP32Sort(camada::FPEncoding::BV));
    bv_neg = solver->mkFPNeg(bv_fp, behavior);
    flipped_bits =
        solver->mkBVConcat(solver->mkBVNot(solver->mkBVExtract(31, 31, bits)),
                           solver->mkBVExtract(30, 0, bits));
    expected_bits =
        behavior == camada::FPNegBehavior::FlipSignBit
            ? flipped_bits
            : solver->mkIte(solver->mkFPIsNaN(bv_fp), bits, flipped_bits);
    expected_bv = solver->mkBVToIEEEFP(expected_bits, bv_fp->Sort);
    solver->addConstraint(solver->mkNot(solver->mkEqual(bv_neg, expected_bv)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  };

  check_neg("fp_neg_flip_sign", camada::FPNegBehavior::FlipSignBit);
  check_neg("fp_neg_standard", camada::FPNegBehavior::PreserveNaNPayload);
}

// Pin the IEEE-754 binary representation Camada returns for the FP infinity
// constant. Native FP backends emit `(_ +oo eb sb)` model values; BV-encoded
// FP returns the bitstring directly. Either way the result must be the
// canonical sign + all-ones-exponent + zero-significand pattern.
inline void fp_infinity_model_value(const camada::SMTSolverRef &solver,
                                    camada::FPEncoding Encoding) {
  auto fp32 = solver->mkFP32Sort(Encoding);
  auto x = solver->mkSymbol("x", fp32);
  // SigWidth here counts the hidden bit (FP32 = 8 + 24).
  solver->addConstraint(
      solver->mkEqual(x, solver->mkInf(false, 8, 24, Encoding)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  auto bin = solver->getFPInBin(x);
  REQUIRE(bin);
  // +inf in IEEE-754 single precision: 0 11111111 00000000000000000000000.
  REQUIRE(bin.value() == "01111111100000000000000000000000");
}

// Pin model parsing for NaN. Native FP backends emit `(_ NaN eb sb)`; the
// returned bitstring must be a structurally-valid NaN (sign 0, exp all
// ones, significand non-zero).
inline void fp_nan_model_value(const camada::SMTSolverRef &solver,
                               camada::FPEncoding Encoding) {
  auto fp32 = solver->mkFP32Sort(Encoding);
  auto x = solver->mkSymbol("x", fp32);
  solver->addConstraint(solver->mkFPIsNaN(x));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  auto bin = solver->getFPInBin(x);
  REQUIRE(bin);
  // IEEE-754 NaN: exponent all-ones (bits [1..8] for FP32), significand
  // non-zero. The sign bit is unspecified — solvers may return either
  // "quiet NaN" pattern with sign 0 or 1.
  REQUIRE(bin.value().substr(1, 8) == "11111111");
  REQUIRE(bin.value().substr(9).find('1') != std::string::npos);
}

// `mkFPNeg` with `FPNegBehavior::FlipSignBit` must toggle the sign bit
// unconditionally — even on NaN, where SMT-LIB's standard `(fp.neg x)`
// (PreserveNaNPayload) would be allowed to leave NaNs unchanged. The
// implementation must therefore round-trip through `mkIEEEFPToBV` /
// `mkBVToIEEEFP`. This fixture pins that path: take an arbitrary NaN, neg
// it with FlipSignBit, and assert the IEEE bit pattern matches the input
// with bit [N-1] xored.
inline void
fp_neg_flip_nan_via_bv_round_trip(const camada::SMTSolverRef &solver,
                                  camada::FPEncoding Encoding) {
  auto fp32 = solver->mkFP32Sort(Encoding);
  auto x = solver->mkSymbol("x", fp32);
  solver->addConstraint(solver->mkFPIsNaN(x));

  auto negged = solver->mkFPNeg(x, camada::FPNegBehavior::FlipSignBit);
  auto x_bits = solver->mkIEEEFPToBV(x);
  auto negged_bits = solver->mkIEEEFPToBV(negged);

  // bit [31] of negged_bits must be the complement of bit [31] of x_bits.
  auto x_sign = solver->mkBVExtract(31, 31, x_bits);
  auto n_sign = solver->mkBVExtract(31, 31, negged_bits);
  solver->addConstraint(solver->mkEqual(n_sign, solver->mkBVNot(x_sign)));

  // bits [30:0] must match.
  auto x_rest = solver->mkBVExtract(30, 0, x_bits);
  auto n_rest = solver->mkBVExtract(30, 0, negged_bits);
  solver->addConstraint(solver->mkEqual(n_rest, x_rest));

  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

inline void fp_arithmetics(const camada::SMTSolverRef &solver,
                           camada::FPEncoding Encoding) {
  auto x = solver->mkFP32(0.750000059604644775390625f, Encoding);
  auto y = solver->mkFP32(0.750000059604644775390625f, Encoding);
  REQUIRE(x->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(y->getKind() == camada::SMTExprKind::FPConst);

  auto zero = solver->mkFP32(0.f, Encoding);
  auto one = solver->mkFP32(1.f, Encoding);
  auto two = solver->mkFP32(2.f, Encoding);
  REQUIRE(zero->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(one->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(two->getKind() == camada::SMTExprKind::FPConst);

  auto r = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);
  REQUIRE(r->getKind() == camada::SMTExprKind::RMConst);

  // Add
  auto neg = solver->mkFPNeg(y);
  auto add = solver->mkFPAdd(x, neg, r);
  auto add_eq = solver->mkEqual(add, zero);
  REQUIRE(neg->getKind() == camada::SMTExprKind::FPNeg);
  REQUIRE(add->getKind() == camada::SMTExprKind::FPAdd);
  REQUIRE(add_eq->getKind() == camada::SMTExprKind::Equal);
  solver->addConstraint(add_eq);

  // sub
  auto sub = solver->mkFPSub(x, y, r);
  auto sub_eq = solver->mkEqual(sub, zero);
  REQUIRE(sub->getKind() == camada::SMTExprKind::FPSub);
  REQUIRE(sub_eq->getKind() == camada::SMTExprKind::Equal);
  solver->addConstraint(sub_eq);

  // mul
  auto mul = solver->mkFP32(0.562500119209f, Encoding);
  auto mul_expr = solver->mkFPMul(x, y, r);
  auto mul_eq = solver->mkEqual(mul_expr, mul);
  REQUIRE(mul_expr->getKind() == camada::SMTExprKind::FPMul);
  REQUIRE(mul_eq->getKind() == camada::SMTExprKind::Equal);
  solver->addConstraint(mul_eq);

  // div
  auto div = solver->mkFPDiv(x, y, r);
  auto div_eq = solver->mkEqual(div, one);
  REQUIRE(div->getKind() == camada::SMTExprKind::FPDiv);
  REQUIRE(div_eq->getKind() == camada::SMTExprKind::Equal);
  solver->addConstraint(div_eq);

  // sqrt
  auto sqrt = solver->mkFPSqrt(one, r);
  auto sqrt_eq = solver->mkEqual(sqrt, one);
  REQUIRE(sqrt->getKind() == camada::SMTExprKind::FPSqrt);
  REQUIRE(sqrt_eq->getKind() == camada::SMTExprKind::Equal);
  solver->addConstraint(sqrt_eq);

  // rem
  auto rem = solver->mkFPRem(x, y);
  auto rem_eq = solver->mkEqual(rem, zero);
  REQUIRE(rem->getKind() == camada::SMTExprKind::FPRem);
  REQUIRE(rem_eq->getKind() == camada::SMTExprKind::Equal);
  solver->addConstraint(rem_eq);

  // fma
  auto fma = solver->mkFPFMA(one, two, zero, r);
  auto fma_eq = solver->mkEqual(fma, two);
  REQUIRE(fma->getKind() == camada::SMTExprKind::FPFMA);
  REQUIRE(fma_eq->getKind() == camada::SMTExprKind::Equal);
  solver->addConstraint(fma_eq);

  // And check for satisfiability
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

inline void fp_round_to_away(const camada::SMTSolverRef &solver,
                             camada::FPEncoding Encoding) {
  if (Encoding == camada::FPEncoding::Native &&
      !solver->supports(camada::SolverFeature::NativeRoundToAway))
    return;
  auto one = solver->mkFP32(1.0f, Encoding);
  auto half_ulp = solver->mkFP32(std::ldexp(1.0f, -24), Encoding);
  auto rne = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);
  auto rna = solver->mkRM(camada::RM::ROUND_TO_AWAY, Encoding);

  REQUIRE(one->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(half_ulp->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(rne->getKind() == camada::SMTExprKind::RMConst);
  REQUIRE(rna->getKind() == camada::SMTExprKind::RMConst);

  auto even_sum = solver->mkFPAdd(one, half_ulp, rne);
  auto away_sum = solver->mkFPAdd(one, half_ulp, rna);
  REQUIRE(even_sum->getKind() == camada::SMTExprKind::FPAdd);
  REQUIRE(away_sum->getKind() == camada::SMTExprKind::FPAdd);

  auto even_expected = solver->mkFP32(1.0f, Encoding);
  auto away_expected = solver->mkFP32(std::nextafterf(1.0f, 2.0f), Encoding);

  solver->addConstraint(solver->mkEqual(even_sum, even_expected));
  solver->addConstraint(solver->mkEqual(away_sum, away_expected));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

inline void fp_bv_conversions(const camada::SMTSolverRef &solver,
                              camada::FPEncoding Encoding) {
  auto rtz = solver->mkRM(camada::RM::ROUND_TO_ZERO, Encoding);
  auto fp32 = solver->mkFP32Sort(Encoding);
  auto all_ones = solver->mkBVFromBin("11111111", 8);

  REQUIRE(rtz->getKind() == camada::SMTExprKind::RMConst);
  REQUIRE(all_ones->getKind() == camada::SMTExprKind::BVConst);

  auto signed_fp = solver->mkSBVToFP(all_ones, fp32, rtz);
  auto unsigned_fp = solver->mkUBVToFP(all_ones, fp32, rtz);
  REQUIRE(signed_fp->getKind() == camada::SMTExprKind::SBVtoFP);
  REQUIRE(unsigned_fp->getKind() == camada::SMTExprKind::UBVtoFP);

  auto minus_one = solver->mkFP32(-1.0f, Encoding);
  auto two_fifty_five = solver->mkFP32(255.0f, Encoding);
  solver->addConstraint(solver->mkEqual(signed_fp, minus_one));
  solver->addConstraint(solver->mkEqual(unsigned_fp, two_fifty_five));

  auto signed_bv = solver->mkFPToSBV(signed_fp, 8);
  auto unsigned_bv = solver->mkFPToUBV(unsigned_fp, 8);
  REQUIRE(signed_bv->getKind() == camada::SMTExprKind::FPtoSBV);
  REQUIRE(unsigned_bv->getKind() == camada::SMTExprKind::FPtoUBV);

  solver->addConstraint(solver->mkEqual(signed_bv, all_ones));
  solver->addConstraint(solver->mkEqual(unsigned_bv, all_ones));

  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

// The unspecified result of converting NaN is internal: a user symbol with the
// name the BV encoding once used for it stays a separate variable.
inline void fp_to_bv_unspecified_is_internal(const camada::SMTSolverRef &solver,
                                             camada::FPEncoding Encoding) {
  auto nan_bv = solver->mkFPToUBV(solver->mkNaN32(false, Encoding), 8);
  auto user = solver->mkSymbol("UNSPEC_FP8", solver->mkBVSort(8));
  solver->addConstraint(solver->mkEqual(nan_bv, solver->mkBVFromDec(0, 8)));
  solver->addConstraint(solver->mkEqual(user, solver->mkBVFromDec(1, 8)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

// Regression for the ESBMC fp.to_ieee_bv round-trip report: bit-exact
// fp<->bv correspondence wherever camada can prove the bits.
inline void fp_ieee_bv_bitexact_roundtrip(const camada::SMTSolverRef &solver,
                                          camada::FPEncoding Encoding) {
  auto fp32 = [&]() { return solver->mkFP32Sort(Encoding); };
  auto bv32 = [&]() { return solver->mkBVSort(32); };

  // 1. Direct round-trip is exact for EVERY pattern, NaN payloads
  // included: bits(to_fp(b)) == b universally. fp.to_ieee_bv alone cannot
  // provide this (it is underspecified at NaN); the provenance shadow
  // makes it a term-level identity.
  {
    auto b = solver->mkSymbol("rt_b", bv32());
    auto f = solver->mkBVToIEEEFP(b, fp32());
    solver->addConstraint(
        solver->mkNot(solver->mkEqual(solver->mkIEEEFPToBV(f), b)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
  solver->reset();

  // 2. ESBMC's byte-write laundering chain: an uninitialized float
  // written byte-by-byte (0x40490FDB, little-endian), each step
  // round-tripping the partial state through the FP sort via a fresh SSA
  // symbol tied by an asserted equality. Before the shadow, any
  // partial-write state encoding NaN let the solver discard the bytes
  // already written; the final byte read must nevertheless be exact.
  {
    auto byteAt = [&](const camada::SMTExprRef &bits, unsigned lo) {
      return solver->mkBVExtract(lo + 7, lo, bits);
    };
    const uint64_t Bytes[4] = {0xDB, 0x0F, 0x49, 0x40};
    auto f = solver->mkSymbol("lc_f0", fp32());
    for (unsigned i = 0; i < 4; ++i) {
      auto bits = solver->mkIEEEFPToBV(f);
      auto wr = solver->mkBVFromDec(static_cast<int64_t>(Bytes[i]), 8);
      // Rebuild the 32-bit pattern with byte i replaced.
      camada::SMTExprRef nbits;
      if (i == 0)
        nbits = solver->mkBVConcat(solver->mkBVExtract(31, 8, bits), wr);
      else if (i == 3)
        nbits = solver->mkBVConcat(wr, solver->mkBVExtract(23, 0, bits));
      else
        nbits = solver->mkBVConcat(
            solver->mkBVConcat(solver->mkBVExtract(31, 8 * (i + 1), bits), wr),
            solver->mkBVExtract(8 * i - 1, 0, bits));
      auto next = solver->mkSymbol("lc_f" + std::to_string(i + 1), fp32());
      solver->addConstraint(
          solver->mkEqual(solver->mkBVToIEEEFP(nbits, fp32()), next));
      f = next;
    }
    auto finalBits = solver->mkIEEEFPToBV(f);
    solver->addConstraint(solver->mkNot(
        solver->mkEqual(byteAt(finalBits, 0), solver->mkBVFromDec(0xDB, 8))));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
  solver->reset();

  // 3. Assert-derived provenance dies with its push scope: after the
  // tying equality is popped, the bits are unconstrained again, so a
  // divergent pattern must be satisfiable.
  {
    auto g = solver->mkSymbol("sc_g", fp32());
    auto pat = solver->mkBVFromDec(0x40490FDB, 32);
    solver->push();
    solver->addConstraint(
        solver->mkEqual(g, solver->mkBVToIEEEFP(pat, fp32())));
    solver->pop();
    solver->addConstraint(
        solver->mkNot(solver->mkEqual(solver->mkIEEEFPToBV(g), pat)));
    REQUIRE(solver->check() == camada::CheckResult::SAT);
  }
  solver->reset();

  // 4. ... but re-asserting the same equality at the root restores it.
  // The pending link is keyed by the hash-consed equality, so the scoped
  // assert that could not commit must not consume it: consuming it there
  // left this assert unable to establish provenance, silently falling
  // back to the underspecified backend operation.
  //
  // Asserted UNSAT alone would not detect that -- a backend with a native
  // fp.to_ieee_bv forces the bits either way. What only provenance gives
  // is bit-exactness at NaN, where the backend operation is underspecified:
  // assert h is a NaN whose payload the equality pins, then require the
  // reported bits to match it exactly.
  solver->reset();
  {
    auto h = solver->mkSymbol("sc_h", fp32());
    auto nanPat = solver->mkBVFromDec(0x7FC00001, 32);
    auto eq = solver->mkEqual(h, solver->mkBVToIEEEFP(nanPat, fp32()));
    solver->push();
    solver->addConstraint(eq);
    solver->pop();
    solver->addConstraint(eq);
    solver->addConstraint(
        solver->mkNot(solver->mkEqual(solver->mkIEEEFPToBV(h), nanPat)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

// Regression for the second ESBMC fp.to_ieee_bv report
// (github_3719_4-nondet): mkIEEEFPToBV must be functionally consistent —
// value-equal FP terms report equal bits, matching z3's native
// primitive. The fresh-symbol emulation minted unrelated constants per
// call, so an equality asserted BEFORE either side had provenance left
// the two symbols free to diverge at NaN.
inline void fp_ieee_bv_consistency(const camada::SMTSolverRef &solver,
                                   camada::FPEncoding Encoding) {
  auto fp32 = [&]() { return solver->mkFP32Sort(Encoding); };

  // 1. Equality-before-provenance: two plain FP symbols asserted equal
  // before any fp->bv conversion exists must report equal bits, NaN
  // included.
  {
    auto y = solver->mkSymbol("cy", fp32());
    auto z = solver->mkSymbol("cz", fp32());
    solver->addConstraint(solver->mkEqual(y, z));
    auto by = solver->mkIEEEFPToBV(y);
    auto bz = solver->mkIEEEFPToBV(z);
    solver->addConstraint(solver->mkNot(solver->mkEqual(by, bz)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
  solver->reset();

  // 2. Repeated reads of one term cannot diverge.
  {
    auto f = solver->mkSymbol("cf", fp32());
    auto b1 = solver->mkIEEEFPToBV(f);
    auto b2 = solver->mkIEEEFPToBV(f);
    solver->addConstraint(solver->mkNot(solver->mkEqual(b1, b2)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
  solver->reset();

  // 3. Exactness where the encoding is injective: a non-NaN value's bits
  // are fully determined.
  {
    auto f = solver->mkSymbol("cg", fp32());
    solver->addConstraint(solver->mkEqual(f, solver->mkFP32(1.5f, Encoding)));
    auto bits = solver->mkIEEEFPToBV(f);
    solver->addConstraint(solver->mkNot(
        solver->mkEqual(bits, solver->mkBVFromDec(0x3FC00000, 32))));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

// A float with no known bits can be any NaN, as on real hardware. Bitwuzla's
// patched fp.to_ieee_bv packs every NaN as the one quiet NaN, which made
// `memcpy(&u, &f, 4); assert(u != 0x7fc00001)` verify for a nondet f.
inline void fp_ieee_bv_any_nan_pattern(const camada::SMTSolverRef &solver,
                                       camada::FPEncoding Encoding) {
  for (int64_t Pattern : {0x7fc00001LL, 0xff800001LL}) {
    solver->reset();
    INFO("pattern " << Pattern);
    auto f = solver->mkSymbol("anynan_f", solver->mkFP32Sort(Encoding));
    solver->addConstraint(solver->mkEqual(solver->mkIEEEFPToBV(f),
                                          solver->mkBVFromDec(Pattern, 32)));
    REQUIRE(solver->check() == camada::CheckResult::SAT);
  }
}

// Regression: mkIEEEFPToBV must return a PLAIN BV sort, not BVFP. The
// native backends used to tag the bit pattern with the BVFP sort, which
// leaked into caller sort comparisons — ESBMC's float→int bitcast
// produced a term whose sort disagreed with its own BV type, aborting on
// the first mkEqual against an ordinary bit-vector.
inline void fp_ieee_bv_sort_identity(const camada::SMTSolverRef &solver,
                                     camada::FPEncoding Encoding) {
  auto fp = solver->mkSymbol("ibv_f", solver->mkFP32Sort(Encoding));
  auto bits = solver->mkIEEEFPToBV(fp);

  // Exactly the sort mkBVSort(32) hands out — this is what callers compare
  // against, and BVFP would fail requireSameSort below.
  REQUIRE(bits->Sort == solver->mkBVSort(32));

  // ESBMC's bitcast pattern: equate the bit pattern with a plain BV
  // symbol, then pin the round-trip semantics.
  auto ibv = solver->mkSymbol("ibv_i", solver->mkBVSort(32));
  solver->addConstraint(solver->mkEqual(bits, ibv));
  solver->addConstraint(solver->mkEqual(fp, solver->mkFP32(1.5f, Encoding)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  auto v = solver->getBVInBin(ibv);
  REQUIRE(v);
  REQUIRE(v.value() == "00111111110000000000000000000000"); // 1.5f
}

inline void fp_to_signed_bv_multiple_widths(const camada::SMTSolverRef &solver,
                                            camada::FPEncoding Encoding) {
  auto fp = solver->mkFP32(42.0f, Encoding);
  auto sbv32 = solver->mkFPToSBV(fp, 32);

  REQUIRE(fp->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(sbv32->getKind() == camada::SMTExprKind::FPtoSBV);

  solver->addConstraint(solver->mkEqual(sbv32, solver->mkBVFromDec(42, 32)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  solver->reset();
  fp = solver->mkFP32(42.0f, Encoding);
  auto sbv64 = solver->mkFPToSBV(fp, 64);
  REQUIRE(fp->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(sbv64->getKind() == camada::SMTExprKind::FPtoSBV);
  solver->addConstraint(solver->mkEqual(sbv64, solver->mkBVFromDec(42, 64)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  solver->reset();
  fp = solver->mkFP32(42.0f, Encoding);
  sbv32 = solver->mkFPToSBV(fp, 32);
  sbv64 = solver->mkFPToSBV(fp, 64);
  REQUIRE(fp->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(sbv32->getKind() == camada::SMTExprKind::FPtoSBV);
  REQUIRE(sbv64->getKind() == camada::SMTExprKind::FPtoSBV);
  solver->addConstraint(solver->mkEqual(sbv32, solver->mkBVFromDec(42, 32)));
  solver->addConstraint(solver->mkEqual(sbv64, solver->mkBVFromDec(42, 64)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  // Width 1 is the degenerate signed target: its range is [-1, 0], so 0
  // converts and -1 converts, while 42 is out of range. The BV encoding
  // used to build the range bounds by concatenating a (width-1)-wide
  // value, which is a zero-width sort here and aborted.
  solver->reset();
  auto zero = solver->mkFP32(0.0f, Encoding);
  auto neg_one = solver->mkFP32(-1.0f, Encoding);
  solver->addConstraint(
      solver->mkEqual(solver->mkFPToSBV(zero, 1), solver->mkBVFromDec(0, 1)));
  solver->addConstraint(solver->mkEqual(solver->mkFPToSBV(neg_one, 1),
                                        solver->mkBVFromDec(1, 1)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

inline void fp_denormal_round_to_integral(const camada::SMTSolverRef &solver,
                                          camada::FPEncoding Encoding) {
  auto pos_denorm =
      solver->mkFP32(std::numeric_limits<float>::denorm_min(), Encoding);
  auto neg_denorm =
      solver->mkFP32(-std::numeric_limits<float>::denorm_min(), Encoding);
  auto rtp = solver->mkRM(camada::RM::ROUND_TO_PLUS_INF, Encoding);
  auto rtn = solver->mkRM(camada::RM::ROUND_TO_MINUS_INF, Encoding);

  auto pos_rounded = solver->mkFPToIntegral(pos_denorm, rtp);
  auto neg_rounded = solver->mkFPToIntegral(neg_denorm, rtn);

  REQUIRE(pos_denorm->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(neg_denorm->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(rtp->getKind() == camada::SMTExprKind::RMConst);
  REQUIRE(rtn->getKind() == camada::SMTExprKind::RMConst);
  REQUIRE(pos_rounded->getKind() == camada::SMTExprKind::FPtoIntegral);
  REQUIRE(neg_rounded->getKind() == camada::SMTExprKind::FPtoIntegral);

  solver->addConstraint(
      solver->mkEqual(pos_rounded, solver->mkFP32(1.0f, Encoding)));
  solver->addConstraint(
      solver->mkEqual(neg_rounded, solver->mkFP32(-1.0f, Encoding)));

  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

inline void fp_div_overflow_to_inf(const camada::SMTSolverRef &solver,
                                   camada::FPEncoding Encoding) {
  auto max_finite = solver->mkFP32(std::numeric_limits<float>::max(), Encoding);
  auto tiny =
      solver->mkFP32(std::numeric_limits<float>::denorm_min(), Encoding);
  auto rne = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);

  auto div = solver->mkFPDiv(max_finite, tiny, rne);

  REQUIRE(max_finite->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(tiny->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(rne->getKind() == camada::SMTExprKind::RMConst);
  REQUIRE(div->getKind() == camada::SMTExprKind::FPDiv);

  solver->addConstraint(solver->mkEqual(
      div, solver->mkFP32(std::numeric_limits<float>::infinity(), Encoding)));

  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

inline void fp_remainder_semantics(const camada::SMTSolverRef &solver,
                                   camada::FPEncoding Encoding) {
  auto x = solver->mkFP32(7.0f, Encoding);
  auto y = solver->mkFP32(2.0f, Encoding);
  auto expected = solver->mkFP32(-1.0f, Encoding);

  auto rem = solver->mkFPRem(x, y);

  REQUIRE(x->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(y->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(expected->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(rem->getKind() == camada::SMTExprKind::FPRem);

  solver->addConstraint(solver->mkEqual(rem, expected));

  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

// Checks one concrete fp.rem result against the host CPU, which computes
// IEEE-754 remainder exactly (std::remainder is correctly rounded). mkEqual
// is object equality on FP, so signed zeros are distinguished; NaN results
// are checked via fp.isNaN since payloads are unspecified.
inline void check_rem_pair_f32(const camada::SMTSolverRef &solver,
                               camada::FPEncoding Encoding, float X, float Y) {
  const bool IsBVEncoding = Encoding == camada::FPEncoding::BV;
  CAPTURE(X, Y, IsBVEncoding);
  solver->reset();
  auto rem =
      solver->mkFPRem(solver->mkFP32(X, Encoding), solver->mkFP32(Y, Encoding));
  float Expected = std::remainder(X, Y);
  if (std::isnan(Expected))
    solver->addConstraint(solver->mkFPIsNaN(rem));
  else
    solver->addConstraint(
        solver->mkEqual(rem, solver->mkFP32(Expected, Encoding)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

inline void check_rem_pair_f64(const camada::SMTSolverRef &solver,
                               camada::FPEncoding Encoding, double X,
                               double Y) {
  const bool IsBVEncoding = Encoding == camada::FPEncoding::BV;
  CAPTURE(X, Y, IsBVEncoding);
  solver->reset();
  auto rem =
      solver->mkFPRem(solver->mkFP64(X, Encoding), solver->mkFP64(Y, Encoding));
  double Expected = std::remainder(X, Y);
  if (std::isnan(Expected))
    solver->addConstraint(solver->mkFPIsNaN(rem));
  else
    solver->addConstraint(
        solver->mkEqual(rem, solver->mkFP64(Expected, Encoding)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

// Multiply and divide against the host CPU, on subnormal operands.
//
// These are the inputs that caught a regression where multiply and divide
// stopped normalizing their operands. round() renormalizes the
// significand, so the change looked safe, but an unnormalized subnormal
// reports an exponent understated by its leading-zero count and round()
// cannot recover that: multiply returned a wrong subnormal product and
// divide returned an infinity where the result is finite.
inline void fp_muldiv_subnormal_host_oracle(const camada::SMTSolverRef &solver,
                                            camada::FPEncoding Encoding) {
  const float Sub = std::numeric_limits<float>::denorm_min();
  const std::pair<float, float> Pairs[] = {
      // Ordinary values, as a control.
      {3.0f, 2.0f},
      {-7.5f, 0.5f},
      // Subnormal operands. A subnormal times a large value lands back in
      // the normal range; a normal over a subnormal overflows the naive
      // exponent difference.
      {-128.5f, Sub},
      {Sub, 1e38f},
      {Sub * 3.0f, -1.6482427e38f},
      {4.82425e-07f, -2.93883e-39f},
      {1.0f, Sub},
      {Sub, Sub},
  };

  for (auto [X, Y] : Pairs) {
    for (bool IsDiv : {false, true}) {
      solver->reset();
      // Drive the operands through symbols pinned by equality rather than
      // passing constants: a constant multiply is folded by the backend's
      // rewriter and never reaches the bit-blast under test.
      auto s = solver->mkFP32Sort(Encoding);
      auto x = solver->mkSymbol("mdx", s);
      auto y = solver->mkSymbol("mdy", s);
      solver->addConstraint(solver->mkFPEqual(x, solver->mkFP32(X, Encoding)));
      solver->addConstraint(solver->mkFPEqual(y, solver->mkFP32(Y, Encoding)));
      auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);
      auto got = IsDiv ? solver->mkFPDiv(x, y, rm) : solver->mkFPMul(x, y, rm);
      // volatile keeps the reference at float precision.
      volatile float VX = X, VY = Y;
      const float Want = IsDiv ? VX / VY : VX * VY;
      auto want = solver->mkFP32(Want, Encoding);
      // Compare IEEE bits: a wrong subnormal and an infinity where the
      // result is finite both show up, and fp.eq would hide -0 vs +0.
      INFO((IsDiv ? "div(" : "mul(") << X << ", " << Y << ") want " << Want);
      solver->addConstraint(solver->mkNot(solver->mkEqual(
          solver->mkIEEEFPToBV(got), solver->mkIEEEFPToBV(want))));
      REQUIRE(solver->check() == camada::CheckResult::UNSAT);
    }
  }
}

// toIntegral on values that are already integers, across formats.
//
// The "exponent >= sbits-1, so x is already an integer" branch was gated
// by a floating-point log2 test that reads 4.17 > 4 for binary16 and
// disabled the branch outright, so toIntegral(14184.0) returned 0.5.
// binary32 passed the same gate, which is why nothing here caught it —
// hence the explicit narrow-format case.
// The binary16 half runs under the BV encoding only, matching
// fp_non_standard_widths. Native support for formats outside binary32 and
// binary64 is uneven: Z3 and MathSAT take any format, Bitwuzla whitelists
// the four IEEE interchange formats (so binary16 is fine there), and cvc5
// takes only binary32 and binary64 without --fp-exp. The BV encoding is
// the one path that works everywhere; see issue #186.
inline void fp_tointegral_large_values_bv(const camada::SMTSolverRef &solver) {
  const camada::FPEncoding Encoding = camada::FPEncoding::BV;
  // Large binary16 values: every one of these is exactly an integer, so
  // toIntegral must return it unchanged.
  const std::string Halfs[] = {
      "0110100000010000", // 2^11 * 1.0625
      "0110110000010000", "0111000000010000",
      "0111010000010000", "0111100000010000", // 14184-scale magnitudes
  };
  for (const std::string &Bits : Halfs) {
    solver->reset();
    auto x = solver->mkFPFromBin(Bits, 5, Encoding);
    auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);
    INFO("binary16 toIntegral(" << Bits << ")");
    solver->addConstraint(
        solver->mkNot(solver->mkFPEqual(solver->mkFPToIntegral(x, rm), x)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

inline void fp_tointegral_large_values(const camada::SMTSolverRef &solver,
                                       camada::FPEncoding Encoding) {
  // binary32, which took the other side of the gate and stayed correct.
  for (float V : {16777216.0f, 14184.0f, 1e30f, -1e30f, -14184.0f}) {
    solver->reset();
    auto x = solver->mkFP32(V, Encoding);
    auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);
    INFO("binary32 toIntegral(" << V << ")");
    solver->addConstraint(
        solver->mkNot(solver->mkFPEqual(solver->mkFPToIntegral(x, rm), x)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

// FMA against the host CPU's fused multiply-add, which is exact per
// IEEE-754: one rounding of x*y+z, never two. The subnormal cases are the
// point — camada's bit-blast inherited a one-ulp error from Z3's
// fpa2bv_converter that only shows when an operand is subnormal, and the
// symbolic fixtures above do not reach it.
inline void fp_fma_host_oracle(const camada::SMTSolverRef &solver,
                               camada::FPEncoding Encoding) {
  const float Sub = std::numeric_limits<float>::denorm_min();
  const std::tuple<float, float, float> Triples[] = {
      // Ordinary values, as a control.
      {2.0f, 3.0f, 1.0f},
      {0.5f, 0.5f, 0.25f},
      {-2.5f, 4.0f, 0.5f},
      // Subnormal operands: a subnormal times a large value lands back in
      // the normal range, so the product's leading zeros must be accounted
      // for before it is aligned against the addend.
      {Sub, 1e38f, 0.6467139f},
      {Sub * 3.0f, -1.6482427e38f, 0.6467139f},
      {-1.1180757e-38f, -1.6482427e38f, 0.64671391f},
      {Sub, Sub, 1.0f},
      {Sub * 7.0f, 2.0f, -Sub},
  };

  for (auto [X, Y, Z] : Triples) {
    solver->reset();
    auto x = solver->mkFP32(X, Encoding);
    auto y = solver->mkFP32(Y, Encoding);
    auto z = solver->mkFP32(Z, Encoding);
    auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);
    auto got = solver->mkFPFMA(x, y, z, rm);
    auto want = solver->mkFP32(std::fma(X, Y, Z), Encoding);
    INFO("fma(" << X << ", " << Y << ", " << Z << ")");
    solver->addConstraint(solver->mkNot(solver->mkFPEqual(got, want)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

// FMA under each directed rounding mode, with a literal mode and with a
// symbol fixed to it. The exact result sits half way between two floats, so
// every mode picks a side and a backend that ignored the mode (MathSAT's FMA
// once ran its symbolic rounding-mode chain over the literal and rounded
// every case down, and with a symbol it built a broken model) fails at least
// one of them. Round to away is left out: MathSAT has no such mode.
inline void fp_fma_rounding_modes(const camada::SMTSolverRef &solver,
                                  camada::FPEncoding Encoding) {
  const float Tiny = std::ldexp(1.0f, -24);
  const float Up = std::nextafter(1.0f, 2.0f);
  struct Case {
    float X, Y, Z;
    camada::RM Mode;
    float Want;
  };
  const Case Cases[] = {
      {Tiny, 1.0f, 1.0f, camada::RM::ROUND_TO_EVEN, 1.0f},
      {Tiny, 1.0f, 1.0f, camada::RM::ROUND_TO_PLUS_INF, Up},
      {Tiny, 1.0f, 1.0f, camada::RM::ROUND_TO_MINUS_INF, 1.0f},
      {Tiny, 1.0f, 1.0f, camada::RM::ROUND_TO_ZERO, 1.0f},
      {-Tiny, 1.0f, -1.0f, camada::RM::ROUND_TO_EVEN, -1.0f},
      {-Tiny, 1.0f, -1.0f, camada::RM::ROUND_TO_PLUS_INF, -1.0f},
      {-Tiny, 1.0f, -1.0f, camada::RM::ROUND_TO_MINUS_INF, -Up},
      {-Tiny, 1.0f, -1.0f, camada::RM::ROUND_TO_ZERO, -1.0f},
  };

  // Read the result from the model: refuting the negated equality missed it.
  for (const Case &C : Cases)
    for (bool Symbolic : {false, true}) {
      solver->reset();
      auto rm = solver->mkRM(C.Mode, Encoding);
      if (Symbolic) {
        auto sym = solver->mkSymbol("rm", solver->mkRMSort(Encoding));
        solver->addConstraint(solver->mkEqual(sym, rm));
        rm = sym;
      }
      auto res = solver->mkSymbol("res", solver->mkFP32Sort(Encoding));
      solver->addConstraint(solver->mkEqual(
          res, solver->mkFPFMA(solver->mkFP32(C.X, Encoding),
                               solver->mkFP32(C.Y, Encoding),
                               solver->mkFP32(C.Z, Encoding), rm)));
      INFO("fma(" << C.X << ", " << C.Y << ", " << C.Z << ") mode "
                  << static_cast<int>(C.Mode) << (Symbolic ? " symbolic" : ""));
      REQUIRE(solver->check() == camada::CheckResult::SAT);
      auto Got = solver->getFP32(res);
      REQUIRE(Got);
      REQUIRE(Got.value() == C.Want);
    }
}

// FPEncoding::Native on a backend with no native FP is the BV encoding, so the
// two spellings are one sort. They used to be two cached sorts, which split
// every map keyed on a sort pointer: a symbol made with either was a different
// symbol, and an array of one did not accept the other's literals.
inline void native_encoding_sort_identity(const camada::SMTSolverRef &solver) {
  constexpr auto Native = camada::FPEncoding::Native;
  constexpr auto BV = camada::FPEncoding::BV;
  // The sort a literal carries is the sort the factory returns.
  REQUIRE(solver->mkFP32(1.0f, Native)->Sort.get() ==
          solver->mkFP32Sort(Native).get());
  REQUIRE(solver->mkRM(camada::RM::ROUND_TO_EVEN, Native)->Sort.get() ==
          solver->mkRMSort(Native).get());
  if (solver->supports(camada::SolverFeature::NativeFloatingPoint))
    return;

  REQUIRE(solver->mkFP32Sort(Native).get() == solver->mkFP32Sort(BV).get());
  REQUIRE(solver->mkRMSort(Native).get() == solver->mkRMSort(BV).get());
  // One symbol, so two different values for it are a contradiction.
  auto x = solver->mkSymbol("x", solver->mkFP32Sort(Native));
  auto y = solver->mkSymbol("x", solver->mkFP32(1.0f, Native)->Sort);
  solver->addConstraint(solver->mkFPEqual(x, solver->mkFP32(1.0f, Native)));
  solver->addConstraint(solver->mkFPEqual(y, solver->mkFP32(2.0f, Native)));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);
}

inline void fp_addsub_host_oracle(const camada::SMTSolverRef &solver,
                                  camada::FPEncoding Encoding) {
  // Addition and subtraction against the host FPU. The conformance
  // fixtures cover predicates and conversions; without these the suite
  // passed with FMA's operand normalization removed entirely, so the
  // arithmetic paths need their own oracle (see issue #170).
  const float Sub = std::numeric_limits<float>::denorm_min();
  const std::pair<float, float> Pairs[] = {
      // Ordinary values, as a control.
      {2.0f, 3.0f},
      {1.5f, 0.25f},
      {-2.5f, 4.0f},
      // Cancellation: the result needs renormalizing over many bits.
      {1.0f, -0.99999994f},
      {16777216.0f, -16777215.0f},
      // Subnormal operands and results, where the exponent is pinned at
      // the minimum and the significand carries the leading zeros.
      {Sub, Sub},
      {Sub * 3.0f, -Sub},
      {Sub, -Sub},
      {1.1754944e-38f, -Sub},
      // Mixed magnitudes: the smaller operand is shifted out entirely.
      {1e38f, Sub},
      {1.0f, 1e-45f},
      // Rounding at the tie.
      {1.0f, 5.9604645e-08f},
  };

  for (auto [X, Y] : Pairs) {
    for (int IsSub = 0; IsSub < 2; ++IsSub) {
      solver->reset();
      auto x = solver->mkFP32(X, Encoding);
      auto y = solver->mkFP32(Y, Encoding);
      auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);
      auto got = IsSub ? solver->mkFPSub(x, y, rm) : solver->mkFPAdd(x, y, rm);
      auto want = solver->mkFP32(IsSub ? X - Y : X + Y, Encoding);
      INFO((IsSub ? "sub(" : "add(") << X << ", " << Y << ")");
      solver->addConstraint(solver->mkNot(solver->mkFPEqual(got, want)));
      REQUIRE(solver->check() == camada::CheckResult::UNSAT);
    }
  }
}

inline void fp_sqrt_host_oracle(const camada::SMTSolverRef &solver,
                                camada::FPEncoding Encoding) {
  const float Sub = std::numeric_limits<float>::denorm_min();
  const float Values[] = {
      // Exact roots, as a control.
      4.0f,
      0.25f,
      1.0f,
      16777216.0f,
      // Inexact, so the rounding path runs.
      2.0f,
      3.0f,
      0.1f,
      1e38f,
      // Subnormal input: the significand is renormalized before the root,
      // and the halved exponent lands back in the normal range.
      Sub,
      Sub * 3.0f,
      1.1754944e-38f,
      // Zeros keep their sign; sqrt(-0.0) is -0.0.
      0.0f,
      -0.0f,
  };

  for (float V : Values) {
    solver->reset();
    auto x = solver->mkFP32(V, Encoding);
    auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);
    auto got = solver->mkFPSqrt(x, rm);
    auto want = solver->mkFP32(std::sqrt(V), Encoding);
    INFO("sqrt(" << V << ")");
    // Bit comparison, not fp.eq: sqrt(-0.0) must be -0.0, and fp.eq would
    // accept +0.0.
    solver->addConstraint(solver->mkNot(solver->mkEqual(
        solver->mkIEEEFPToBV(got), solver->mkIEEEFPToBV(want))));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

inline void fp_remainder_host_oracle(const camada::SMTSolverRef &solver,
                                     camada::FPEncoding Encoding) {
  const std::pair<float, float> Pairs[] = {
      // Quotient rounding and ties-to-even.
      {5.0f, 2.0f},  // q = 2.5 -> 2 (even), rem = 1
      {7.0f, 2.0f},  // q = 3.5 -> 4 (even), rem = -1
      {6.0f, 4.0f},  // q = 1.5 -> 2 (even), rem = -2
      {10.0f, 4.0f}, // q = 2.5 -> 2 (even), rem = 2
      {7.5f, 2.5f},  // exact q = 3, rem = 0
      // Sign combinations; rem keeps the sign of x.
      {-5.0f, 2.0f},
      {5.0f, -2.0f},
      {-5.0f, -2.0f},
      {-7.0f, 2.0f},
      // Signed zero results.
      {4.0f, 2.0f},  // +0
      {-4.0f, 2.0f}, // -0
      {0.0f, 3.0f},
      {-0.0f, 3.0f},
      // Large exponent difference (the expensive encoding path).
      {1.0e38f, 3.0f},
      {1.0e30f, 1.1754944e-38f}, // y = min normal
      // Exponent difference beyond 2^ebits - 3: y subnormal pushes the
      // normalized difference up to (2^ebits - 3) + (sbits - 1). The
      // classic Z3-style encoding under-allocates shift headroom here and
      // returns wrong values; pins the modular encoding's fix.
      {3.0e38f, 7.0e-39f},
      {3.4028235e38f, 1.4012985e-45f}, // max finite over min subnormal
      // Subnormal operands.
      {1.0e-45f, 1.0e-44f},         // x, y both subnormal
      {1.0e-39f, 1.1754944e-38f},   // x subnormal, y min normal
      {1.0f, 1.4012985e-45f},       // y = min subnormal, huge diff
      {1.9999998f, 1.4012985e-45f}, // full mantissa over min subnormal
      {1.4012985e-45f, 1.0e-38f},   // x min subnormal, y near min normal
      {2.3509886e-38f, 2.3509887e-38f},
      // y subnormal with x slightly above: exercises the negative
      // exponent-difference path while the raw-exponent guard is disabled
      // (raw exp(y) == 0).
      {1.4012985e-45f, 1.1754942e-38f}, // |x| << |y|, y max subnormal
      {5.8774718e-39f, 1.1754942e-38f}, // q = 0.5, tie with q even
      {8.8162076e-39f, 1.1754942e-38f}, // q = 0.75 -> 1
      // x < y/2 just below the raw-exponent guard boundary.
      {0.49999997f, 2.0f},
      {0.5f, 2.0f}, // tie: q = 0.25 -> 0, rem = x
      // Specials.
      {3.0f, std::numeric_limits<float>::infinity()},  // -> x
      {-3.0f, std::numeric_limits<float>::infinity()}, // -> x
      {std::numeric_limits<float>::infinity(), 3.0f},  // -> NaN
      {3.0f, 0.0f},                                    // -> NaN
      {0.0f, 0.0f},                                    // -> NaN
  };
  for (const auto &P : Pairs)
    check_rem_pair_f32(solver, Encoding, P.first, P.second);
}

inline void fp_non_standard_widths(const camada::SMTSolverRef &solver,
                                   camada::FPEncoding Encoding) {
  // 5-bit exponent, 11-bit significand (float16-style format)
  auto one = solver->mkFPFromBin("0011110000000000", 5, Encoding);
  auto two = solver->mkFPFromBin("0100000000000000", 5, Encoding);
  auto rne = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);

  REQUIRE(one->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(two->getKind() == camada::SMTExprKind::FPConst);
  REQUIRE(one->getWidth() == 16);
  REQUIRE(two->getWidth() == 16);

  auto add = solver->mkFPAdd(one, one, rne);
  REQUIRE(add->getKind() == camada::SMTExprKind::FPAdd);

  solver->addConstraint(solver->mkEqual(add, two));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

inline void
fp_cancellation_and_normalization(const camada::SMTSolverRef &solver,
                                  camada::FPEncoding Encoding) {
  // Subtraction causing cancellation
  auto x = solver->mkFP32(1.0000001f, Encoding);
  auto y = solver->mkFP32(1.0f, Encoding);
  auto rne = solver->mkRM(camada::RM::ROUND_TO_EVEN, Encoding);
  auto sub = solver->mkFPSub(x, y, rne);

  auto eq = solver->mkEqual(sub, solver->mkFP32(1.0000001f - 1.0f, Encoding));
  solver->addConstraint(eq);
  solver->addConstraint(solver->mkFPIsNormal(sub));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

// Wide formats previously hit undefined behavior in the BV encoding's
// host-side constant construction (1ULL << N at N >= 64): binary128
// constants (2^112-1 significand masks) and x87-extended sqrt
// (2^(sbits+3) with sbits = 64). The constants are now built as bit
// strings at any width; these pin the previously-broken formats
// end-to-end. Constant operands let the backend fold the circuits, so
// the checks stay fast despite the widths.
inline void fp_wide_format_semantics(const camada::SMTSolverRef &solver) {
  // Bit pattern of the power-of-two value 2^K at a given format:
  // sign 0, exponent bias + K, significand zero.
  auto pow2At = [&](unsigned EW, unsigned SW, uint64_t K) {
    uint64_t exp = ((uint64_t(1) << (EW - 1)) - 1) + K;
    std::string bits = "0";
    for (unsigned i = 0; i < EW; ++i)
      bits += (exp >> (EW - 1 - i)) & 1 ? '1' : '0';
    bits += std::string(SW, '0');
    return solver->mkFPFromBin(bits, EW, camada::FPEncoding::BV);
  };

  // binary128: 1.0 + 1.0 == 2.0.
  {
    auto one = pow2At(15, 112, 0);
    auto two = pow2At(15, 112, 1);
    auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, camada::FPEncoding::BV);
    solver->addConstraint(
        solver->mkNot(solver->mkEqual(solver->mkFPAdd(one, one, rm), two)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
    solver->reset();
  }

  // x87-extended-like (15, 63): sqrt(4.0) == 2.0.
  {
    auto four = pow2At(15, 63, 2);
    auto two = pow2At(15, 63, 1);
    auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, camada::FPEncoding::BV);
    solver->addConstraint(
        solver->mkNot(solver->mkEqual(solver->mkFPSqrt(four, rm), two)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

inline void fp_typed_getter_format(const camada::SMTSolverRef &solver,
                                   camada::FPEncoding Encoding) {
  // getFP32 and getFP64 name a specific IEEE format. Handed a term of a
  // different one they used to parse whatever bitstring came back, so a
  // binary64 1.5 read through getFP32 answered 0 instead of reporting.
  auto f32 = solver->mkFPSort(8, 23, Encoding);
  auto f64 = solver->mkFPSort(11, 52, Encoding);

  auto d = solver->mkSymbol("tg_d", f64);
  solver->addConstraint(solver->mkEqual(d, solver->mkFP64(1.5, Encoding)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  auto asDouble = solver->getFP64(d);
  REQUIRE(asDouble);
  REQUIRE(asDouble.value() == 1.5);
  auto asFloat = solver->getFP32(d);
  REQUIRE_FALSE(asFloat);
  REQUIRE(asFloat.error().Code == camada::SMTErrorCode::InvalidUsage);

  solver->reset();
  f32 = solver->mkFPSort(8, 23, Encoding);
  auto f = solver->mkSymbol("tg_f", f32);
  solver->addConstraint(solver->mkEqual(f, solver->mkFP32(1.5f, Encoding)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  auto backAsFloat = solver->getFP32(f);
  REQUIRE(backAsFloat);
  REQUIRE(backAsFloat.value() == 1.5f);
  REQUIRE_FALSE(solver->getFP64(f));

  // A format that is neither binary32 nor binary64 matches neither
  // getter. Uses the BV encoding explicitly: cvc5 rejects non-standard
  // native FP formats without --fp-exp, and the getters' format check is
  // encoding-independent anyway.
  solver->reset();
  auto f16 = solver->mkFPSort(5, 10, camada::FPEncoding::BV);
  auto h = solver->mkSymbol("tg_h", f16);
  solver->addConstraint(solver->mkEqual(
      h, solver->mkFPFromBin("0011110000000000", 5, camada::FPEncoding::BV)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  REQUIRE_FALSE(solver->getFP32(h));
  REQUIRE_FALSE(solver->getFP64(h));
  auto bits = solver->getFPInBin(h);
  REQUIRE(bits);
  REQUIRE(bits.value() == "0011110000000000");
}

inline void fp_sort_width_accessors(const camada::SMTSolverRef &solver) {
  // getFPSignificandWidth() is the inverse of what mkFPSort was given, so
  // both encodings must answer the same for the same arguments. The BV
  // encoding used to report one more (the hidden bit), which made the
  // accessor's meaning depend on the encoding.
  // The BV encoding takes any format, so check the accessors there for a
  // spread including binary16 and bfloat16.
  const unsigned Formats[][2] = {{8, 23}, {11, 52}, {5, 10}, {8, 7}};
  for (const auto &F : Formats) {
    auto BV = solver->mkFPSort(F[0], F[1], camada::FPEncoding::BV);
    REQUIRE(BV->getFPExponentWidth() == F[0]);
    REQUIRE(BV->getFPSignificandWidth() == F[1]);
    REQUIRE(BV->getFPSignificandBits() == F[1] + 1);
    REQUIRE(BV->getWidth() == 1 + F[0] + F[1]);
  }

  // Native parity only for binary32 and binary64: every backend with
  // native FP takes those, while the wider formats are gated per backend
  // (see the format table in the README and issue #186).
  if (!solver->supports(camada::SolverFeature::NativeFloatingPoint))
    return;
  const unsigned Standard[][2] = {{8, 23}, {11, 52}};
  for (const auto &F : Standard) {
    auto Native = solver->mkFPSort(F[0], F[1], camada::FPEncoding::Native);
    auto BV = solver->mkFPSort(F[0], F[1], camada::FPEncoding::BV);
    REQUIRE(Native->getFPExponentWidth() == BV->getFPExponentWidth());
    REQUIRE(Native->getFPSignificandWidth() == BV->getFPSignificandWidth());
    REQUIRE(Native->getFPSignificandBits() == BV->getFPSignificandBits());
    REQUIRE(Native->getWidth() == BV->getWidth());
    REQUIRE(Native->getFPSignificandWidth() == F[1]);
  }
}

inline void rm_model_value(const camada::SMTSolverRef &solver,
                           camada::FPEncoding Encoding) {
  // A rounding mode can be a symbol, so its model value has to be
  // readable: mkRMSort is public, and without getRM there was no way to
  // learn which mode the solver picked.
  const camada::RM Modes[] = {
      camada::RM::ROUND_TO_EVEN, camada::RM::ROUND_TO_AWAY,
      camada::RM::ROUND_TO_PLUS_INF, camada::RM::ROUND_TO_MINUS_INF,
      camada::RM::ROUND_TO_ZERO};

  for (camada::RM Mode : Modes) {
    // MathSAT has no native round-to-away term; the BV encoding has all
    // five on every backend.
    if (Encoding == camada::FPEncoding::Native &&
        Mode == camada::RM::ROUND_TO_AWAY &&
        !solver->supports(camada::SolverFeature::NativeRoundToAway))
      continue;

    solver->reset();
    auto r = solver->mkSymbol("rm", solver->mkRMSort(Encoding));
    solver->addConstraint(solver->mkEqual(r, solver->mkRM(Mode, Encoding)));
    REQUIRE(solver->check() == camada::CheckResult::SAT);
    auto Got = solver->getRM(r);
    REQUIRE(Got);
    REQUIRE(Got.value() == Mode);
  }

  // The mode the solver chose for an unconstrained rounding mode is
  // whatever it likes, but it must be one of the five and must be
  // reported consistently with what the addition rounded to.
  solver->reset();
  auto free_rm = solver->mkSymbol("free_rm", solver->mkRMSort(Encoding));
  auto sum = solver->mkFPAdd(solver->mkFP32(1.0f, Encoding),
                             solver->mkFP32(0.5f, Encoding), free_rm);
  auto out = solver->mkSymbol("free_sum", solver->mkFPSort(8, 23, Encoding));
  solver->addConstraint(solver->mkEqual(out, sum));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  auto Any = solver->getRM(free_rm);
  REQUIRE(Any);
  REQUIRE((Any.value() == camada::RM::ROUND_TO_EVEN ||
           Any.value() == camada::RM::ROUND_TO_AWAY ||
           Any.value() == camada::RM::ROUND_TO_PLUS_INF ||
           Any.value() == camada::RM::ROUND_TO_MINUS_INF ||
           Any.value() == camada::RM::ROUND_TO_ZERO));
}

// fp.to_fp on a NaN moves the payload the way hardware does: the
// significand field is left-aligned, so widening pads it on the right and
// narrowing drops its low bits, and the result is quiet. Values taken from
// an x86-64 host.
inline void fp_to_fp_nan_payload(const camada::SMTSolverRef &solver) {
  const camada::FPEncoding Enc = camada::FPEncoding::BV;
  const auto bin = [](const std::string &Hex) {
    std::string Bits;
    for (char C : Hex) {
      const unsigned V = std::stoul(std::string(1, C), nullptr, 16);
      for (int I = 3; I >= 0; --I)
        Bits += (V >> I) & 1 ? '1' : '0';
    }
    return Bits;
  };
  struct Case {
    const char *From;
    unsigned FromE, ToE, ToS;
    const char *Want;
  };
  const Case Cases[] = {
      {"7fd55555", 8, 11, 52, "7ffaaaaaa0000000"},
      {"7ffaaaaaaaaaaaaa", 11, 8, 23, "7fd55555"},
      // Signalling: quieted after the move.
      {"7ff5555555555555", 11, 8, 23, "7feaaaaa"},
      // The payload narrows to zero, and the quiet bit keeps it a NaN.
      {"7ff0000000000001", 11, 8, 23, "7fc00000"},
      {"fff8000000000001", 11, 8, 23, "ffc00000"},
  };
  for (const Case &C : Cases) {
    solver->reset();
    auto got = solver->mkFPToFP(solver->mkFPFromBin(bin(C.From), C.FromE, Enc),
                                solver->mkFPSort(C.ToE, C.ToS, Enc),
                                solver->mkRM(camada::RM::ROUND_TO_EVEN, Enc));
    const std::string Want = bin(C.Want);
    auto rb = solver->mkSymbol("nan_bits", solver->mkBVSort(Want.size()));
    solver->addConstraint(solver->mkEqual(rb, solver->mkIEEEFPToBV(got)));
    INFO(C.From << " -> " << C.Want);
    REQUIRE(solver->check() == camada::CheckResult::SAT);
    auto v = solver->getBVInBin(rb);
    REQUIRE(v);
    REQUIRE(v.value() == Want);
  }
}

// Subnormal sources under the BV encoding: the conversion collapsed the low
// significand bits into a sticky before normalizing, folding away the bits
// that mattered, and its exponent wrapped when the target's was narrower.
// Expected bits are native Z3's.
inline void fp_to_fp_subnormal_source(const camada::SMTSolverRef &solver) {
  const camada::FPEncoding Enc = camada::FPEncoding::BV;
  struct Case {
    const char *From;
    unsigned FromE, ToE, ToS;
    camada::RM Mode;
    const char *Want;
  };
  const Case Cases[] = {
      // binary16 65 * 2^-24 is exact in (8,6).
      {"0000000001000001", 5, 8, 6, camada::RM::ROUND_TO_EVEN,
       "001101101000001"},
      // binary16 2^-24 is far below (3,4)'s smallest subnormal.
      {"0000000000000001", 5, 3, 4, camada::RM::ROUND_TO_EVEN, "00000000"},
      {"0000000000000001", 5, 3, 4, camada::RM::ROUND_TO_PLUS_INF, "00000001"},
      // (5,16)'s smallest subnormal has 16 leading zeros, which set the top
      // bit of the 5-bit count; sign-extending it gave 4.0.
      {"0000000000000000000001", 5, 3, 4, camada::RM::ROUND_TO_EVEN,
       "00000000"},
      {"0000000000000000000001", 5, 3, 4, camada::RM::ROUND_TO_PLUS_INF,
       "00000001"},
      // binary32's smallest subnormal is far below (5,15)'s.
      {"00000000000000000000000000000001", 8, 5, 15, camada::RM::ROUND_TO_EVEN,
       "000000000000000000000"},
  };
  for (const Case &C : Cases) {
    solver->reset();
    auto got = solver->mkFPToFP(solver->mkFPFromBin(C.From, C.FromE, Enc),
                                solver->mkFPSort(C.ToE, C.ToS, Enc),
                                solver->mkRM(C.Mode, Enc));
    INFO(C.From << " to (" << C.ToE << "," << C.ToS << ") mode "
                << static_cast<int>(C.Mode));
    solver->addConstraint(solver->mkNot(solver->mkEqual(
        solver->mkIEEEFPToBV(got), solver->mkBVFromBin(C.Want))));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

// An undefined fp.to_sbv / fp.to_ubv result is unspecified but a function of
// the operand. The BV encoding used one fresh symbol per target width, which
// forced every undefined conversion in a formula to agree.
inline void
fp_to_bv_unspecified_is_per_operand(const camada::SMTSolverRef &solver) {
  const camada::FPEncoding Enc = camada::FPEncoding::BV;
  const auto fp = [&](const char *Bits) {
    return solver->mkFPFromBin(Bits, 5, Enc);
  };
  const char *QNaN = "0111111000000000", *PNaN = "0111111000000001",
             *PInf = "0111110000000000", *Big1 = "0110001111010000",     // 1000
                                             *Big2 = "0110011111010000"; // 2000
  for (bool Signed : {true, false}) {
    const auto cvt = [&](const char *Bits) {
      return Signed ? solver->mkFPToSBV(fp(Bits), 8)
                    : solver->mkFPToUBV(fp(Bits), 8);
    };
    INFO((Signed ? "fp.to_sbv" : "fp.to_ubv"));
    // Different undefined operands may give different results.
    solver->reset();
    solver->addConstraint(solver->mkNot(solver->mkEqual(cvt(QNaN), cvt(PInf))));
    REQUIRE(solver->check() == camada::CheckResult::SAT);
    solver->reset();
    solver->addConstraint(solver->mkNot(solver->mkEqual(cvt(Big1), cvt(Big2))));
    REQUIRE(solver->check() == camada::CheckResult::SAT);
    // SMT-LIB has one NaN, so NaN payloads do not split the result.
    solver->reset();
    solver->addConstraint(solver->mkNot(solver->mkEqual(cvt(QNaN), cvt(PNaN))));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

// Formats whose exponent is wider than the significand. addCore padded its
// shift amount with 2*(sbits+3) - ebits zero bits and the rounder with
// 2*(sbits+4) - (ebits+2), so (12,2) built a zero-width sort and 16-bit
// exponents wrapped to a huge width; every rounded operation aborted.
inline void fp_wide_exponent_formats(const camada::SMTSolverRef &solver) {
  const camada::FPEncoding Enc = camada::FPEncoding::BV;
  using camada::SMTExprRef;
  for (unsigned E : {12u, 16u, 32u}) {
    // +-1.f * 2^k with a 2-bit fraction: biased exponent is bias + k.
    const auto val = [&](unsigned K, const char *Frac) {
      std::string Exp;
      const unsigned long long Biased = (1ULL << (E - 1)) - 1 + K;
      for (int I = E - 1; I >= 0; --I)
        Exp += (Biased >> I) & 1 ? '1' : '0';
      return std::string("0") + Exp + Frac;
    };
    const auto fp = [&](const std::string &B) {
      return solver->mkFPFromBin(B, E, Enc);
    };
    const std::string One = val(0, "00"), Two = val(1, "00"),
                      Three = val(1, "10"), Four = val(2, "00");
    auto rm = [&] { return solver->mkRM(camada::RM::ROUND_TO_EVEN, Enc); };
    const std::vector<std::pair<std::function<SMTExprRef()>, std::string>>
        Cases = {
            {[&] { return solver->mkFPAdd(fp(One), fp(Two), rm()); }, Three},
            {[&] { return solver->mkFPSub(fp(Three), fp(One), rm()); }, Two},
            {[&] { return solver->mkFPMul(fp(Two), fp(Two), rm()); }, Four},
            {[&] { return solver->mkFPDiv(fp(Four), fp(Two), rm()); }, Two},
            {[&] { return solver->mkFPSqrt(fp(Four), rm()); }, Two},
            {[&] { return solver->mkFPFMA(fp(One), fp(Two), fp(One), rm()); },
             Three},
            {[&] { return solver->mkFPRem(fp(Three), fp(Two)); },
             "1" + val(0, "00").substr(1)}, // 3 rem 2 = -1 (ties to even q=2)
            {[&] {
               return solver->mkUBVToFP(solver->mkBVFromDec(3, 8),
                                        solver->mkFPSort(E, 2, Enc), rm());
             },
             Three},
        };
    for (std::size_t I = 0; I < Cases.size(); ++I) {
      solver->reset();
      INFO("ebits " << E << " case " << I);
      solver->addConstraint(
          solver->mkNot(solver->mkEqual(solver->mkIEEEFPToBV(Cases[I].first()),
                                        solver->mkBVFromBin(Cases[I].second))));
      REQUIRE(solver->check() == camada::CheckResult::UNSAT);
    }
  }
}

// Edge cases that SymFPU fixed in 2026: 1-bit bit-vector conversions,
// fp.to_fp that drops exactly one significand bit or grows the significand
// while shrinking the exponent, and a subnormal square root in a format whose
// significand is wide for its exponent. Native Z3 gets the last two cases
// wrong (Z3Prover/z3#11379, closed as not planned), so the expected bits are
// worked out by hand.
inline void fp_conversion_edge_cases(const camada::SMTSolverRef &solver) {
  const camada::FPEncoding Enc = camada::FPEncoding::BV;
  using camada::RM;
  using camada::SMTExprRef;
  const auto fp = [&](const char *Bits, unsigned E) {
    return solver->mkFPFromBin(Bits, E, Enc);
  };
  const auto rm = [&](RM M) { return solver->mkRM(M, Enc); };
  const auto sort = [&](unsigned E, unsigned S) {
    return solver->mkFPSort(E, S, Enc);
  };
  const auto bits = [&](const SMTExprRef &X) {
    return solver->mkIEEEFPToBV(X);
  };
  const char *One16 = "0011110000000001";    // binary16 1 + 2^-10
  const char *Max16 = "0111101111111111";    // binary16 65504
  const char *Tiny16 = "0000000000000001";   // binary16 2^-24
  const char *Tiny412 = "00000000000000001"; // (4,12) 2^-18
  struct Case {
    const char *What;
    std::function<SMTExprRef()> Make;
    const char *Want;
  };
  const Case Cases[] = {
      {"sbv #b1 -> binary16",
       [&] {
         return bits(solver->mkSBVToFP(solver->mkBVFromBin("1"), sort(5, 10),
                                       rm(RM::ROUND_TO_EVEN)));
       },
       "1011110000000000"},
      {"sbv #b0 -> binary16",
       [&] {
         return bits(solver->mkSBVToFP(solver->mkBVFromBin("0"), sort(5, 10),
                                       rm(RM::ROUND_TO_EVEN)));
       },
       "0000000000000000"},
      {"ubv #b1 -> binary16",
       [&] {
         return bits(solver->mkUBVToFP(solver->mkBVFromBin("1"), sort(5, 10),
                                       rm(RM::ROUND_TO_EVEN)));
       },
       "0011110000000000"},
      {"to_ubv 1.0, width 1",
       [&] { return solver->mkFPToUBV(fp("0011110000000000", 5), 1); }, "1"},
      {"to_ubv 0.0, width 1",
       [&] { return solver->mkFPToUBV(fp("0000000000000000", 5), 1); }, "0"},
      // Dropping one bit leaves 1 + 2^-10 halfway between neighbours.
      {"(5,10) -> (5,9) RNE",
       [&] {
         return bits(
             solver->mkFPToFP(fp(One16, 5), sort(5, 9), rm(RM::ROUND_TO_EVEN)));
       },
       "001111000000000"},
      {"(5,10) -> (5,9) RTP",
       [&] {
         return bits(solver->mkFPToFP(fp(One16, 5), sort(5, 9),
                                      rm(RM::ROUND_TO_PLUS_INF)));
       },
       "001111000000001"},
      // (4,12) tops out below 256 and bottoms out at 2^-18.
      {"(5,10) -> (4,12) 65504 RNE",
       [&] {
         return bits(solver->mkFPToFP(fp(Max16, 5), sort(4, 12),
                                      rm(RM::ROUND_TO_EVEN)));
       },
       "01111000000000000"},
      {"(5,10) -> (4,12) 65504 RTZ",
       [&] {
         return bits(solver->mkFPToFP(fp(Max16, 5), sort(4, 12),
                                      rm(RM::ROUND_TO_ZERO)));
       },
       "01110111111111111"},
      {"(5,10) -> (4,12) 2^-24 RNE",
       [&] {
         return bits(solver->mkFPToFP(fp(Tiny16, 5), sort(4, 12),
                                      rm(RM::ROUND_TO_EVEN)));
       },
       "00000000000000000"},
      {"(5,10) -> (4,12) 2^-24 RTP",
       [&] {
         return bits(solver->mkFPToFP(fp(Tiny16, 5), sort(4, 12),
                                      rm(RM::ROUND_TO_PLUS_INF)));
       },
       "00000000000000001"},
      // sqrt(2^-18) = 2^-9, a subnormal of (4,12).
      {"sqrt (4,12) 2^-18",
       [&] {
         return bits(solver->mkFPSqrt(fp(Tiny412, 4), rm(RM::ROUND_TO_EVEN)));
       },
       "00000001000000000"},
      {"(4,12) 2^-18 -> (3,2) RNE",
       [&] {
         return bits(solver->mkFPToFP(fp(Tiny412, 4), sort(3, 2),
                                      rm(RM::ROUND_TO_EVEN)));
       },
       "000000"},
      {"(4,12) 2^-18 -> (3,2) RTP",
       [&] {
         return bits(solver->mkFPToFP(fp(Tiny412, 4), sort(3, 2),
                                      rm(RM::ROUND_TO_PLUS_INF)));
       },
       "000001"},
  };
  for (const Case &C : Cases) {
    solver->reset();
    INFO(C.What);
    solver->addConstraint(
        solver->mkNot(solver->mkEqual(C.Make(), solver->mkBVFromBin(C.Want))));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

// A BV-encoded rounding mode is three bits wide, so without an axiom codes
// 5 to 7 acted as a sixth mode: a symbol could differ from all five.
inline void bv_rm_symbol_domain(const camada::SMTSolverRef &solver) {
  const camada::FPEncoding Enc = camada::FPEncoding::BV;
  auto notAnyMode = [&](const camada::SMTExprRef &R) {
    camada::SMTExprRef None = solver->mkBool(true);
    for (camada::RM Mode :
         {camada::RM::ROUND_TO_EVEN, camada::RM::ROUND_TO_AWAY,
          camada::RM::ROUND_TO_PLUS_INF, camada::RM::ROUND_TO_MINUS_INF,
          camada::RM::ROUND_TO_ZERO})
      None = solver->mkAnd(
          None, solver->mkNot(solver->mkEqual(R, solver->mkRM(Mode, Enc))));
    return None;
  };

  auto rm = solver->mkSymbol("rm", solver->mkRMSort(Enc));
  solver->addConstraint(notAnyMode(rm));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);

  // The axiom outlives the scope the symbol was made in.
  solver->reset();
  solver->push();
  auto scoped = solver->mkSymbol("scoped", solver->mkRMSort(Enc));
  solver->pop();
  solver->addConstraint(notAnyMode(scoped));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);
}

inline void fp_nan_payload_propagation(const camada::SMTSolverRef &solver) {
  // IEEE-754 recommends returning one of the input NaNs rather than a
  // fresh one (6.2), and requires the result be quiet (6.2.3). Every
  // hardware FPU does this, and the values below were taken from one.
  // Only observable through raw bits, so the BV encoding is the subject:
  // a native FP sort has a single abstract NaN.
  const camada::FPEncoding Enc = camada::FPEncoding::BV;
  const std::string QA = "01111111110101010101010101010101"; // qNaN, payload
  const std::string QB = "11111111111010101010101010101010"; // qNaN, sign set
  const std::string SN =
      "11111111101010101010101010101010"; // sNaN (quiet bit clear)
  const std::string SNq = "11111111111010101010101010101010"; // SN, quieted
  const std::string One = "00111111100000000000000000000000";
  const std::string Zero = "00000000000000000000000000000000";

  const auto bits =
      [&](const std::string &Expected,
          const std::function<camada::SMTExprRef(
              const camada::SMTExprRef &, const camada::SMTExprRef &,
              const camada::SMTExprRef &)> &Build,
          const std::string &A, const std::string &B) {
        solver->reset();
        auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, Enc);
        auto x = solver->mkFPFromBin(A, 8, Enc);
        auto y = solver->mkFPFromBin(B, 8, Enc);
        auto rb = solver->mkSymbol("nan_bits", solver->mkBVSort(32));
        solver->addConstraint(
            solver->mkEqual(rb, solver->mkIEEEFPToBV(Build(x, y, rm))));
        REQUIRE(solver->check() == camada::CheckResult::SAT);
        auto v = solver->getBVInBin(rb);
        REQUIRE(v);
        REQUIRE(v.value() == Expected);
      };

  const auto add = [&](const camada::SMTExprRef &a, const camada::SMTExprRef &b,
                       const camada::SMTExprRef &r) {
    return solver->mkFPAdd(a, b, r);
  };
  const auto mul = [&](const camada::SMTExprRef &a, const camada::SMTExprRef &b,
                       const camada::SMTExprRef &r) {
    return solver->mkFPMul(a, b, r);
  };
  const auto div = [&](const camada::SMTExprRef &a, const camada::SMTExprRef &b,
                       const camada::SMTExprRef &r) {
    return solver->mkFPDiv(a, b, r);
  };
  const auto sub = [&](const camada::SMTExprRef &a, const camada::SMTExprRef &b,
                       const camada::SMTExprRef &r) {
    return solver->mkFPSub(a, b, r);
  };
  const auto rem = [&](const camada::SMTExprRef &a, const camada::SMTExprRef &b,
                       const camada::SMTExprRef &) {
    return solver->mkFPRem(a, b);
  };

  // The operand's payload survives, on either side.
  bits(QA, add, QA, One);
  bits(QA, add, One, QA);
  bits(QA, mul, QA, One);
  bits(QA, div, QA, One);
  bits(QA, sub, QA, One);
  bits(QA, rem, QA, One);

  // Two NaN operands: the first one wins.
  bits(QA, add, QA, QB);
  bits(QB, add, QB, QA);

  // A signalling operand comes back quieted.
  bits(SNq, mul, SN, One);
  bits(SNq, add, SN, Zero);

  // sqrt propagates too, and quiets.
  solver->reset();
  {
    auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, Enc);
    auto rb = solver->mkSymbol("sqrt_bits", solver->mkBVSort(32));
    solver->addConstraint(
        solver->mkEqual(rb, solver->mkIEEEFPToBV(solver->mkFPSqrt(
                                solver->mkFPFromBin(SN, 8, Enc), rm))));
    REQUIRE(solver->check() == camada::CheckResult::SAT);
    REQUIRE(solver->getBVInBin(rb).value() == SNq);
  }

  // toIntegral propagates and quiets, like the arithmetic operations.
  solver->reset();
  {
    auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, Enc);
    auto rb = solver->mkSymbol("ti_bits", solver->mkBVSort(32));
    solver->addConstraint(
        solver->mkEqual(rb, solver->mkIEEEFPToBV(solver->mkFPToIntegral(
                                solver->mkFPFromBin(SN, 8, Enc), rm))));
    REQUIRE(solver->check() == camada::CheckResult::SAT);
    REQUIRE(solver->getBVInBin(rb).value() == SNq);
  }

  // fp.abs keeps the payload and clears the sign, and does NOT quiet: it
  // is a bit-manipulation operation, not an arithmetic one, so IEEE-754
  // treats it as non-computational. Matches fabs() on the host.
  solver->reset();
  {
    auto rb = solver->mkSymbol("abs_bits", solver->mkBVSort(32));
    solver->addConstraint(
        solver->mkEqual(rb, solver->mkIEEEFPToBV(solver->mkFPAbs(
                                solver->mkFPFromBin(SN, 8, Enc)))));
    REQUIRE(solver->check() == camada::CheckResult::SAT);
    // SN with the sign bit cleared, quiet bit still clear.
    REQUIRE(solver->getBVInBin(rb).value() ==
            "01111111101010101010101010101010");
  }

  // An invalid operation on non-NaN operands still builds a fresh NaN:
  // there is no input payload to carry. IEEE-754 7.2 makes it quiet.
  solver->reset();
  {
    auto rm = solver->mkRM(camada::RM::ROUND_TO_EVEN, Enc);
    auto z = solver->mkFPFromBin(Zero, 8, Enc);
    auto rb = solver->mkSymbol("zdz_bits", solver->mkBVSort(32));
    solver->addConstraint(
        solver->mkEqual(rb, solver->mkIEEEFPToBV(solver->mkFPDiv(z, z, rm))));
    REQUIRE(solver->check() == camada::CheckResult::SAT);
    auto v = solver->getBVInBin(rb);
    REQUIRE(v);
    REQUIRE(v.value() == "01111111110000000000000000000000");
  }
}
