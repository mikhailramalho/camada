#pragma once

#include "ackarray.test.h"
#include "array.test.h"
#include "bvconformance.test.h"
#include "fp.test.h"
#include "fpconformance.test.h"
#include "fxp.test.h"
#include "fxporacle.test.h"
#include "simple.test.h"
#include "tuple.test.h"

#include <catch2/catch_test_macros.hpp>
#include <csignal>
#include <cstdlib>
#include <string>
#include <utility>
#if !defined(_WIN32)
#include <sys/wait.h>
#include <unistd.h>
#if defined(__linux__)
#include <sys/prctl.h>
#endif
#endif

// The abort helpers below fork a child whose SIGABRT is the pass condition.
// On hosts that route crashes through a core_pattern pipe handler (Ubuntu's
// apport, systemd-coredump), every such intentional abort invokes the
// handler -- RLIMIT_CORE does not gate pipe handlers -- which inspects a
// process with every solver library mapped, serialized behind the handler's
// lock. Measured: ~1s per abort, turning these suites from milliseconds
// into minutes. A non-dumpable child skips the core pipeline entirely while
// the parent still sees the same SIGABRT.
inline void disable_core_dump() {
#if defined(__linux__)
  prctl(PR_SET_DUMPABLE, 0);
#endif
}

#define RESETANDTEST(testname)                                                 \
  solver->reset();                                                             \
  testname(solver);

#define RESETANDARGTEST(testname, arg)                                         \
  solver->reset();                                                             \
  testname(solver, arg);

// Runs Body in a forked child and returns what the child wrote to stderr,
// requiring that it die of SIGABRT. A sort mismatch that aborts with the right
// signal but an unhelpful message is still a bug for the consumer trying to
// find which of its types mapped wrong, so tests can assert on the diagnostic.
//
// The child writes to a temporary file rather than a pipe: other fixtures in
// this suite fork too, and a pipe held open across those forks is inherited
// by their children, so the read here would block until they exit.
template <typename Fn> inline std::string abort_message(Fn &&Body) {
#if defined(_WIN32)
  SKIP("Abort regression helper is not implemented on Windows");
  return {};
#else
  char Path[] = "/tmp/camada-abort-XXXXXX";
  const int fd = mkstemp(Path);
  REQUIRE(fd != -1);

  const pid_t pid = fork();
  REQUIRE(pid != -1);

  if (pid == 0) {
    disable_core_dump();
    dup2(fd, STDERR_FILENO);
    close(fd);
    // Catch2 installs a SIGABRT handler that reports the abort and resumes
    // the runner, so the child would carry on running the remaining test
    // cases -- and fork again in each of them. Restore the default.
    std::signal(SIGABRT, SIG_DFL);
    Body();
    std::_Exit(0);
  }

  int status = 0;
  REQUIRE(waitpid(pid, &status, 0) == pid);
  REQUIRE(WIFSIGNALED(status));
  REQUIRE(WTERMSIG(status) == SIGABRT);

  REQUIRE(lseek(fd, 0, SEEK_SET) == 0);
  std::string Out;
  char Buf[256];
  for (ssize_t N; (N = read(fd, Buf, sizeof(Buf))) > 0;)
    Out.append(Buf, static_cast<size_t>(N));
  close(fd);
  unlink(Path);
  return Out;
#endif
}

// Requires that Body dies of SIGABRT.
template <typename Fn> inline void require_abort(Fn &&Body) {
  (void)abort_message(std::forward<Fn>(Body));
}

// Degenerate formats whose significand cannot be renormalized within the
// exponent arithmetic width are rejected at sort creation for the BV
// encoding (they would silently misround; see mkFPSort). Lives here
// rather than fp.test.h because it needs require_abort.
// A leading-sign count needs a target wide enough to hold it; a narrower
// one would silently truncate. Lives here because it needs require_abort.
inline void
fxp_countls_narrow_target_rejected(const camada::SMTSolverRef &solver) {
  auto s64 = solver->mkFXPSort(64, 31, true);
  auto x = solver->mkSymbol("fxp_cls_narrow", s64);
  require_abort([&]() { (void)solver->mkFXPCountls(x, 4); });
  // Six bits hold 63, the largest count for this format.
  REQUIRE(solver->mkFXPCountls(x, 6)->getWidth() == 6);
}

// A source exponent wider than the conversion's 64-bit range math is
// rejected; at 62 bits it used to loop forever. Lives here because it
// needs require_abort.
inline void
fxp_from_wide_exponent_rejected(const camada::SMTSolverRef &solver) {
  auto x = solver->mkSymbol("fxp_wide_exp",
                            solver->mkFPSort(62, 10, camada::FPEncoding::BV));
  require_abort([&]() {
    (void)solver->mkFPToFXP(x, solver->mkFXPSort(16, 8, true),
                            camada::FXPRM::TowardZero);
  });
}

// A handle only means anything to the solver that made it: passing one to
// another instance used to reach the backend, where it was static_cast to
// that backend's type. Observed in release builds as an uncaught
// z3::exception between two Z3 instances and a segfault when a Yices term
// reached Z3. Lives here because it needs require_abort.
inline void foreign_handle_rejected(const camada::SMTSolverRef &solver,
                                    const camada::SMTSolverRef &other) {
#if !CAMADA_CHECKED_HANDLES
  // Unchecked handles carry no owner, so a foreign one cannot be detected
  // and its use stays undefined behavior by contract.
  (void)solver;
  (void)other;
  SKIP("foreign-handle detection is compiled out (CAMADA_CHECKED_HANDLES=OFF)");
#else
  auto mine = solver->mkSymbol("own", solver->mkBVSort(8));
  auto theirs = other->mkSymbol("foreign", other->mkBVSort(8));

  // As an operand, on either side of the operation.
  require_abort([&]() { (void)solver->mkBVAdd(theirs, mine); });
  require_abort([&]() { (void)solver->mkBVAdd(mine, theirs); });
  require_abort([&]() { (void)solver->mkBVNot(theirs); });
  require_abort([&]() { (void)solver->mkEqual(theirs, mine); });

  // As a constraint, and as the subject of a model query.
  require_abort(
      [&]() { solver->addConstraint(other->mkEqual(theirs, theirs)); });

  // Sort parameters route through no operand guard, so check one.
  require_abort([&]() { (void)solver->mkSymbol("s", other->mkBVSort(4)); });
  require_abort([&]() {
    (void)solver->mkArraySort(other->mkBVSort(4), solver->mkBVSort(4));
  });
  // Literal builders take a sort too; -1, 0 and 1 used to be cached under
  // the foreign sort and handed back to later calls on this solver.
  require_abort([&]() { (void)solver->mkBVFromDec(0, other->mkBVSort(8)); });
  require_abort([&]() { (void)solver->mkBVFromBin("0", other->mkBVSort(1)); });
  require_abort([&]() {
    (void)solver->mkFXPFromBin("0000", other->mkFXPSort(4, 2, true));
  });
  require_abort([&]() {
    (void)solver->mkFXPFromRawBV(theirs, solver->mkFXPSort(8, 4, true));
  });
  // Fixed-point operands reach the backend through the raw-BV view.
  auto theirFxp = other->mkSymbol("foreign_fxp", other->mkFXPSort(8, 4, true));
  require_abort([&]() { (void)solver->mkFXPNeg(theirFxp); });

  // Model getters, on a solver that has a model to hand back. The
  // macro-generated getters and the hand-written ones must agree here:
  // the hand-written six once skipped requireOwned and answered a foreign
  // handle with a fabricated zero instead of rejecting it.
  solver->addConstraint(solver->mkEqual(mine, solver->mkBVFromDec(7, 8)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  other->addConstraint(other->mkEqual(theirs, other->mkBVFromDec(9, 8)));
  REQUIRE(other->check() == camada::CheckResult::SAT);
  require_abort([&]() { (void)solver->getBV(theirs); });
  require_abort([&]() { (void)solver->getBVUnsigned(theirs); });
  require_abort([&]() { (void)solver->getBVInBin(theirs); });
  // Sort-matched foreign handles, so the abort can only come from the
  // ownership check and not from a sort assertion firing first. getBool is
  // macro-generated and shares the macro's single requireOwned; the rest
  // are hand-written and each carries its own, so each can lose it
  // independently. The expression builders are covered below.
  auto theirBool = other->mkSymbol("foreign_b", other->mkBoolSort());
  require_abort([&]() { (void)solver->getBool(theirBool); });
  auto theirArray =
      other->mkSymbol("foreign_arr", other->mkArraySort(other->mkBVSort(8),
                                                        other->mkBVSort(8)));
  require_abort([&]() { (void)solver->getArrayValues(theirArray); });
  require_abort([&]() {
    (void)solver->getArrayElement(theirArray, other->mkBVFromDec(0, 8));
  });
  if (solver->supports(camada::SolverFeature::IntRealArithmetic)) {
    auto theirInt = other->mkSymbol("foreign_i", other->mkIntSort());
    require_abort([&]() { (void)solver->getInt(theirInt); });
    auto theirReal = other->mkSymbol("foreign_r", other->mkRealSort());
    require_abort([&]() { (void)solver->getRational(theirReal); });
    require_abort([&]() { (void)solver->getRealNumerator(theirReal); });
    require_abort([&]() { (void)solver->getRealDenominator(theirReal); });
  }
  {
    // The BV encoding exists on every backend, so this needs no feature
    // gate -- and getFXP reaches its ownership check through getBVInBin.
    auto theirFP =
        other->mkSymbol("foreign_f", other->mkFP32Sort(camada::FPEncoding::BV));
    require_abort([&]() { (void)solver->getFPInBin(theirFP); });
  }

  // Expression builders: a foreign operand used to segfault here, and
  // mkTupleUpdate was worse still -- it returned an expression owned by
  // the other solver with no diagnostic at all.
  require_abort([&]() { (void)solver->mkBVExtract(3, 0, theirs); });
  require_abort([&]() { (void)solver->mkBVConcat(theirs, mine); });
  require_abort([&]() { (void)solver->mkBVConcat(mine, theirs); });
  require_abort([&]() {
    (void)solver->mkIte(other->mkSymbol("foreign_c", other->mkBoolSort()), mine,
                        mine);
  });
  {
    auto theirArr =
        other->mkSymbol("foreign_sel", other->mkArraySort(other->mkBVSort(8),
                                                          other->mkBVSort(8)));
    require_abort([&]() {
      (void)solver->mkArraySelect(theirArr, other->mkBVFromDec(0, 8));
    });
    require_abort([&]() {
      (void)solver->mkArrayStore(theirArr, other->mkBVFromDec(0, 8),
                                 other->mkBVFromDec(1, 8));
    });
  }
  if (solver->supports(camada::SolverFeature::NativeTuples)) {
    auto theirTuple =
        other->mkSymbol("foreign_t", other->mkTupleSort({other->mkBVSort(8)}));
    require_abort([&]() { (void)solver->mkTupleSelect(theirTuple, 0); });
    require_abort([&]() {
      (void)solver->mkTupleUpdate(theirTuple, 0, solver->mkBVFromDec(1, 8));
    });
  }

  // Assumptions are an entry point of their own: they bypass the builder
  // and getter checks entirely and reach the backend's own cast, where a
  // foreign handle surfaced as an uncaught vendor exception.
  require_abort([&]() {
    (void)solver->checkSatAssuming(
        {other->mkSymbol("foreign_assume", other->mkBoolSort())});
  });

  // The solver's own handles keep working after all that.
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  auto v = solver->getBV(mine);
  REQUIRE(v);
  REQUIRE(v.value() == 7);
#endif
}

inline void pop_past_root_rejected(const camada::SMTSolverRef &solver) {
  // Each check runs in a forked child, so the abort does not take the
  // test process with it and the parent's scope depth is untouched.
  require_abort([&]() { solver->pop(1); });
  solver->push(1);
  require_abort([&]() { solver->pop(2); });
  solver->pop(1);
  auto x = solver->mkSymbol("pop_x", solver->mkBVSort(4));
  solver->addConstraint(solver->mkEqual(x, solver->mkBVFromDec(1, 4)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

// getRM on a non-rounding-mode expression is a usage error. Lives here
// because it needs require_abort.
// A model query the backend cannot evaluate must report, not crash. MathSAT
// answers an error term for a rounding-mode equality that is false in the
// model, and passing one to its term predicates segfaults -- so reading the
// false arm of two competing equalities used to kill the process.
inline void false_rm_equality_reports(const camada::SMTSolverRef &solver) {
  // Native encoding: under the BV encoding a rounding mode is a bitvector
  // and the backend never sees a rounding-mode equality at all, so the
  // crashing path is unreachable there.
  if (!solver->supports(camada::SolverFeature::NativeFloatingPoint))
    return;
  auto rm =
      solver->mkSymbol("frm", solver->mkRMSort(camada::FPEncoding::Native));
  auto rtp =
      solver->mkRM(camada::RM::ROUND_TO_PLUS_INF, camada::FPEncoding::Native);
  auto rtz =
      solver->mkRM(camada::RM::ROUND_TO_ZERO, camada::FPEncoding::Native);
  auto IsRTP = solver->mkEqual(rm, rtp);
  auto IsRTZ = solver->mkEqual(rm, rtz);
  solver->addConstraint(IsRTP);
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  auto True = solver->getBool(IsRTP);
  REQUIRE(True);
  REQUIRE(True.value());

  // The false one: either a value or an error, never a crash.
  auto False = solver->getBool(IsRTZ);
  if (False)
    REQUIRE_FALSE(False.value());
  else
    REQUIRE(False.error().Code == camada::SMTErrorCode::InvalidModelValue);
}

inline void rm_getter_rejects_non_rm(const camada::SMTSolverRef &solver) {
  auto bv = solver->mkSymbol("not_rm", solver->mkBVSort(8));
  solver->addConstraint(solver->mkEqual(bv, solver->mkBVFromDec(1, 8)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  require_abort([&]() { (void)solver->getRM(bv); });
}

// A sort error must name the operation and the sorts. ESBMC hit "Expected
// expressions with same sort" out of mkEqual and had no way to tell which of
// its own types mapped wrong, nor which call produced it. These aborts, so
// the message text is the only channel the check has.
inline void sort_mismatch_names_both_sorts(const camada::SMTSolverRef &solver) {
  auto bv8 = solver->mkSymbol("a", solver->mkBVSort(8));
  auto bv32 = solver->mkSymbol("b", solver->mkBVSort(32));
  const std::string Mismatch =
      abort_message([&]() { (void)solver->mkEqual(bv8, bv32); });
  REQUIRE(Mismatch.find("mkEqual") != std::string::npos);
  REQUIRE(Mismatch.find("(_ BitVec 8)") != std::string::npos);
  REQUIRE(Mismatch.find("(_ BitVec 32)") != std::string::npos);

  // The operation name reaches the check through the wrapper macros, so a
  // macro-generated builder must report its own name rather than the helper's.
  const std::string Wrapped =
      abort_message([&]() { (void)solver->mkBVAdd(bv8, bv32); });
  REQUIRE(Wrapped.find("mkBVAdd") != std::string::npos);

  // Nested sorts are spelled out too -- an array mismatch is exactly the
  // case where naming only the outer kind says nothing.
  auto arr = solver->mkSymbol(
      "arr", solver->mkArraySort(solver->mkBVSort(8), solver->mkBVSort(8)));
  const std::string Nested =
      abort_message([&]() { (void)solver->mkBVNeg(arr); });
  REQUIRE(Nested.find("mkBVNeg") != std::string::npos);
  REQUIRE(Nested.find("(Array (_ BitVec 8) (_ BitVec 8))") !=
          std::string::npos);
}

inline void fp_degenerate_format_rejected(const camada::SMTSolverRef &solver) {
  require_abort(
      [&]() { (void)solver->mkFPSort(2, 10, camada::FPEncoding::BV); });
  // The boundary format itself is accepted: 2*(4+1)+5 = 15 = 2^(3+1)-1.
  auto ok = solver->mkFPSort(3, 4, camada::FPEncoding::BV);
  REQUIRE(ok->isFPSort());
}

// mkFPSort only rejects a significand too wide for the exponent. The
// opposite corner -- a wide exponent over a narrow significand -- used to
// build a sort whose operations then aborted, because the encoding derived
// intermediate widths by subtracting the two and underflowed. Each such
// width is now fitted to whichever side is larger, so every format mkFPSort
// accepts encodes. See issue #199.
inline void
fp_narrow_significand_operations_encode(const camada::SMTSolverRef &solver) {
  constexpr auto BV = camada::FPEncoding::BV;
  const auto rm = [&]() { return solver->mkRM(camada::RM::ROUND_TO_EVEN, BV); };
  const auto sym = [&](const char *N, unsigned E, unsigned S) {
    return solver->mkSymbol(N, solver->mkFPSort(E, S, BV));
  };

  // roundToIntegral: the shift is (sbits-1) - exponent, computed in a width
  // holding both, and the renormalization shift no longer assumes
  // sbits > ebits. e5s4 needed SigWidth+1 >= ExpWidth+2 before.
  REQUIRE(solver->mkFPToIntegral(sym("ni_a", 5, 4), rm())->isFPSort());
  REQUIRE(solver->mkFPToIntegral(sym("ni_b", 12, 2), rm())->isFPSort());
  REQUIRE(solver->mkFPToIntegral(sym("ni_ok", 5, 6), rm())->isFPSort());

  // Division: the exponent correction fits the shift amount rather than
  // extracting a fixed range, and the overflow-detect slice is empty (so
  // overflow is impossible) once the significand is a single bit.
  {
    auto a = sym("nd_a", 8, 3);
    REQUIRE(solver->mkFPDiv(a, a, rm())->isFPSort());
  }
  {
    auto a = sym("nd_b", 3, 1);
    REQUIRE(solver->mkFPDiv(a, a, rm())->isFPSort());
  }
  {
    auto a = sym("nd_ok", 8, 5);
    REQUIRE(solver->mkFPDiv(a, a, rm())->isFPSort());
  }

  // FMA: both the alignment and the renormalization shift are fitted.
  {
    auto a = sym("nf_a", 8, 1);
    REQUIRE(solver->mkFPFMA(a, a, a, rm())->isFPSort());
  }
  {
    auto a = sym("nf_b", 12, 2);
    REQUIRE(solver->mkFPFMA(a, a, a, rm())->isFPSort());
  }

  // The bitvector conversions no longer depend on the source being at
  // least as wide as the target exponent: an 8-bit source can carry a
  // target format whose exponent needs more bits than the source has.
  {
    auto x = solver->mkSymbol("nc_x", solver->mkBVSort(8));
    REQUIRE(solver->mkSBVToFP(x, solver->mkFPSort(8, 3, BV), rm())->isFPSort());
    REQUIRE(solver->mkUBVToFP(x, solver->mkFPSort(8, 3, BV), rm())->isFPSort());
    REQUIRE(
        solver->mkSBVToFP(x, solver->mkFPSort(12, 2, BV), rm())->isFPSort());
  }
  {
    auto x = solver->mkSymbol("nc_ok", solver->mkBVSort(16));
    REQUIRE(solver->mkSBVToFP(x, solver->mkFPSort(8, 3, BV), rm())->isFPSort());
  }

  // fp.to_ubv/sbv into a target narrower than the exponent used to abort
  // on swapped extract bounds. (7,2) 1.0 is 1; (30,2) 6.0 is 6.
  {
    auto one = solver->mkFPFromBin("0011111100", 7, BV);
    // Sign 0, exponent 10...01 (bias + 2), significand 10.
    std::string Six = "01" + std::string(28, '0') + "110";
    auto six = solver->mkFPFromBin(Six, 30, BV);
    solver->addConstraint(solver->mkNot(solver->mkAnd(
        solver->mkEqual(solver->mkFPToUBV(one, 1), solver->mkBVFromDec(1, 1)),
        solver->mkEqual(solver->mkFPToSBV(six, 8),
                        solver->mkBVFromDec(6, 8)))));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  }
}

// Mul, fma, sqrt and the to_fp into a one-bit-narrower exponent compute a
// subnormal's exp - lz, which wrapped once SigWidth > 2^(ExpWidth-1) + 2:
// (4,11)'s smallest subnormal squared to +inf. See issue #304.
inline void fp_wide_significand_subnormals(const camada::SMTSolverRef &solver) {
  constexpr auto BV = camada::FPEncoding::BV;
  const auto rm = [&](camada::RM R) { return solver->mkRM(R, BV); };
  const auto RNE = camada::RM::ROUND_TO_EVEN;
  auto x = solver->mkFPFromBin("0000000000000001", 4, BV);
  auto pzero = solver->mkFPFromBin("0000000000000000", 4, BV);
  auto y = solver->mkFPFromBin("0000000000000000000000001", 5, BV);
  auto is = [&](const camada::SMTExprRef &E, const std::string &Bin) {
    return solver->mkEqual(
        E, solver->mkFPFromBin(Bin, E->Sort->getFPExponentWidth(), BV));
  };
  auto all = solver->mkBool(true);
  for (const auto &C :
       {is(solver->mkFPMul(x, x, rm(RNE)), "0000000000000000"),
        is(solver->mkFPMul(x, x, rm(camada::RM::ROUND_TO_PLUS_INF)),
           "0000000000000001"),
        is(solver->mkFPFMA(x, x, pzero, rm(RNE)), "0000000000000000"),
        is(solver->mkFPFMA(x, x, x, rm(camada::RM::ROUND_TO_PLUS_INF)),
           "0000000000000010"),
        is(solver->mkFPSqrt(x, rm(RNE)), "0000000101101010"),
        is(solver->mkFPSqrt(y, rm(RNE)), "0000000010110101000001010"),
        is(solver->mkFPToFP(x, solver->mkFPSort(3, 4, BV), rm(RNE)),
           "00000000")})
    all = solver->mkAnd(all, C);
  solver->addConstraint(solver->mkNot(all));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);
}

// The encodings and lowerings the group functions below run their fixtures
// under, declared once for all of them.
inline constexpr auto NativeFP = camada::FPEncoding::Native;
inline constexpr auto BVFP = camada::FPEncoding::BV;
inline constexpr auto LazyArrays = camada::ConstArrayLowering::Lazy;

// The shared suite, split by theory. Each group is independently runnable:
// every fixture resets the solver before it starts (the RESETAND* macros),
// so a group makes no assumptions about what ran before it. tests() below
// runs them all (for the custom-configuration cases); matrix.test.h runs
// each group as its own test case per backend.

// Booleans, bit-vectors, push/pop, models, symbols, solver contracts.
inline void tests_core(const camada::SMTSolverRef &solver) {
  RESETANDTEST(equal_ten);
  RESETANDTEST(symbol_name_punctuation_distinct);
  RESETANDTEST(null_sort_handle_equality);
  RESETANDTEST(bv_typed_getter_domain);
  RESETANDTEST(model_getters_require_a_model);
  RESETANDTEST(pop_underflow_rejected);
  RESETANDTEST(pop_past_root_rejected);
  RESETANDTEST(implies_semantics);
  RESETANDTEST(implies_true_implies_false);
  RESETANDTEST(bv_lshr_semantics);
  RESETANDTEST(bv_extend_by_zero_semantics);
  RESETANDTEST(bv_signed_div_rem_semantics);
  RESETANDTEST(bv_conformance_semantics);
  RESETANDTEST(fxp_gap_conformance);
  RESETANDARGTEST(fp_conformance_semantics, NativeFP);
  RESETANDARGTEST(fp_conformance_semantics, BVFP);
  RESETANDTEST(bv_overflow_semantics);
  RESETANDTEST(unknown_reason_semantics);
  RESETANDTEST(solver_timeout_semantics);

  RESETANDTEST(check_sat_assuming_semantics);
  RESETANDTEST(narrow_bv_decimal_model_value);
  RESETANDTEST(wide_negative_bv_decimal);
  RESETANDTEST(bv_shl_overflow_semantics);
  RESETANDTEST(symbol_name_reuse_across_sorts);
  RESETANDTEST(shared_subterm_model_value);
  RESETANDTEST(wide_bv_decimal_model_value);
  RESETANDTEST(incremental_push_pop);
  RESETANDTEST(push_after_unsat);
  RESETANDTEST(symbol_cache_survives_push_pop);
  RESETANDTEST(handle_invalidation_after_reset);
  RESETANDTEST(dump_string_semantics);
  RESETANDTEST(sort_mismatch_names_both_sorts);
  RESETANDTEST(arena_stress_test);
  RESETANDTEST(small_bv_cache_bounds);
  RESETANDTEST(symbol_alias_names_restart_after_reset);
}

// Arrays: native and Ackermann-compatible fixtures, eager and lazy const
// lowering, equality propagation, models.
inline void tests_arrays(const camada::SMTSolverRef &solver) {
  RESETANDTEST(array);
  RESETANDTEST(array_element_typed_sorts);
  RESETANDTEST(array_const_store_semantics);
  RESETANDTEST(bool_array_const_store_semantics);
  RESETANDTEST(const_array_nonliteral_initializer);
  RESETANDTEST(array_const_survives_push_pop);
  RESETANDTEST(wide_index_const_array_semantics);
  RESETANDTEST(const_array_select_survives_pop);
  RESETANDTEST(array_equality_semantics);
  RESETANDTEST(const_array_equality_semantics);
  RESETANDARGTEST(array, LazyArrays);
  RESETANDARGTEST(array_const_store_semantics, LazyArrays);
  RESETANDARGTEST(bool_array_const_store_semantics, LazyArrays);
  RESETANDARGTEST(array_const_survives_push_pop, LazyArrays);
  RESETANDARGTEST(wide_index_const_array_semantics, LazyArrays);
  RESETANDARGTEST(const_array_select_survives_pop, LazyArrays);
  RESETANDARGTEST(const_array_equality_semantics, LazyArrays);
  RESETANDTEST(array_model_survives_term_construction);
  RESETANDTEST(lazy_array_default_invalidates_model);
  RESETANDTEST(array_model_across_assumption_checks);
  RESETANDTEST(array_model_values);
  RESETANDTEST(const_array_model_values);
  RESETANDARGTEST(const_array_model_values, LazyArrays);
  RESETANDTEST(lazy_array_transitive_equality);
  RESETANDARGTEST(lazy_array_transitive_equality, LazyArrays);
  RESETANDTEST(array_equality_witness_congruence);
  RESETANDTEST(lazy_array_equality_reached_defaults);
  RESETANDARGTEST(lazy_array_equality_reached_defaults, LazyArrays);
  RESETANDARGTEST(lazy_array_unobserved_indexes, LazyArrays);
  RESETANDTEST(lazy_array_untracked_models);
  RESETANDARGTEST(lazy_array_untracked_models, LazyArrays);
  RESETANDTEST(const_array_lowering_interop);
}

// Tuples: native datatypes or the per-field Camada lowering, and their
// compositions with arrays.
inline void tests_tuples(const camada::SMTSolverRef &solver) {
  RESETANDTEST(tuple_semantics);
  RESETANDTEST(tuple_symbol_name_reuse_across_sorts);
  RESETANDTEST(tuple_with_array_field);
  RESETANDTEST(tuple_update_semantics);
  RESETANDTEST(tuple_deep_ite_select);
  RESETANDTEST(tuple_structural_equality);
  RESETANDTEST(tuple_array_semantics);
  RESETANDTEST(tuple_array_equality_ite);
  RESETANDTEST(tuple_array_const);
  RESETANDARGTEST(tuple_array_const, LazyArrays);
  RESETANDTEST(tuple_array_model_values);
  RESETANDARGTEST(tuple_array_model_values, LazyArrays);
  RESETANDTEST(empty_tuple_semantics);
}

// Floating-point, native and BV-encoded, including the host oracles.
inline void tests_fp(const camada::SMTSolverRef &solver) {
  RESETANDTEST(fp_native_bv_predicate_parity);
  RESETANDTEST(ieee_fp_to_bv_after_check_reports);
  RESETANDTEST(fp_neg_nan_native_bv_parity);
  RESETANDTEST(fp_sign_predicate_semantics);
  RESETANDTEST(fp_neg_nan_payload_bits);
  RESETANDTEST(fp_nan_payload_propagation);
  RESETANDTEST(fp_to_fp_nan_payload);
  RESETANDTEST(fp_to_fp_subnormal_source);
  RESETANDTEST(fp_to_bv_unspecified_is_per_operand);
  RESETANDTEST(fp_wide_exponent_formats);
  RESETANDTEST(fp_conversion_edge_cases);
  RESETANDTEST(fp_sort_width_accessors);
  RESETANDARGTEST(rm_model_value, NativeFP);
  RESETANDARGTEST(rm_model_value, BVFP);
  RESETANDTEST(bv_rm_symbol_domain);
  RESETANDTEST(false_rm_equality_reports);
  RESETANDTEST(rm_getter_rejects_non_rm);
  RESETANDARGTEST(fp_typed_getter_format, NativeFP);
  RESETANDARGTEST(fp_typed_getter_format, BVFP);
  RESETANDARGTEST(fp_equal, NativeFP);
  RESETANDARGTEST(fp_equal, BVFP);
  RESETANDARGTEST(fp_infinity_model_value, NativeFP);
  RESETANDARGTEST(fp_nan_model_value, NativeFP);
  RESETANDARGTEST(fp_neg_flip_nan_via_bv_round_trip, BVFP);
  RESETANDARGTEST(fp_arithmetics, NativeFP);
  RESETANDARGTEST(fp_arithmetics, BVFP);
  RESETANDARGTEST(fp_round_to_away, NativeFP);
  RESETANDARGTEST(fp_round_to_away, BVFP);
  RESETANDARGTEST(fp_bv_conversions, NativeFP);
  RESETANDARGTEST(fp_bv_conversions, BVFP);
  RESETANDARGTEST(fp_to_bv_unspecified_is_internal, NativeFP);
  RESETANDARGTEST(fp_to_bv_unspecified_is_internal, BVFP);
  RESETANDARGTEST(fp_ieee_bv_sort_identity, NativeFP);
  RESETANDARGTEST(fp_ieee_bv_sort_identity, BVFP);
  RESETANDARGTEST(fp_ieee_bv_bitexact_roundtrip, NativeFP);
  RESETANDARGTEST(fp_ieee_bv_bitexact_roundtrip, BVFP);
  RESETANDARGTEST(fp_ieee_bv_consistency, NativeFP);
  RESETANDARGTEST(fp_ieee_bv_consistency, BVFP);
  RESETANDARGTEST(fp_ieee_bv_any_nan_pattern, NativeFP);
  RESETANDARGTEST(fp_ieee_bv_any_nan_pattern, BVFP);
  RESETANDARGTEST(fp_to_signed_bv_multiple_widths, BVFP);
  RESETANDARGTEST(fp_denormal_round_to_integral, NativeFP);
  RESETANDARGTEST(fp_denormal_round_to_integral, BVFP);
  RESETANDARGTEST(fp_div_overflow_to_inf, NativeFP);
  RESETANDARGTEST(fp_div_overflow_to_inf, BVFP);
  RESETANDARGTEST(fp_remainder_semantics, NativeFP);
  RESETANDARGTEST(fp_remainder_semantics, BVFP);
  RESETANDARGTEST(fp_addsub_host_oracle, NativeFP);
  RESETANDARGTEST(fp_addsub_host_oracle, BVFP);
  RESETANDARGTEST(fp_sqrt_host_oracle, NativeFP);
  RESETANDARGTEST(fp_sqrt_host_oracle, BVFP);
  RESETANDARGTEST(fp_fma_host_oracle, NativeFP);
  RESETANDARGTEST(fp_fma_host_oracle, BVFP);
  RESETANDARGTEST(fp_fma_rounding_modes, NativeFP);
  RESETANDARGTEST(fp_fma_rounding_modes, BVFP);
  RESETANDTEST(native_encoding_sort_identity);
  RESETANDARGTEST(fp_muldiv_subnormal_host_oracle, NativeFP);
  RESETANDARGTEST(fp_muldiv_subnormal_host_oracle, BVFP);
  RESETANDARGTEST(fp_tointegral_large_values, NativeFP);
  RESETANDARGTEST(fp_tointegral_large_values, BVFP);
  RESETANDTEST(fp_tointegral_large_values_bv);
  RESETANDARGTEST(fp_remainder_host_oracle, NativeFP);
  RESETANDARGTEST(fp_remainder_host_oracle, BVFP);
  RESETANDARGTEST(fp_non_standard_widths, BVFP);
  RESETANDARGTEST(fp_cancellation_and_normalization, NativeFP);
  RESETANDARGTEST(fp_cancellation_and_normalization, BVFP);
  RESETANDTEST(fp_wide_format_semantics);
  RESETANDTEST(fp_degenerate_format_rejected);
  RESETANDTEST(fp_narrow_significand_operations_encode);
  RESETANDTEST(fp_wide_significand_subnormals);
}

// Fixed-point: pure common-layer BV encoding, no backend gating needed.
inline void tests_fxp(const camada::SMTSolverRef &solver) {
  RESETANDTEST(fxp_countls_narrow_target_rejected);
  RESETANDTEST(fxp_from_wide_exponent_rejected);
  RESETANDTEST(fxp_exhaustive_semantics);
  RESETANDTEST(fxp_boundary_overflow_semantics);
  RESETANDTEST(fxp_rounding_semantics);
  RESETANDTEST(fxp_conversion_matrix);
  RESETANDTEST(fxp_mixed_format_semantics);
  RESETANDTEST(fxp_shift_semantics);
  RESETANDTEST(fxp_model_and_constructs);
  RESETANDTEST(fxp_sat_exhaustive_semantics);
  RESETANDTEST(fxp_sat_shift_semantics);
  RESETANDTEST(fxp_sat_conversion_semantics);
  RESETANDTEST(fxp_symbolic_shift_semantics);
  RESETANDTEST(fxp_abs_countls_semantics);
  RESETANDTEST(fxp_sqrt_semantics);
  RESETANDTEST(fxp_exp_semantics);
  RESETANDTEST(fxp_exp_wide_rounding);
  RESETANDTEST(fxp_round_semantics);
  RESETANDTEST(fxp_oracle_semantics);
  RESETANDTEST(fxp_oracle_mixed_semantics);
  RESETANDARGTEST(fxp_fp_conversion_semantics, NativeFP);
  RESETANDARGTEST(fxp_fp_conversion_semantics, BVFP);
}

// Int/Real arithmetic, model queries and the Int<->BV bridge. Backends
// without Int/Real skip the cell through supports(IntRealArithmetic).
inline void tests_arith(const camada::SMTSolverRef &solver) {
  RESETANDTEST(int_arithmetic_semantics);
  RESETANDTEST(real_arithmetic_semantics);
  RESETANDTEST(arith_division_semantics);
  RESETANDTEST(arith_model_queries);
  RESETANDTEST(arith_conversion_semantics);
  RESETANDTEST(int_bv_conversion_semantics);
  RESETANDTEST(lazy_array_int_index_models);
}

// The fixtures the "camada-tuples" matrix cell runs: a backend with native
// datatypes forced onto Camada's per-field tuple lowering.
inline void tests_camada_tuples(const camada::SMTSolverRef &solver) {
  RESETANDTEST(tuple_semantics);
  RESETANDTEST(tuple_with_array_field);
  RESETANDTEST(tuple_array_semantics);
  RESETANDTEST(tuple_update_semantics);
  RESETANDTEST(tuple_array_const);
  RESETANDTEST(tuple_bvrm_field_model);
  RESETANDTEST(tuple_deep_ite_select);
}

// Nested array shapes: the depth-5 tuple/array tower and nested constant
// arrays. Not part of tests_arrays because the shapes need nested array
// SORTS, which STP's BV-only array theory lacks (an exclusion, not a
// supports() gate); every other backend runs them.
inline void tests_nesting(const camada::SMTSolverRef &solver) {
  RESETANDTEST(tuple_array_deep_nesting);
  RESETANDARGTEST(tuple_array_const_nested, LazyArrays);
  RESETANDARGTEST(nested_const_array_semantics, LazyArrays);
  RESETANDARGTEST(nested_const_array_survives_pop, LazyArrays);
  RESETANDTEST(nested_array_values_report);
}

// The same nested constant-array shapes under the eager (native) lowering.
// Separate from tests_nesting so a backend whose array solver cannot reason
// about native constant arrays can opt out (Bitwuzla before 0.10 did).
inline void tests_nesting_native_const(const camada::SMTSolverRef &solver) {
  RESETANDTEST(tuple_array_const_nested);
  RESETANDTEST(nested_const_array_semantics);
  RESETANDTEST(nested_const_array_survives_pop);
}

// The whole shared suite, for the cases that run it under a custom backend
// configuration.
inline void tests(const camada::SMTSolverRef &solver) {
  tests_core(solver);
  tests_arrays(solver);
  tests_tuples(solver);
  tests_fp(solver);
  tests_fxp(solver);
}
