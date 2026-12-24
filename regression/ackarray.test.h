#pragma once

#ifndef CAMADA_REGRESSION_ACKARRAY_TEST_H_
#define CAMADA_REGRESSION_ACKARRAY_TEST_H_

// Fixtures for the Ackermann array encoding (ArrayEncoding::Ackermann).
// Every fixture expects a solver created WITH the Ackermann mode; each
// one pins down a bug class found in the original prototype (constant-
// index reads bypassing congruence, equality frozen at construction, no
// disequality witness, model poisoning, name aliasing) plus the basic
// select/store/const/ite semantics and model queries.

#include "camada.h"
#include "modelhelpers.test.h"

#include <catch2/catch_test_macros.hpp>

// Prototype bug 1: a select at a BV-constant index and a select at a
// symbolic index equal to it must alias.
inline void ack_read_congruence(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkBVSort(8);
  auto a = solver->mkSymbol("a", solver->mkArraySort(idxsort, elemsort));
  auto i = solver->mkSymbol("i", idxsort);
  auto c3 = solver->mkBVFromDec(3, 8);

  solver->addConstraint(solver->mkEqual(i, c3));
  solver->addConstraint(solver->mkNot(solver->mkEqual(
      solver->mkArraySelect(a, i), solver->mkArraySelect(a, c3))));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);
}

// Distinct index terms are free to hold different values — and forced
// together the moment the indexes are equated.
inline void ack_distinct_index_reads(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkBVSort(8);
  auto a = solver->mkSymbol("a", solver->mkArraySort(idxsort, elemsort));
  auto i = solver->mkSymbol("i", idxsort);
  auto j = solver->mkSymbol("j", idxsort);

  solver->addConstraint(
      solver->mkEqual(solver->mkArraySelect(a, i), solver->mkBVFromDec(1, 8)));
  solver->addConstraint(
      solver->mkEqual(solver->mkArraySelect(a, j), solver->mkBVFromDec(2, 8)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  solver->push();
  solver->addConstraint(solver->mkEqual(i, j));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  solver->pop();
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

// Store/select semantics: a store is visible at its own index and
// transparent at every other.
inline void ack_store_select_semantics(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkBVSort(8);
  auto a = solver->mkSymbol("a", solver->mkArraySort(idxsort, elemsort));
  auto i = solver->mkSymbol("i", idxsort);
  auto j = solver->mkSymbol("j", idxsort);
  auto v = solver->mkBVFromDec(42, 8);
  auto b = solver->mkArrayStore(a, i, v);

  solver->push();
  solver->addConstraint(
      solver->mkNot(solver->mkEqual(solver->mkArraySelect(b, i), v)));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  solver->pop();

  solver->push();
  solver->addConstraint(solver->mkNot(solver->mkEqual(i, j)));
  solver->addConstraint(solver->mkNot(solver->mkEqual(
      solver->mkArraySelect(b, j), solver->mkArraySelect(a, j))));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);
  solver->pop();
}

// Prototype bug 2: an equality asserted before any reads exist must
// still constrain reads created afterwards.
inline void ack_equality_before_reads(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkBVSort(8);
  auto arrsort = solver->mkArraySort(idxsort, elemsort);
  auto a = solver->mkSymbol("a", arrsort);
  auto b = solver->mkSymbol("b", arrsort);

  solver->addConstraint(solver->mkEqual(a, b));
  // Reads arrive only now.
  auto k = solver->mkSymbol("k", idxsort);
  solver->addConstraint(solver->mkNot(solver->mkEqual(
      solver->mkArraySelect(a, k), solver->mkArraySelect(b, k))));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);
}

// Prototype bug 3: `a != b` with no other constraints must be
// satisfiable — a difference must be exhibitable at some index.
inline void ack_disequality_witness(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkBVSort(8);
  auto arrsort = solver->mkArraySort(idxsort, elemsort);
  auto a = solver->mkSymbol("a", arrsort);
  auto b = solver->mkSymbol("b", arrsort);

  solver->addConstraint(solver->mkNot(solver->mkEqual(a, b)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

// Prototype bug 7: equality over ite-arrays must decide the condition,
// not compare both branches blindly.
inline void ack_ite_array_semantics(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkBVSort(8);
  auto a = solver->mkSymbol("a", solver->mkArraySort(idxsort, elemsort));
  auto c = solver->mkSymbol("c", solver->mkBoolSort());
  auto i = solver->mkBVFromDec(7, 8);
  auto one = solver->mkBVFromDec(1, 8);
  auto two = solver->mkBVFromDec(2, 8);
  auto x = solver->mkIte(c, solver->mkArrayStore(a, i, one),
                         solver->mkArrayStore(a, i, two));

  solver->push();
  solver->addConstraint(solver->mkEqual(solver->mkArraySelect(x, i), one));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  auto cval = solver->getBool(c);
  REQUIRE(cval);
  REQUIRE(cval.value());
  solver->pop();

  solver->addConstraint(solver->mkNot(c));
  solver->addConstraint(solver->mkEqual(solver->mkArraySelect(x, i), one));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);
}

// Prototype bug 5: model queries must not poison the assertion set — a
// re-check after getArrayElement calls returns the same verdict.
inline void ack_model_query_stability(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkBVSort(8);
  auto a = solver->mkSymbol("a", solver->mkArraySort(idxsort, elemsort));
  auto v = solver->mkBVFromDec(9, 8);
  solver->addConstraint(
      solver->mkEqual(solver->mkArraySelect(a, solver->mkBVFromDec(1, 8)), v));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  // Constrained index: exact value. Unconstrained index: some stable
  // value, the same on a repeated query against the same model.
  auto at1 = arrayElement(solver, a, solver->mkBVFromDec(1, 8));
  auto at1val = solver->getBVInBin(at1);
  REQUIRE(at1val);
  REQUIRE(at1val.value() == "00001001");
  auto at5a = arrayElement(solver, a, solver->mkBVFromDec(5, 8));
  auto at5b = arrayElement(solver, a, solver->mkBVFromDec(5, 8));
  auto at5aval = solver->getBVInBin(at5a);
  auto at5bval = solver->getBVInBin(at5b);
  REQUIRE(at5aval);
  REQUIRE(at5bval);
  REQUIRE(at5aval.value() == at5bval.value());

  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

// Building a read after a SAT check asserts Ackermann axioms over fresh
// symbols, and Z3, Bitwuzla and Yices drop their model on any assert. The
// getter must then report the lost model, not reach a backend without one
// (#240: Z3 threw "there is no current model", Bitwuzla and Yices aborted).
inline void ack_read_after_check_reports(const camada::SMTSolverRef &solver) {
  auto sort = solver->mkArraySort(solver->mkBVSort(8), solver->mkBVSort(8));
  auto a = solver->mkSymbol("rac_a", sort);
  auto b = solver->mkSymbol("rac_b", sort);
  auto three = solver->mkBVFromDec(3, 8);
  auto read = solver->mkArraySelect(a, three);
  solver->addConstraint(solver->mkEqual(a, b));
  solver->addConstraint(solver->mkEqual(read, solver->mkBVFromDec(5, 8)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  // A read at an index the model already has keeps the model.
  (void)solver->mkArraySelect(b, three);
  auto Kept = solver->getBVInBin(read);
  if (Kept)
    REQUIRE(Kept.value() == "00000101");
  else
    REQUIRE(Kept.error().Code == camada::SMTErrorCode::InvalidUsage);

  // A read at a new index mints a symbol the model has no value for.
  (void)solver->mkArraySelect(b, solver->mkBVFromDec(7, 8));
  (void)solver->mkArrayStore(b, solver->mkBVFromDec(4, 8), three);
  auto Lost = solver->getBVInBin(read);
  if (Lost)
    REQUIRE(Lost.value() == "00000101");
  else
    REQUIRE(Lost.error().Code == camada::SMTErrorCode::InvalidUsage);
}

// Prototype bug 6: a user symbol shaped like an internal leaf name must
// not alias a read (internal reads live in the reserved __CAMADA_ name
// space, which mkSymbol rejects for users).
inline void ack_internal_name_no_alias(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkBVSort(8);
  auto a = solver->mkSymbol("a", solver->mkArraySort(idxsort, elemsort));
  auto user = solver->mkSymbol("a__at__00000011", elemsort);
  auto read = solver->mkArraySelect(a, solver->mkBVFromDec(3, 8));

  solver->addConstraint(solver->mkNot(solver->mkEqual(user, read)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
}

// Constant arrays: every index reads the initializer; stores layer on
// top; the ConstArrayLowering argument is moot in this mode but must be
// accepted.
inline void ack_const_array_semantics(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto init = solver->mkBVFromDec(5, 8);

  for (auto lowering :
       {camada::ConstArrayLowering::Auto, camada::ConstArrayLowering::Native,
        camada::ConstArrayLowering::Lazy}) {
    solver->push();
    auto arr = solver->mkArrayConst(idxsort, init, lowering);
    auto k = solver->mkSymbol("k", idxsort);
    solver->addConstraint(
        solver->mkNot(solver->mkEqual(solver->mkArraySelect(arr, k), init)));
    REQUIRE(solver->check() == camada::CheckResult::UNSAT);
    solver->pop();
  }

  auto arr = solver->mkArrayConst(idxsort, init);
  auto i = solver->mkBVFromDec(2, 8);
  auto v = solver->mkBVFromDec(7, 8);
  auto b = solver->mkArrayStore(arr, i, v);
  solver->addConstraint(solver->mkNot(solver->mkEqual(
      solver->mkArraySelect(b, solver->mkBVFromDec(4, 8)), init)));
  REQUIRE(solver->check() == camada::CheckResult::UNSAT);
}

// b == store(a, 1, 42): the store holds for b only, a keeps its own
// value at 1, and b's value at any other index carries over to a (#239).
inline void ack_store_link_model(const camada::SMTSolverRef &solver) {
  auto bv8 = solver->mkBVSort(8);
  auto arrsort = solver->mkArraySort(bv8, bv8);
  auto a = solver->mkSymbol("a", arrsort);
  auto b = solver->mkSymbol("b", arrsort);
  auto one = solver->mkBVFromDec(1, 8);
  auto five = solver->mkBVFromDec(5, 8);
  solver->addConstraint(solver->mkEqual(
      b, solver->mkArrayStore(a, one, solver->mkBVFromDec(42, 8))));
  solver->addConstraint(solver->mkEqual(solver->mkArraySelect(a, one),
                                        solver->mkBVFromDec(7, 8)));
  solver->addConstraint(solver->mkEqual(solver->mkArraySelect(b, five),
                                        solver->mkBVFromDec(3, 8)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  const auto at = [&](const camada::SMTExprRef &Arr,
                      const camada::SMTExprRef &Idx) {
    return solver->getBV(arrayElement(solver, Arr, Idx)).value();
  };
  REQUIRE(at(a, one) == 7);
  REQUIRE(at(b, one) == 42);
  REQUIRE(at(a, five) == 3);

  auto model = solver->getArrayValues(a);
  REQUIRE(model);
  int seen = 0;
  for (const auto &entry : model.value().Entries) {
    auto idx = solver->getBV(entry.first).value();
    if (idx == 1 || idx == 5) {
      REQUIRE(solver->getBV(entry.second).value() == (idx == 1 ? 7 : 3));
      ++seen;
    }
  }
  REQUIRE(seen == 2);
}

// getArrayValues: stored indexes appear with their values; a constant
// root reports its initializer as the base.
inline void ack_array_model_values(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkBVSort(8);
  auto a = solver->mkSymbol("a", solver->mkArraySort(idxsort, elemsort));
  auto i = solver->mkBVFromDec(3, 8);
  auto v = solver->mkBVFromDec(42, 8);
  auto b = solver->mkArrayStore(a, i, v);
  // Anchor one read on the root so it shows up as an entry too.
  auto k = solver->mkBVFromDec(1, 8);
  auto w = solver->mkBVFromDec(9, 8);
  solver->addConstraint(solver->mkEqual(solver->mkArraySelect(a, k), w));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  auto model = solver->getArrayValues(b);
  REQUIRE(model);
  bool sawStore = false, sawRead = false;
  for (const auto &entry : model.value().Entries) {
    auto idxval = solver->getBVInBin(entry.first);
    auto elemval = solver->getBVInBin(entry.second);
    REQUIRE(idxval);
    REQUIRE(elemval);
    if (idxval.value() == "00000011") {
      REQUIRE(elemval.value() == "00101010");
      sawStore = true;
    }
    if (idxval.value() == "00000001") {
      REQUIRE(elemval.value() == "00001001");
      sawRead = true;
    }
  }
  REQUIRE(sawStore);
  REQUIRE(sawRead);
  REQUIRE(!model.value().Base);

  auto constArr = solver->mkArrayConst(idxsort, solver->mkBVFromDec(5, 8));
  auto constModel = solver->getArrayValues(constArr);
  REQUIRE(constModel);
  REQUIRE(constModel.value().Base);
  auto baseval = solver->getBVInBin(constModel.value().Base);
  REQUIRE(baseval);
  REQUIRE(baseval.value() == "00000101");
}

// FP-sorted elements compose: reads are ordinary FP variables and the
// per-sort model getters evaluate them (BV-encoded FP works on every
// backend, so that is what this exercises).
inline void ack_fp_element_semantics(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkFP32Sort(camada::FPEncoding::BV);
  auto a = solver->mkSymbol("a", solver->mkArraySort(idxsort, elemsort));
  auto i = solver->mkBVFromDec(3, 8);
  auto v = solver->mkFP32(1.5f, camada::FPEncoding::BV);

  solver->addConstraint(solver->mkEqual(solver->mkArraySelect(a, i), v));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  auto at3 = arrayElement(solver, a, solver->mkBVFromDec(3, 8));
  auto fpval = solver->getFP32(at3);
  REQUIRE(fpval);
  REQUIRE(fpval.value() == 1.5f);
  // Unconstrained index: the synthesized default must evaluate too.
  auto at9 = arrayElement(solver, a, solver->mkBVFromDec(9, 8));
  REQUIRE(solver->getFP32(at9));
}

// Native rounding-mode elements: an unconstrained read used to abort
// because the default synthesis had no RM arm. Kept out of the flat
// driver: the STP pipe child has no FP theory.
inline void ack_rm_element_default(const camada::SMTSolverRef &solver) {
  if (!solver->supports(camada::SolverFeature::NativeFloatingPoint))
    return;
  auto a = solver->mkSymbol(
      "a", solver->mkArraySort(solver->mkBVSort(8),
                               solver->mkRMSort(camada::FPEncoding::Native)));
  solver->addConstraint(solver->mkEqual(
      solver->mkArraySelect(a, solver->mkBVFromDec(1, 8)),
      solver->mkRM(camada::RM::ROUND_TO_ZERO, camada::FPEncoding::Native)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  auto at1 = solver->getRM(arrayElement(solver, a, solver->mkBVFromDec(1, 8)));
  REQUIRE(at1);
  REQUIRE(at1.value() == camada::RM::ROUND_TO_ZERO);
  REQUIRE(solver->getRM(arrayElement(solver, a, solver->mkBVFromDec(3, 8))));
}

// checkSatAssuming over array constraints: congruence axioms are ordinary
// journaled constraints, so they survive whichever mechanism the backend
// uses (native assumptions or the push/assert/check/pop fallback).
inline void ack_check_sat_assuming(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto elemsort = solver->mkBVSort(8);
  auto a = solver->mkSymbol("a", solver->mkArraySort(idxsort, elemsort));
  auto i = solver->mkSymbol("i", idxsort);
  auto j = solver->mkSymbol("j", idxsort);

  solver->addConstraint(
      solver->mkEqual(solver->mkArraySelect(a, i), solver->mkBVFromDec(1, 8)));
  solver->addConstraint(
      solver->mkEqual(solver->mkArraySelect(a, j), solver->mkBVFromDec(2, 8)));
  REQUIRE(solver->checkSatAssuming({solver->mkEqual(i, j)}) ==
          camada::CheckResult::UNSAT);
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  REQUIRE(solver->checkSatAssuming({solver->mkNot(solver->mkEqual(i, j))}) ==
          camada::CheckResult::SAT);
}

// The fixtures that never mint a read variable inside a (push) scope.
// SMT-LIB children that answer `unsupported` to `:global-declarations
// true` (stp) forget scoped declarations on (pop), so the journaled
// congruence re-assert would reference an undeclared symbol — a
// documented backend limitation (see emitPreamble in smtlibsolver.cpp),
// not an encoding one. ack_distinct_index_reads and
// ack_check_sat_assuming do push/pop but create all reads at the outer
// level, which is safe.
// dumpModel must survive the Camada-owned nodes this encoding puts in the
// symbol cache. A backend that walks that cache and casts every entry to
// its own expression type builds a garbage term from an Ackermann array
// symbol, which carries no backend term at all -- a SIGSEGV, not an error.
// Ordinary symbols must still appear.
inline void
ack_dump_model_skips_camada_nodes(const camada::SMTSolverRef &solver) {
  auto idxsort = solver->mkBVSort(8);
  auto arr =
      solver->mkSymbol("ackdump_arr", solver->mkArraySort(idxsort, idxsort));
  auto plain = solver->mkSymbol("ackdump_plain", idxsort);
  solver->addConstraint(
      solver->mkEqual(solver->mkArraySelect(arr, solver->mkBVFromDec(0, 8)),
                      solver->mkBVFromDec(3, 8)));
  solver->addConstraint(solver->mkEqual(plain, solver->mkBVFromDec(9, 8)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);

  std::string Dump;
  solver->dumpModel(Dump);
  REQUIRE(Dump.find("ackdump_plain") != std::string::npos);
  // The array's content lives entirely in the reserved __CAMADA_ackread
  // symbols, so a dump that filters those reports no array at all --
  // which the assertion above cannot see.
  REQUIRE(Dump.find("__CAMADA_ackread") != std::string::npos);
}

// The Ackermann resolver compares indexes by their model bits, which
// Bool, BV, Int and Real produce. Int indexes used to be screened out.
inline void ack_int_index_model(const camada::SMTSolverRef &solver) {
  if (!solver->supports(camada::SolverFeature::IntRealArithmetic))
    return;
  // The SMT-LIB pipeline drives a child that may reject Int outright (the
  // STP child answers `syntax error ... token: Int`), and the capability
  // flag describes the wrapper, not the child.
  if (solver->getSolverNameAndVersion().compare(0, 6, "SMTLIB") == 0)
    return;
  auto intsort = solver->mkIntSort();
  auto arr = solver->mkSymbol(
      "ackint_arr", solver->mkArraySort(intsort, solver->mkBVSort(8)));
  auto i = solver->mkSymbol("ackint_i", intsort);
  solver->addConstraint(solver->mkEqual(i, solver->mkInt(int64_t(1))));
  solver->addConstraint(solver->mkEqual(solver->mkArraySelect(arr, i),
                                        solver->mkBVFromDec(7, 8)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  auto Elem = solver->getArrayElement(arr, solver->mkInt(int64_t(1)));
  REQUIRE(Elem);
  auto V = solver->getBV(Elem.value());
  REQUIRE(V);
  REQUIRE(V.value() == 7);
  auto Values = solver->getArrayValues(arr);
  REQUIRE(Values);
  REQUIRE(Values.value().Entries.size() == 1);
}

// A native FP index has no model bits, so the query must report the gap
// rather than abort -- it used to kill the process from ordinary public
// API use.
inline void
ack_unsupported_index_sort_reports(const camada::SMTSolverRef &solver) {
  if (!solver->supports(camada::SolverFeature::NativeFloatingPoint) ||
      solver->getSolverNameAndVersion().compare(0, 6, "SMTLIB") == 0)
    return;
  auto fpsort = solver->mkFP32Sort(camada::FPEncoding::Native);
  auto arr = solver->mkSymbol("ackfp_arr",
                              solver->mkArraySort(fpsort, solver->mkBVSort(8)));
  auto i = solver->mkSymbol("ackfp_i", fpsort);
  solver->addConstraint(solver->mkEqual(solver->mkArraySelect(arr, i),
                                        solver->mkBVFromDec(7, 8)));
  REQUIRE(solver->check() == camada::CheckResult::SAT);
  auto Elem = solver->getArrayElement(arr, i);
  REQUIRE_FALSE(Elem);
  REQUIRE(Elem.error().Code == camada::SMTErrorCode::UnsupportedOperation);
  // getArrayValues hits the same limitation and must name it the same way,
  // not report it as a backend malfunction a caller cannot act on.
  auto Values = solver->getArrayValues(arr);
  REQUIRE_FALSE(Values);
  REQUIRE(Values.error().Code == camada::SMTErrorCode::UnsupportedOperation);
}

// A select used to recurse once per store and overflowed the stack at
// about 7.5k stores, a normal depth for ESBMC memory models.
inline void ack_deep_store_chain(const camada::SMTSolverRef &solver) {
  auto bv = solver->mkBVSort(32);
  auto a = solver->mkSymbol("deep_a", solver->mkArraySort(bv, bv));
  auto k = solver->mkSymbol("deep_k", bv);
  for (int I = 0; I < 20000; ++I)
    a = solver->mkArrayStore(a, solver->mkBVAdd(k, solver->mkBVFromDec(I, 32)),
                             solver->mkBVFromDec(I, 32));
  auto sel = solver->mkArraySelect(a, solver->mkSymbol("deep_j", bv));
  REQUIRE(sel->Sort == bv);
}

inline void ack_array_tests_flat(const camada::SMTSolverRef &solver) {
  ack_unsupported_index_sort_reports(solver);
  solver->reset();
  ack_int_index_model(solver);
  solver->reset();
  ack_deep_store_chain(solver);
  solver->reset();
  ack_dump_model_skips_camada_nodes(solver);
  solver->reset();
  ack_read_congruence(solver);
  solver->reset();
  ack_distinct_index_reads(solver);
  solver->reset();
  ack_equality_before_reads(solver);
  solver->reset();
  ack_disequality_witness(solver);
  solver->reset();
  ack_model_query_stability(solver);
  solver->reset();
  ack_internal_name_no_alias(solver);
  solver->reset();
  ack_array_model_values(solver);
  solver->reset();
  ack_store_link_model(solver);
  solver->reset();
  ack_fp_element_semantics(solver);
  solver->reset();
  ack_check_sat_assuming(solver);
  solver->reset();
  ack_read_after_check_reports(solver);
}

// Everything, including fixtures that mint reads inside (push) scopes —
// the entry point for native backends and children with global
// declarations.
inline void ack_array_tests(const camada::SMTSolverRef &solver) {
  ack_array_tests_flat(solver);
  solver->reset();
  ack_store_select_semantics(solver);
  solver->reset();
  ack_ite_array_semantics(solver);
  solver->reset();
  ack_const_array_semantics(solver);
  solver->reset();
  ack_rm_element_default(solver);
}

#endif
