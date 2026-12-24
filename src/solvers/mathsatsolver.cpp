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

#if SOLVER_MATHSAT_ENABLED

#include "mathsatsolver.h"
#include "../camada.h"
#include "../camadaerrors.h"

#include <cstdio>
#include <gmp.h>
#include <limits>
#include <type_traits>
#include <vector>

namespace camada {

namespace {

static inline const msat_term &toMathSATTerm(const SMTExprRef &Exp) {
  auto const &ME = toSolverExpr<MathSATExpr>(*Exp);
  assert(ME.isTerm() && "Expected MathSAT term, got declaration");
  return ME.getTerm();
}

static inline msat_decl toMathSATDecl(const SMTExprRef &Exp) {
  auto const &ME = toSolverExpr<MathSATExpr>(*Exp);
  assert(ME.isDecl() && "Expected MathSAT declaration, got term");
  return ME.getDecl();
}

static inline char *checkMathSATString(char *Str, const char *Message) {
  if (Str != nullptr)
    return Str;
  fatalError(Message);
  return nullptr;
}

static inline void mathsatCheckError(int Res, const char *Message) {
  if (Res == 0)
    return;
  fatalError(Message);
}

int mathsatTerminationTest(void *State) {
  const auto *Deadline =
      static_cast<const std::chrono::steady_clock::time_point *>(State);
  if (*Deadline == std::chrono::steady_clock::time_point{})
    return 0;
  return std::chrono::steady_clock::now() >= *Deadline ? 1 : 0;
}

} // namespace

unsigned MathSATSort::getWidthFromSolver() const {
  std::size_t w;
  if (msat_is_bv_type(*Context, Sort, &w))
    return w;

  if (msat_is_bool_type(*Context, Sort))
    return 1;

  if (msat_is_integer_type(*Context, Sort) ||
      msat_is_rational_type(*Context, Sort))
    return 0;

  if (msat_is_fp_roundingmode_type(*Context, Sort))
    return 3;

  std::size_t exp, sig;
  int isFP = msat_is_fp_type(*Context, Sort, &exp, &sig);
  assert(isFP);
  (void)isFP;
  return 1 + exp + sig;
}

void MathSATSort::dump(std::string &Out) const {
  char *s = msat_type_repr(Sort);
  Out = s;
  Out += "\n";
  msat_free(s);
}

bool MathSATExpr::equal_to(SMTExpr const &Other) const {
  if (Sort != Other.Sort || Other.getBackendKind() != getBackendKind())
    return false;
  auto const &OtherExpr = static_cast<const MathSATExpr &>(Other);
  if (isDecl() != OtherExpr.isDecl())
    return false;
  if (isDecl())
    return msat_decl_id(getDecl()) == msat_decl_id(OtherExpr.getDecl());
  return msat_term_id(getTerm()) == msat_term_id(OtherExpr.getTerm());
}

void MathSATExpr::dump(std::string &Out) const {
  if (isDecl()) {
    char *name = msat_decl_get_name(getDecl());
    Out = "(declare-fun ";
    Out += name;
    Out += " ...)\n";
    msat_free(name);
    return;
  }
  char *ast = msat_to_smtlib2(*Context, getTerm());
  Out = ast;
  Out += "\n";
  msat_free(ast);
}

MathSATSolver::MathSATSolver(const SolverConfig &SolverCfg)
    : SMTSolverImpl(SolverCfg, SMTBackendKind::MathSAT) {
  Config =
      msat_create_default_config(logic().empty() ? "AUFBV" : logic().c_str());
  msat_set_option(Config, "model_generation", "true");
  initializeContext();
  initializeCommonSingletons();
}

MathSATSolver::MathSATSolver(msat_config Config, const SolverConfig &SolverCfg)
    : SMTSolverImpl(SolverCfg, SMTBackendKind::MathSAT), Config(Config) {
  initializeContext();
  initializeCommonSingletons();
}

MathSATSolver::~MathSATSolver() {
  invalidateGeneratedObjects();
  destroyContext();
  if (!MSAT_ERROR_CONFIG(Config))
    msat_destroy_config(Config);
  Config = msat_config{};
}

void MathSATSolver::initializeContext() {
  Context = msat_create_env(Config);
  mathsatCheckError(msat_set_termination_test(Context, mathsatTerminationTest,
                                              &CheckDeadline),
                    "Could not set MathSAT termination test");
}

void MathSATSolver::destroyContext() {
  if (!MSAT_ERROR_ENV(Context))
    msat_destroy_env(Context);
  Context = msat_env{};
}

void MathSATSolver::addConstraintImpl(const SMTExprRef &Exp) {
  msat_assert_formula(Context, toMathSATTerm(Exp));
}

template <typename T>
static inline bool checkExprError(msat_env Context, const T &Value) {
  bool HasError = false;
  if constexpr (std::is_same_v<T, msat_decl>)
    HasError = MSAT_ERROR_DECL(Value);
  else if constexpr (std::is_same_v<T, msat_model>)
    HasError = MSAT_ERROR_MODEL(Value);
  else if constexpr (std::is_same_v<T, msat_term>)
    HasError = MSAT_ERROR_TERM(Value);
  else if constexpr (std::is_same_v<T, msat_model_iterator>)
    HasError = MSAT_ERROR_MODEL_ITERATOR(Value);
  else
    static_assert(!sizeof(T), "Unsupported MathSAT error-checked type");

  if (HasError) {
    std::fprintf(stderr, "MathSAT Error: %s\n",
                 msat_last_error_message(Context));
    return true;
  }
  return false;
}

#ifndef NDEBUG
static inline bool checkExprError(const SMTExpr &Exp) {
  auto const &exp = toSolverExpr<MathSATExpr>(Exp);
  return exp.isDecl() ? checkExprError(*exp.Context, exp.getDecl())
                      : checkExprError(*exp.Context, exp.getTerm());
}
#endif

SMTExprRef MathSATSolver::rewrapExprImpl(const SMTExpr &Exp,
                                         const SMTSortRef &Sort,
                                         SMTExprKind Kind) {
  assert(!checkExprError(Exp) && "Error when creating MathSAT expr.");
  const auto &Wrapped = toSolverExpr<MathSATExpr>(Exp);
  if (Wrapped.isDecl())
    return makeExprRef<MathSATExpr>(Kind, Wrapped.Context, Sort,
                                    Wrapped.getDecl());
  return makeExprRef<MathSATExpr>(Kind, Wrapped.Context, Sort,
                                  Wrapped.getTerm());
}

SMTSortRef MathSATSolver::mkBoolSortImpl() {
  return makeSortRef<MathSATSort>(MathSATSort(SMTSortKind::Bool, &Context,
                                              msat_get_bool_type(Context),
                                              SMTSort::ScalarSortData{1}));
}

SMTSortRef MathSATSolver::mkIntSortImpl() {
  return makeSortRef<MathSATSort>(
      MathSATSort(SMTSortKind::Int, &Context, msat_get_integer_type(Context)));
}

SMTSortRef MathSATSolver::mkRealSortImpl() {
  return makeSortRef<MathSATSort>(MathSATSort(SMTSortKind::Real, &Context,
                                              msat_get_rational_type(Context)));
}

SMTSortRef MathSATSolver::mkBVSortImpl(unsigned BitWidth) {
  return makeSortRef<MathSATSort>(MathSATSort(
      SMTSortKind::BV, &Context, msat_get_bv_type(Context, BitWidth),
      SMTSort::ScalarSortData{BitWidth}));
}

SMTSortRef MathSATSolver::mkRMSortImpl() {
  return makeSortRef<MathSATSort>(MathSATSort(
      SMTSortKind::RM, &Context, msat_get_fp_roundingmode_type(Context),
      SMTSort::ScalarSortData{3}));
}

SMTSortRef MathSATSolver::mkFPSortImpl(const unsigned ExpWidth,
                                       const unsigned SigWidth) {
  return makeSortRef<MathSATSort>(MathSATSort(
      SMTSortKind::FP, &Context, msat_get_fp_type(Context, ExpWidth, SigWidth),
      SMTSort::FPSortData{1 + ExpWidth + SigWidth, ExpWidth, SigWidth}));
}

SMTSortRef MathSATSolver::mkBVFPSortImpl(const unsigned ExpWidth,
                                         const unsigned SigWidth) {
  return makeSortRef<MathSATSort>(MathSATSort(
      SMTSortKind::BVFP, &Context,
      msat_get_bv_type(Context, ExpWidth + SigWidth + 1),
      SMTSort::FPSortData{ExpWidth + SigWidth + 1, ExpWidth, SigWidth}));
}

SMTSortRef MathSATSolver::mkFXPSortImpl(unsigned Width, unsigned FracBits,
                                        bool IsSigned) {
  return makeSortRef<MathSATSort>(
      MathSATSort(SMTSortKind::FXP, &Context, msat_get_bv_type(Context, Width),
                  SMTSort::FXPSortData{Width, FracBits, IsSigned}));
}

SMTSortRef MathSATSolver::mkBVRMSortImpl() {
  return makeSortRef<MathSATSort>(MathSATSort(SMTSortKind::BVRM, &Context,
                                              msat_get_bv_type(Context, 3),
                                              SMTSort::ScalarSortData{3}));
}

SMTSortRef MathSATSolver::mkArraySortImpl(const SMTSortRef &IndexSort,
                                          const SMTSortRef &ElemSort) {
  const SMTSortRef &backend_elem_sort =
      ElemSort->isBoolSort() ? mkBVSort(1) : ElemSort;
  return makeSortRef<MathSATSort>(MathSATSort(
      SMTSortKind::Array, &Context,
      msat_get_array_type(Context, toSolverSort<MathSATSort>(*IndexSort).Sort,
                          toSolverSort<MathSATSort>(*backend_elem_sort).Sort),
      SMTSort::ArraySortData{IndexSort, ElemSort}));
}

SMTSortRef
MathSATSolver::mkFunctionSortImpl(const std::vector<SMTSortRef> &DomainSorts,
                                  const SMTSortRef &CodomainSort) {
  std::vector<msat_type> Domain;
  Domain.reserve(DomainSorts.size());
  for (const auto &Sort : DomainSorts)
    Domain.push_back(toSolverSort<MathSATSort>(*Sort).Sort);
  return makeSortRef<MathSATSort>(MathSATSort(
      SMTSortKind::Function, &Context,
      msat_get_function_type(Context, Domain.data(), Domain.size(),
                             toSolverSort<MathSATSort>(*CodomainSort).Sort),
      SMTSort::FunctionSortData{DomainSorts, CodomainSort}));
}

SMTExprRef MathSATSolver::mkBVNegImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVNeg, &Context, Exp->Sort,
      msat_make_bv_neg(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkBVNotImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVNot, &Context, Exp->Sort,
      msat_make_bv_not(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkNotImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(SMTExprKind::Not, &Context, Exp->Sort,
                                  msat_make_not(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkBVAddImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVAdd, &Context, LHS->Sort,
      msat_make_bv_plus(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVSubImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVSub, &Context, LHS->Sort,
      msat_make_bv_minus(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVMulImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVMul, &Context, LHS->Sort,
      msat_make_bv_times(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVSRemImpl(const SMTExprRef &LHS,
                                       const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVSRem, &Context, LHS->Sort,
      msat_make_bv_srem(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVURemImpl(const SMTExprRef &LHS,
                                       const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVURem, &Context, LHS->Sort,
      msat_make_bv_urem(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVSDivImpl(const SMTExprRef &LHS,
                                       const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVSDiv, &Context, LHS->Sort,
      msat_make_bv_sdiv(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVUDivImpl(const SMTExprRef &LHS,
                                       const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVUDiv, &Context, LHS->Sort,
      msat_make_bv_udiv(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVShlImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVShl, &Context, LHS->Sort,
      msat_make_bv_lshl(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVAshrImpl(const SMTExprRef &LHS,
                                       const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVAshr, &Context, LHS->Sort,
      msat_make_bv_ashr(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVLshrImpl(const SMTExprRef &LHS,
                                       const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVLshr, &Context, LHS->Sort,
      msat_make_bv_lshr(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVXorImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVXor, &Context, LHS->Sort,
      msat_make_bv_xor(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVOrImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVOr, &Context, LHS->Sort,
      msat_make_bv_or(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVAndImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVAnd, &Context, LHS->Sort,
      msat_make_bv_and(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVUltImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVUlt, &Context, mkBoolSort(),
      msat_make_bv_ult(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVSltImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVSlt, &Context, mkBoolSort(),
      msat_make_bv_slt(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVUleImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVUle, &Context, mkBoolSort(),
      msat_make_bv_uleq(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkBVSleImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVSle, &Context, mkBoolSort(),
      msat_make_bv_sleq(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkAndImpl(const SMTExprRef &LHS,
                                    const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::And, &Context, mkBoolSort(),
      msat_make_and(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkOrImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::Or, &Context, mkBoolSort(),
      msat_make_or(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkArithNegImpl(const SMTExprRef &Exp) {
  const SMTExprRef &minus_one = Exp->isIntSort() ? mkInt(-1) : mkReal(-1);
  return makeExprRef<MathSATExpr>(
      SMTExprKind::ArithNeg, &Context, Exp->Sort,
      msat_make_times(Context, toMathSATTerm(minus_one), toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkArithAddImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::ArithAdd, &Context, LHS->Sort,
      msat_make_plus(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkArithSubImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS) {
  return mkArithAdd(LHS, mkArithNeg(RHS));
}

SMTExprRef MathSATSolver::mkArithMulImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::ArithMul, &Context, LHS->Sort,
      msat_make_times(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkArithDivImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS) {
  // msat_make_divide is exact rational division whatever the operand type,
  // so on integers it answers 7/2 = 7/2 rather than SMT-LIB div's 3. Floor
  // the rational quotient, the same way mkArithModImpl derives its
  // remainder.
  if (LHS->Sort->isIntSort()) {
    SMTExprRef theExp =
        mkReal2Int(mkArithDiv(mkInt2Real(LHS), mkInt2Real(RHS)));
    return rewrapExprImpl(*theExp, LHS->Sort, SMTExprKind::ArithDiv);
  }
  return makeExprRef<MathSATExpr>(
      SMTExprKind::ArithDiv, &Context, LHS->Sort,
      msat_make_divide(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkArithModImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS) {
  const SMTExprRef &lhs_real = mkInt2Real(LHS);
  const SMTExprRef &rhs_real = mkInt2Real(RHS);
  const SMTExprRef &q = mkReal2Int(mkArithDiv(lhs_real, rhs_real));
  SMTExprRef theExp = mkArithSub(LHS, mkArithMul(RHS, q));
  return rewrapAs(theExp, SMTExprKind::ArithMod);
}

SMTExprRef MathSATSolver::mkArithShlImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::ArithShl, &Context, mkIntSort(),
      msat_make_times(Context, toMathSATTerm(LHS),
                      msat_make_pow(Context, toMathSATTerm(mkInt("2")),
                                    toMathSATTerm(RHS))));
}

SMTExprRef MathSATSolver::mkArithLtImpl(const SMTExprRef &LHS,
                                        const SMTExprRef &RHS) {
  return mkNot(mkArithGe(LHS, RHS));
}

SMTExprRef MathSATSolver::mkArithGtImpl(const SMTExprRef &LHS,
                                        const SMTExprRef &RHS) {
  return mkNot(mkArithLe(LHS, RHS));
}

SMTExprRef MathSATSolver::mkArithLeImpl(const SMTExprRef &LHS,
                                        const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::ArithLe, &Context, mkBoolSort(),
      msat_make_leq(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkArithGeImpl(const SMTExprRef &LHS,
                                        const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::ArithGe, &Context, mkBoolSort(),
      msat_make_leq(Context, toMathSATTerm(RHS), toMathSATTerm(LHS)));
}

SMTExprRef MathSATSolver::mkInt2RealImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::Int2Real, &Context, mkRealSort(),
      msat_make_times(Context, toMathSATTerm(Exp), toMathSATTerm(mkReal(1))));
}

SMTExprRef MathSATSolver::mkReal2IntImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(SMTExprKind::Real2Int, &Context, mkIntSort(),
                                  msat_make_floor(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkIsIntImpl(const SMTExprRef &Exp) {
  if (Exp->isIntSort())
    return mkBool(true);

  SMTExprRef theExp = mkEqual(mkInt2Real(mkReal2Int(Exp)), Exp);
  return rewrapAs(theExp, SMTExprKind::IsInt);
}

SMTExprRef MathSATSolver::mkInt2BVImpl(const SMTExprRef &Exp, unsigned Width) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::Int2BV, &Context, mkBVSort(Width),
      msat_make_int_to_bv(Context, Width, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkBV2IntImpl(const SMTExprRef &Exp, bool IsSigned) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BV2Int, &Context, mkIntSort(),
      IsSigned ? msat_make_int_from_sbv(Context, toMathSATTerm(Exp))
               : msat_make_int_from_ubv(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkEqualImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::Equal, &Context, mkBoolSort(),
      msat_make_eq(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkIteImpl(const SMTExprRef &Cond, const SMTExprRef &T,
                                    const SMTExprRef &F) {
  if (T->isBoolSort())
    return mkOr(mkAnd(Cond, T), mkAnd(mkNot(Cond), F));

  return makeExprRef<MathSATExpr>(
      SMTExprKind::Ite, &Context, T->Sort,
      msat_make_term_ite(Context, toMathSATTerm(Cond), toMathSATTerm(T),
                         toMathSATTerm(F)));
}

SMTExprRef MathSATSolver::mkBVSignExtImpl(const SMTExprRef &Exp,
                                          unsigned ExtraBits) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVSignExt, &Context, mkBVSort(ExtraBits + Exp->getWidth()),
      msat_make_bv_sext(Context, ExtraBits, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkBVZeroExtImpl(const SMTExprRef &Exp,
                                          unsigned ExtraBits) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVZeroExt, &Context, mkBVSort(ExtraBits + Exp->getWidth()),
      msat_make_bv_zext(Context, ExtraBits, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkBVExtractImpl(unsigned High, unsigned Low,
                                          const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVExtract, &Context, mkBVSort(High - Low + 1),
      msat_make_bv_extract(Context, High, Low, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkBVConcatImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVConcat, &Context,
      mkBVSort(LHS->getWidth() + RHS->getWidth()),
      msat_make_bv_concat(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkArraySelectImpl(const SMTExprRef &Array,
                                            const SMTExprRef &Index) {
  msat_term read =
      msat_make_array_read(Context, toMathSATTerm(Array), toMathSATTerm(Index));
  if (Array->Sort->getElementSort()->isBoolSort()) {
    const SMTExprRef &one = mkBVFromDec(1, mkBVSort(1));
    return makeExprRef<MathSATExpr>(
        SMTExprKind::ArraySelect, &Context, mkBoolSort(),
        msat_make_eq(Context, read, toMathSATTerm(one)));
  }

  return makeExprRef<MathSATExpr>(SMTExprKind::ArraySelect, &Context,
                                  Array->Sort->getElementSort(), read);
}

SMTExprRef MathSATSolver::mkArrayStoreImpl(const SMTExprRef &Array,
                                           const SMTExprRef &Index,
                                           const SMTExprRef &Element) {
  msat_term backend_element = toMathSATTerm(Element);
  if (Array->Sort->getElementSort()->isBoolSort()) {
    const SMTExprRef &zero = mkBVFromDec(0, mkBVSort(1));
    const SMTExprRef &one = mkBVFromDec(1, mkBVSort(1));
    backend_element =
        msat_make_term_ite(Context, toMathSATTerm(Element), toMathSATTerm(one),
                           toMathSATTerm(zero));
  }

  return makeExprRef<MathSATExpr>(
      SMTExprKind::ArrayStore, &Context, Array->Sort,
      msat_make_array_write(Context, toMathSATTerm(Array), toMathSATTerm(Index),
                            backend_element));
}

SMTExprRef MathSATSolver::mkApplyImpl(const SMTExprRef &Function,
                                      const std::vector<SMTExprRef> &Args) {
  std::vector<msat_term> ApplyArgs;
  ApplyArgs.reserve(Args.size());
  for (const auto &Arg : Args)
    ApplyArgs.push_back(toMathSATTerm(Arg));
  return makeExprRef<MathSATExpr>(
      SMTExprKind::Apply, &Context, Function->Sort->getCodomainSort(),
      msat_make_term(Context, toMathSATDecl(Function), ApplyArgs.data()));
}

SMTExprRef MathSATSolver::mkFPAbsImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPAbs, &Context, Exp->Sort,
      msat_make_fp_abs(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkFPNegImpl(const SMTExprRef &Exp, FPNegBehavior) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPNeg, &Context, Exp->Sort,
      msat_make_fp_neg(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkFPIsInfiniteImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPIsInfinite, &Context, mkBoolSort(),
      msat_make_fp_isinf(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkFPIsNaNImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPIsNaN, &Context, mkBoolSort(),
      msat_make_fp_isnan(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkFPIsSubnormalImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPIsSubnormal, &Context, mkBoolSort(),
      msat_make_fp_issubnormal(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkFPIsNormalImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPIsNormal, &Context, mkBoolSort(),
      msat_make_fp_isnormal(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkFPIsNegativeImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPIsNegative, &Context, mkBoolSort(),
      msat_make_fp_isneg(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkFPIsPositiveImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPIsPositive, &Context, mkBoolSort(),
      msat_make_fp_ispos(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkFPIsZeroImpl(const SMTExprRef &Exp) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPIsZero, &Context, mkBoolSort(),
      msat_make_fp_iszero(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkFPMulImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS,
                                      const SMTExprRef &R) {
  return makeExprRef<MathSATExpr>(SMTExprKind::FPMul, &Context, LHS->Sort,
                                  msat_make_fp_times(Context, toMathSATTerm(R),
                                                     toMathSATTerm(LHS),
                                                     toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkFPDivImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS,
                                      const SMTExprRef &R) {
  return makeExprRef<MathSATExpr>(SMTExprKind::FPDiv, &Context, LHS->Sort,
                                  msat_make_fp_div(Context, toMathSATTerm(R),
                                                   toMathSATTerm(LHS),
                                                   toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkFPRemImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS) {
  // MathSAT does not support rem, so convert to BVFP and call the fp_api

  // We can call the conversion API directly here because the arguments were
  // already checked
  const SMTExprRef &rem =
      SMTSolverImpl::mkFPRemImpl(bvfpView(LHS), bvfpView(RHS));

  // And convert it back the right type
  SMTExprRef result = mkBVToIEEEFP(rem, LHS->Sort);
  return rewrapAs(result, SMTExprKind::FPRem);
}

SMTExprRef MathSATSolver::mkFPAddImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS,
                                      const SMTExprRef &R) {
  return makeExprRef<MathSATExpr>(SMTExprKind::FPAdd, &Context, LHS->Sort,
                                  msat_make_fp_plus(Context, toMathSATTerm(R),
                                                    toMathSATTerm(LHS),
                                                    toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkFPSubImpl(const SMTExprRef &LHS,
                                      const SMTExprRef &RHS,
                                      const SMTExprRef &R) {
  return makeExprRef<MathSATExpr>(SMTExprKind::FPSub, &Context, LHS->Sort,
                                  msat_make_fp_minus(Context, toMathSATTerm(R),
                                                     toMathSATTerm(LHS),
                                                     toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkFPSqrtImpl(const SMTExprRef &Exp,
                                       const SMTExprRef &R) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPSqrt, &Context, Exp->Sort,
      msat_make_fp_sqrt(Context, toMathSATTerm(R), toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkFPFMAImpl(const SMTExprRef &X, const SMTExprRef &Y,
                                      const SMTExprRef &Z,
                                      const SMTExprRef &R) {
  // MathSAT does not support FMA, so convert to BVFP and call the fp_api.

  // Translate the native rounding mode into the BV encoding's 3-bit value.
  // For a rounding-mode *constant* an ite chain over mkEqual(R, mkRM(...))
  // must not be used: MathSAT builds those as atoms it never folds, and its
  // model evaluator can report a false rounding-mode equality as true,
  // selecting the wrong arm -- FMA then rounded the wrong way (RTP returned
  // the round-down result). Identify a constant with the native predicates
  // instead, the same route getRMImpl takes and for the same reason.
  // A symbolic rounding mode matches none of them (mkRMSort is public, so
  // the mode can be a symbol); it goes through the probes below.
  const msat_term RTerm = toMathSATTerm(R);
  const SMTSortRef BVRMSort = mkRMSort(FPEncoding::BV);
  const auto bvRM = [&](RM Mode) {
    return mkBVFromDec(static_cast<unsigned>(Mode), BVRMSort);
  };
  SMTExprRef roundingMode;
  if (msat_term_is_fp_roundingmode_nearest_even(Context, RTerm))
    roundingMode = bvRM(RM::ROUND_TO_EVEN);
  else if (msat_term_is_fp_roundingmode_plus_inf(Context, RTerm))
    roundingMode = bvRM(RM::ROUND_TO_PLUS_INF);
  else if (msat_term_is_fp_roundingmode_minus_inf(Context, RTerm))
    roundingMode = bvRM(RM::ROUND_TO_MINUS_INF);
  else if (msat_term_is_fp_roundingmode_zero(Context, RTerm))
    roundingMode = bvRM(RM::ROUND_TO_ZERO);
  else {
    // The probes cover four modes only: MathSAT has no round-to-away term
    // at all (mkRMImpl fatalErrors on it, and there is no
    // msat_make_fp_roundingmode_away). Assert that rather than leave the
    // reader to infer it.
    fatalErrorIf(nativeRoundToAwaySupport(),
                 "MathSAT gained a native round-to-away mode: the rounding "
                 "probes below need an RNA case, since RNA would take the "
                 "RTP arm");
    // Telling the modes apart with mkEqual(R, mkRM(...)) is sound, but
    // MathSAT then builds broken models: with R equal to RTP and compared
    // against RNE, it reports R as no mode at all and the FMA rounded down.
    // Probe R with additions instead, whose results differ per mode.
    // ponytail: three FP32 adders per symbolic-mode FMA; a narrower format
    // would be cheaper if this ever shows up in a profile.
    const auto fp = [&](float F) { return mkFP32(F, FPEncoding::Native); };
    const auto rounds = [&](float A, float B, float Want) {
      return mkFPEqual(mkFPAdd(fp(A), fp(B), R), fp(Want));
    };
    // A tie above 1.0 rounds up only under RTP; its negation rounds down
    // only under RTN; three quarters of an ulp rounds up under RNE or RTP.
    roundingMode = mkIte(
        rounds(1.0f, 0x1p-24f, 1.0f + 0x1p-23f), bvRM(RM::ROUND_TO_PLUS_INF),
        mkIte(rounds(-1.0f, -0x1p-24f, -1.0f - 0x1p-23f),
              bvRM(RM::ROUND_TO_MINUS_INF),
              mkIte(rounds(1.0f, 0x3p-25f, 1.0f + 0x1p-23f),
                    bvRM(RM::ROUND_TO_EVEN), bvRM(RM::ROUND_TO_ZERO))));
  }

  // We can call the conversion API directly here because the arguments were
  // already checked
  const SMTExprRef &fma = SMTSolverImpl::mkFPFMAImpl(bvfpView(X), bvfpView(Y),
                                                     bvfpView(Z), roundingMode);

  // And convert it back the right type
  SMTExprRef result = mkBVToIEEEFP(fma, X->Sort);
  return rewrapAs(result, SMTExprKind::FPFMA);
}

SMTExprRef MathSATSolver::mkFPLtImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPLt, &Context, mkBoolSort(),
      msat_make_fp_lt(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkFPLeImpl(const SMTExprRef &LHS,
                                     const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPLe, &Context, mkBoolSort(),
      msat_make_fp_leq(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkFPEqualImpl(const SMTExprRef &LHS,
                                        const SMTExprRef &RHS) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPEqual, &Context, mkBoolSort(),
      msat_make_fp_equal(Context, toMathSATTerm(LHS), toMathSATTerm(RHS)));
}

SMTExprRef MathSATSolver::mkFPToFPImpl(const SMTExprRef &From,
                                       const SMTSortRef &To,
                                       const SMTExprRef &R) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPtoFP, &Context, To,
      msat_make_fp_cast(Context, To->getFPExponentWidth(),
                        To->getFPSignificandWidth(), toMathSATTerm(R),
                        toMathSATTerm(From)));
}

SMTExprRef MathSATSolver::mkSBVToFPImpl(const SMTExprRef &From,
                                        const SMTSortRef &To,
                                        const SMTExprRef &R) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::SBVtoFP, &Context, To,
      msat_make_fp_from_sbv(Context, To->getFPExponentWidth(),
                            To->getFPSignificandWidth(), toMathSATTerm(R),
                            toMathSATTerm(From)));
}

SMTExprRef MathSATSolver::mkUBVToFPImpl(const SMTExprRef &From,
                                        const SMTSortRef &To,
                                        const SMTExprRef &R) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::UBVtoFP, &Context, To,
      msat_make_fp_from_ubv(Context, To->getFPExponentWidth(),
                            To->getFPSignificandWidth(), toMathSATTerm(R),
                            toMathSATTerm(From)));
}

SMTExprRef MathSATSolver::mkFPToSBVImpl(const SMTExprRef &From,
                                        unsigned ToWidth) {
  // Conversion from float to integers always truncate, so we assume
  // the round mode to be toward zero
  const SMTExprRef &roundingMode = mkRM(RM::ROUND_TO_ZERO, FPEncoding::Native);
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPtoSBV, &Context, mkBVSort(ToWidth),
      msat_make_fp_to_bv(Context, ToWidth, toMathSATTerm(roundingMode),
                         toMathSATTerm(From)));
}

SMTExprRef MathSATSolver::mkFPToUBVImpl(const SMTExprRef &From,
                                        unsigned ToWidth) {
  // Conversion from float to integers always truncate, so we assume
  // the round mode to be toward zero
  const SMTExprRef &roundingMode = mkRM(RM::ROUND_TO_ZERO, FPEncoding::Native);
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPtoUBV, &Context, mkBVSort(ToWidth),
      msat_make_fp_to_ubv(Context, ToWidth, toMathSATTerm(roundingMode),
                          toMathSATTerm(From)));
}

SMTExprRef MathSATSolver::mkFPToIntegralImpl(const SMTExprRef &From,
                                             const SMTExprRef &R) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPtoIntegral, &Context, From->Sort,
      msat_make_fp_round_to_int(Context, toMathSATTerm(R),
                                toMathSATTerm(From)));
}

SMTResult<RM> MathSATSolver::getRMImpl(const SMTExprRef &Exp) {
  if (Exp->Sort->isBVRMSort())
    return SMTSolverImpl::getRMImpl(Exp);

  // MathSAT cannot evaluate a term that was not part of the solved
  // formula, so the equality-comparison route the common layer uses
  // crashes here. Read the model value and test it with the native
  // predicates instead. There is no round-to-away predicate because
  // MathSAT has no such term (see nativeRoundToAwaySupport).
  const msat_term Value = msat_get_model_value(Context, toMathSATTerm(Exp));
  if (MSAT_ERROR_TERM(Value))
    return SMTError{SMTErrorCode::InvalidModelValue, SMTBackendKind::MathSAT,
                    "Failed to get rounding-mode model value from MathSAT"};
  if (msat_term_is_fp_roundingmode_nearest_even(Context, Value))
    return RM::ROUND_TO_EVEN;
  if (msat_term_is_fp_roundingmode_plus_inf(Context, Value))
    return RM::ROUND_TO_PLUS_INF;
  if (msat_term_is_fp_roundingmode_minus_inf(Context, Value))
    return RM::ROUND_TO_MINUS_INF;
  if (msat_term_is_fp_roundingmode_zero(Context, Value))
    return RM::ROUND_TO_ZERO;
  return SMTError{SMTErrorCode::InvalidModelValue, SMTBackendKind::MathSAT,
                  "Rounding-mode model value matched none of the four modes "
                  "MathSAT represents"};
}

// Reads a model value, reporting rather than handing back an error term.
// MathSAT answers one for anything it cannot evaluate, and every consumer
// below would otherwise pass it to a predicate or converter that segfaults.
static SMTResult<msat_term> modelValueOf(msat_env Context,
                                         const SMTExprRef &Exp) {
  const msat_term Value = msat_get_model_value(Context, toMathSATTerm(Exp));
  if (MSAT_ERROR_TERM(Value))
    return SMTError{SMTErrorCode::InvalidModelValue, SMTBackendKind::MathSAT,
                    "Failed to get a model value from MathSAT"};
  return Value;
}

SMTResult<bool> MathSATSolver::getBoolImpl(const SMTExprRef &Exp) {
  // A false rounding-mode equality is one of the values MathSAT answers with
  // an error term, and the predicates below segfault on one.
  SMTResult<msat_term> RawValue = modelValueOf(Context, Exp);
  if (!RawValue)
    return RawValue.error();
  const SMTExprRef &Value = makeExprRef<MathSATExpr>(
      SMTExprKind::BoolConst, &Context, mkBoolSort(), RawValue.value());

  if (msat_term_is_true(Context, toMathSATTerm(Value)))
    return true;

  if (msat_term_is_false(Context, toMathSATTerm(Value)))
    return false;

  return SMTError{SMTErrorCode::InvalidModelValue, SMTBackendKind::MathSAT,
                  "Bool model value is neither true nor false"};
}

static inline std::string getGMPVal(const SMTExprRef &t) {
  // GMP rational value object.
  mpq_t val;
  mpq_init(val);
  msat_term_to_number(*toSolverExpr<MathSATExpr>(*t).Context, toMathSATTerm(t),
                      val);

  char *raw_bv = mpq_get_str(nullptr, 2, val);
  std::string bv = raw_bv;
  void (*gmp_free)(void *, std::size_t);
  mp_get_memory_functions(nullptr, nullptr, &gmp_free);
  gmp_free(raw_bv, bv.size() + 2);
  mpq_clear(val);
  return bv;
}

static inline void getMathSATModelRational(const SMTExprRef &t, mpq_t val) {
  msat_term_to_number(*toSolverExpr<MathSATExpr>(*t).Context, toMathSATTerm(t),
                      val);
}

SMTResult<std::string> MathSATSolver::getBVInBinImpl(const SMTExprRef &Exp) {
  SMTResult<msat_term> Value = modelValueOf(Context, Exp);
  if (!Value)
    return Value.error();
  const SMTExprRef &t = makeExprRef<MathSATExpr>(Exp->getKind(), &Context,
                                                 Exp->Sort, Value.value());
  return getGMPVal(t);
}

SMTResult<std::string> MathSATSolver::getIntImpl(const SMTExprRef &Exp) {
  if (Exp->isRealSort()) {
    SMTResult<std::pair<std::string, std::string>> result =
        getRationalImpl(Exp);
    if (!result)
      return result.error();
    if (result.value().second != "1")
      return SMTError{SMTErrorCode::InvalidModelValue, SMTBackendKind::MathSAT,
                      "Real model value is not integral"};
    return result.value().first;
  }

  mpq_t val;
  mpq_init(val);
  SMTResult<msat_term> Value = modelValueOf(Context, Exp);
  if (!Value) {
    mpq_clear(val);
    return Value.error();
  }
  const SMTExprRef &t = makeExprRef<MathSATExpr>(Exp->getKind(), &Context,
                                                 Exp->Sort, Value.value());
  getMathSATModelRational(t, val);
  if (mpz_cmp_ui(mpq_denref(val), 1) != 0) {
    mpq_clear(val);
    return SMTError{SMTErrorCode::InvalidModelValue, SMTBackendKind::MathSAT,
                    "Expected integer model value from MathSAT"};
  }
  char *raw_num = mpz_get_str(nullptr, 10, mpq_numref(val));
  std::string num = raw_num;
  void (*gmp_free)(void *, std::size_t);
  mp_get_memory_functions(nullptr, nullptr, &gmp_free);
  gmp_free(raw_num, num.size() + 1);
  mpq_clear(val);
  return num;
}

SMTResult<std::pair<std::string, std::string>>
MathSATSolver::getRationalImpl(const SMTExprRef &Exp) {
  mpq_t val;
  mpq_init(val);
  SMTResult<msat_term> Value = modelValueOf(Context, Exp);
  if (!Value) {
    mpq_clear(val);
    return Value.error();
  }
  const SMTExprRef &t = makeExprRef<MathSATExpr>(Exp->getKind(), &Context,
                                                 Exp->Sort, Value.value());
  getMathSATModelRational(t, val);
  char *raw_num = mpz_get_str(nullptr, 10, mpq_numref(val));
  char *raw_den = mpz_get_str(nullptr, 10, mpq_denref(val));
  std::string Num = raw_num;
  std::string Den = raw_den;
  void (*gmp_free)(void *, std::size_t);
  mp_get_memory_functions(nullptr, nullptr, &gmp_free);
  gmp_free(raw_num, Num.size() + 1);
  gmp_free(raw_den, Den.size() + 1);
  mpq_clear(val);
  return std::make_pair(Num, Den);
}

SMTResult<std::string> MathSATSolver::getFPInBinImpl(const SMTExprRef &Exp) {
  SMTResult<msat_term> Value = modelValueOf(Context, Exp);
  if (!Value)
    return Value.error();
  const SMTExprRef &t = makeExprRef<MathSATExpr>(Exp->getKind(), &Context,
                                                 Exp->Sort, Value.value());
  return getGMPVal(t);
}

SMTResult<SMTExprRef>
MathSATSolver::getArrayElementImpl(const SMTExprRef &Array,
                                   const SMTExprRef &Index) {
  const SMTExprRef &sel = mkArraySelect(Array, Index);
  SMTResult<msat_term> Value = modelValueOf(Context, sel);
  if (!Value)
    return Value.error();
  return makeExprRef<MathSATExpr>(sel->getKind(), &Context, sel->Sort,
                                  Value.value());
}

SMTResult<ArrayModel>
MathSATSolver::getArrayValuesImpl(const SMTExprRef &Array) {
  const SMTSortRef &IndexSort = Array->Sort->getIndexSort();
  const SMTSortRef &ElemSort = Array->Sort->getElementSort();
  const auto wrap = [&](msat_term Value, const SMTSortRef &Sort) {
    return makeExprRef<MathSATExpr>(valueKindForSort(Sort), &Context, Sort,
                                    Value);
  };
  // Bool-element arrays are stored as BV1 (mkArraySortImpl), so the model
  // write chain yields BV1 constants where a Bool value is expected;
  // recover the Bool literal the same way mkArraySelectImpl does.
  const auto wrapElem = [&](msat_term Value) {
    if (!ElemSort->isBoolSort())
      return wrap(Value, ElemSort);
    const SMTExprRef &one = mkBVFromDec(1, mkBVSort(1));
    return makeExprRef<MathSATExpr>(
        SMTExprKind::BoolConst, &Context, mkBoolSort(),
        msat_make_eq(Context, Value, toMathSATTerm(one)));
  };

  msat_term Val = msat_get_model_value(Context, toMathSATTerm(Array));
  if (MSAT_ERROR_TERM(Val))
    return SMTError{SMTErrorCode::BackendError, SMTBackendKind::MathSAT,
                    "MathSAT could not evaluate the array in the model"};
  ArrayModel Result;
  while (msat_term_is_array_write(Context, Val)) {
    Result.Entries.emplace_back(wrap(msat_term_get_arg(Val, 1), IndexSort),
                                wrapElem(msat_term_get_arg(Val, 2)));
    Val = msat_term_get_arg(Val, 0);
  }
  if (msat_term_is_array_const(Context, Val))
    Result.Base = wrapElem(msat_term_get_arg(Val, 0));
  return Result;
}

SMTExprRef MathSATSolver::mkBoolImpl(const bool Bool) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BoolConst, &Context, mkBoolSort(),
      Bool ? msat_make_true(Context) : msat_make_false(Context));
}

SMTExprRef MathSATSolver::mkIntImpl(int64_t v) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::IntConst, &Context, mkIntSort(),
      msat_make_number(Context, std::to_string(v).c_str()));
}

SMTExprRef MathSATSolver::mkIntImpl(const std::string &v) {
  return makeExprRef<MathSATExpr>(SMTExprKind::IntConst, &Context, mkIntSort(),
                                  msat_make_number(Context, v.c_str()));
}

SMTExprRef MathSATSolver::mkRealImpl(const std::string &v) {
  std::string repr = v;
  if (repr.find('/') == std::string::npos &&
      repr.find('.') == std::string::npos)
    repr.append("/1");
  return makeExprRef<MathSATExpr>(SMTExprKind::RealConst, &Context,
                                  mkRealSort(),
                                  msat_make_number(Context, repr.c_str()));
}

SMTExprRef MathSATSolver::mkRealImpl(int64_t v) {
  return mkRealImpl(std::to_string(v));
}

SMTExprRef MathSATSolver::mkRealImpl(int64_t num, int64_t den) {
  return mkRealImpl(std::to_string(num) + "/" + std::to_string(den));
}

SMTExprRef MathSATSolver::mkBVFromDecImpl(const int64_t Int,
                                          const SMTSortRef &Sort) {
  const unsigned Width = Sort->getWidth();
  // msat_make_bv_int_number takes a non-negative int that must fit the
  // width; everything else falls back to the binary-string path.
  if (Int >= 0 && Int <= std::numeric_limits<int>::max() &&
      (Width >= 63 || static_cast<uint64_t>(Int) < (uint64_t{1} << Width)))
    return makeExprRef<MathSATExpr>(
        SMTExprKind::BVConst, &Context, Sort,
        msat_make_bv_int_number(Context, static_cast<int>(Int), Width));
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVConst, &Context, Sort,
      msat_make_bv_number(Context, toTwosComplementBin(Int, Width).c_str(),
                          Width, 2));
}

SMTExprRef MathSATSolver::mkBVFromBinImpl(const std::string &Int,
                                          const SMTSortRef &Sort) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVConst, &Context, Sort,
      msat_make_bv_number(Context, Int.c_str(), Sort->getWidth(), 2));
}

SMTExprRef MathSATSolver::mkSymbolImpl(const std::string &Name,
                                       const SMTSortRef &Sort) {
  msat_decl d = msat_declare_function(Context, Name.c_str(),
                                      toSolverSort<MathSATSort>(*Sort).Sort);
  assert(!checkExprError(Context, d) &&
         "Invalid function symbol declaration sort");
  if (Sort->isFunctionSort())
    return makeExprRef<MathSATExpr>(SMTExprKind::Symbol, &Context, Sort, d);
  return makeExprRef<MathSATExpr>(SMTExprKind::Symbol, &Context, Sort,
                                  msat_make_constant(Context, d));
}

SMTExprRef MathSATSolver::mkFPFromBinImpl(const std::string &FP,
                                          unsigned EWidth) {
  const SMTExprRef &bv = mkBVFromBin(FP, FP.length());
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPConst, &Context,
      mkFPSort(EWidth, FP.length() - EWidth - 1, FPEncoding::Native),
      msat_make_fp_from_ieeebv(Context, EWidth, FP.length() - EWidth - 1,
                               toMathSATTerm(bv)));
}

SMTExprRef MathSATSolver::mkRMImpl(const RM &R) {
  msat_term e;
  switch (R) {
  default:
    fatalError("Unsupported floating-point semantics.");
  case RM::ROUND_TO_EVEN:
    e = msat_make_fp_roundingmode_nearest_even(Context);
    break;
  case RM::ROUND_TO_AWAY:
    fatalError("MathSAT has no native round-to-away rounding mode; check "
               "supports(SolverFeature::NativeRoundToAway) first, or build "
               "the mode with FPEncoding::BV");
  case RM::ROUND_TO_PLUS_INF:
    e = msat_make_fp_roundingmode_plus_inf(Context);
    break;
  case RM::ROUND_TO_MINUS_INF:
    e = msat_make_fp_roundingmode_minus_inf(Context);
    break;
  case RM::ROUND_TO_ZERO:
    e = msat_make_fp_roundingmode_zero(Context);
    break;
  }
  return makeExprRef<MathSATExpr>(SMTExprKind::RMConst, &Context,
                                  mkRMSort(FPEncoding::Native), e);
}

SMTExprRef MathSATSolver::mkNaNImpl(const bool Sgn, const unsigned ExpWidth,
                                    const unsigned SigWidth) {
  const SMTSortRef &sort = mkFPSort(ExpWidth, SigWidth - 1, FPEncoding::Native);
  const SMTExprRef &theNaN = makeExprRef<MathSATExpr>(
      SMTExprKind::FPConst, &Context, sort,
      msat_make_fp_nan(Context, ExpWidth, SigWidth - 1));

  return Sgn ? mkFPNeg(theNaN) : theNaN;
}

SMTExprRef MathSATSolver::mkInfImpl(const bool Sgn, const unsigned ExpWidth,
                                    const unsigned SigWidth) {
  const SMTSortRef &sort = mkFPSort(ExpWidth, SigWidth - 1, FPEncoding::Native);
  return makeExprRef<MathSATExpr>(
      SMTExprKind::FPConst, &Context, sort,
      Sgn ? msat_make_fp_minus_inf(Context, ExpWidth, SigWidth - 1)
          : msat_make_fp_plus_inf(Context, ExpWidth, SigWidth - 1));
}

SMTExprRef MathSATSolver::mkBVToIEEEFPImpl(const SMTExprRef &Exp,
                                           const SMTSortRef &To) {
  return makeExprRef<MathSATExpr>(
      SMTExprKind::BVToIEEEFP, &Context, To,
      msat_make_fp_from_ieeebv(Context, To->getFPExponentWidth(),
                               To->getFPSignificandWidth(),
                               toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::bvfpView(const SMTExprRef &Exp) {
  const SMTSortRef &to =
      mkFPSort(Exp->Sort->getFPExponentWidth(),
               Exp->Sort->getFPSignificandWidth(), FPEncoding::BV);
  return makeExprRef<MathSATExpr>(
      SMTExprKind::IEEEFPToBV, &Context, to,
      msat_make_fp_as_ieeebv(Context, toMathSATTerm(Exp)));
}

SMTExprRef MathSATSolver::mkIEEEFPToBVImpl(const SMTExprRef &Exp) {
  // Plain BV, not BVFP: msat_make_fp_as_ieeebv already returns a
  // bit-vector term, and a BVFP-sorted wrapper leaks into caller sort
  // comparisons (a float→int bitcast would carry a BVFP sort where the
  // caller's type says BV).
  return rewrapExprImpl(*bvfpView(Exp), mkBVSort(Exp->getWidth()),
                        SMTExprKind::IEEEFPToBV);
}

SMTExprRef MathSATSolver::mkArrayConstImpl(const SMTSortRef &IndexSort,
                                           const SMTExprRef &InitValue) {
  const SMTSortRef &sort = mkArraySort(IndexSort, InitValue->Sort);
  msat_term backend_init = toMathSATTerm(InitValue);
  if (InitValue->isBoolSort()) {
    const SMTExprRef &zero = mkBVFromDec(0, mkBVSort(1));
    const SMTExprRef &one = mkBVFromDec(1, mkBVSort(1));
    backend_init = msat_make_term_ite(Context, toMathSATTerm(InitValue),
                                      toMathSATTerm(one), toMathSATTerm(zero));
  }
  return makeExprRef<MathSATExpr>(
      SMTExprKind::ArrayConst, &Context, sort,
      msat_make_array_const(Context, toSolverSort<MathSATSort>(*sort).Sort,
                            backend_init));
}

void MathSATSolver::armCheckDeadline() {
  CheckDeadline = TimeoutMs == 0 ? std::chrono::steady_clock::time_point{}
                                 : std::chrono::steady_clock::now() +
                                       std::chrono::milliseconds(TimeoutMs);
}

CheckResult MathSATSolver::checkImpl() {
  armCheckDeadline();
  msat_result res = msat_solve(Context);
  if (res == MSAT_SAT)
    return CheckResult::SAT;

  if (res == MSAT_UNSAT)
    return CheckResult::UNSAT;

  return CheckResult::UNKNOWN;
}

// The termination test is always registered; arming the deadline per
// check (above) is all that is needed.
bool MathSATSolver::setTimeoutImpl(uint64_t) { return true; }

CheckResult MathSATSolver::checkSatAssumingImpl(
    const std::vector<SMTExprRef> &Assumptions) {
  // msat_solve_with_assumptions rejects anything but (negated) Boolean
  // constants, so activate each assumption through a fresh literal:
  // assert (=> lit assumption), then assume the literal. Equisatisfiable
  // with assuming the term directly, and the core maps back through the
  // literals. The implications stay asserted at the current backtrack
  // level after the call; with the literals otherwise unconstrained they
  // are vacuously satisfiable, so later checks are unaffected.
  LastAssumptionLits.clear();
  std::vector<msat_term> lits;
  lits.reserve(Assumptions.size());
  for (const SMTExprRef &Assumption : Assumptions) {
    const SMTExprRef Lit = mkSymbolUnchecked(
        "__CAMADA_assume_" + std::to_string(NextAssumeId++), mkBoolSort());
    addConstraint(mkImplies(Lit, Assumption));
    lits.push_back(toMathSATTerm(Lit));
    LastAssumptionLits.emplace_back(msat_term_id(lits.back()), Assumption);
  }

  armCheckDeadline();
  msat_result res =
      msat_solve_with_assumptions(Context, lits.data(), lits.size());
  if (res == MSAT_SAT)
    return CheckResult::SAT;

  if (res == MSAT_UNSAT)
    return CheckResult::UNSAT;

  return CheckResult::UNKNOWN;
}

SMTResult<std::vector<SMTExprRef>> MathSATSolver::getUnsatAssumptionsImpl() {
  size_t size = 0;
  msat_term *core = msat_get_unsat_assumptions(Context, &size);
  if (!core)
    return SMTError{SMTErrorCode::BackendError, SMTBackendKind::MathSAT,
                    "MathSAT could not retrieve the unsat assumptions"};
  std::vector<SMTExprRef> Result;
  for (size_t i = 0; i < size; ++i)
    for (const auto &[LitId, Assumption] : LastAssumptionLits)
      if (msat_term_id(core[i]) == LitId) {
        Result.push_back(Assumption);
        break;
      }
  msat_free(core);
  return Result;
}

void MathSATSolver::resetImpl() {
  LastAssumptionLits.clear();
  destroyContext();
  initializeContext();
}

void MathSATSolver::pushImpl(unsigned nscopes) {
  for (unsigned i = 0; i < nscopes; ++i)
    mathsatCheckError(msat_push_backtrack_point(Context),
                      "Could not push MathSAT context");
}

void MathSATSolver::popImpl(unsigned nscopes) {
  for (unsigned i = 0; i < nscopes; ++i)
    mathsatCheckError(msat_pop_backtrack_point(Context),
                      "Could not pop MathSAT context");
}

std::string MathSATSolver::getSolverNameAndVersion() const {
  char *tmp = msat_get_version();
  std::string ver = tmp;
  msat_free(tmp);
  return std::string("MathSAT v").append(ver);
}

void MathSATSolver::dumpImpl(std::string &Out) {
  Out.clear();
  size_t num_of_asserted;
  msat_term *asserted_formulas =
      msat_get_asserted_formulas(Context, &num_of_asserted);

  for (unsigned i = 0; i < num_of_asserted; i++) {
    char *tmp = msat_to_smtlib2(Context, asserted_formulas[i]);
    Out += tmp;
    Out += "\n";
    msat_free(tmp);
  }
  msat_free(asserted_formulas);
  // msat_to_smtlib2 emits each assertion with its own declarations, so the
  // script is self-contained; it just never asks the solver anything.
  Out += "(check-sat)\n";
}

void MathSATSolver::dumpModelImpl(std::string &Out) {
  Out.clear();
  // we use a model iterator to retrieve the model values for all the
  // variables, and the necessary function instantiations
  msat_model model = msat_get_model(Context);
  assert(!checkExprError(Context, model) && "Error when getting MathSAT model");
  msat_model_iterator iter = msat_model_create_iterator(model);
  assert(!checkExprError(Context, iter) && "Error when getting model iterator");

  while (msat_model_iterator_has_next(iter)) {
    msat_term t, v;
    char *s;
    msat_model_iterator_next(iter, &t, &v);
    s = checkMathSATString(msat_term_repr(t),
                           "Error when getting variable from model");
    Out += s;
    Out += " = ";
    msat_free(s);
    s = checkMathSATString(msat_term_repr(v),
                           "Error when getting variable value from model");
    Out += s;
    Out += "\n";
    msat_free(s);
  }
  msat_destroy_model_iterator(iter);
  msat_destroy_model(model);
}

} // namespace camada

#endif
