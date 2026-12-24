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

#ifndef CAMADAIMPL_H_
#define CAMADAIMPL_H_

#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "../camada.h"
#include "../camadaarena.h"
#include "../camadacache.h"
#include "../camadaexpr.h"
#include "../camadasort.h"

namespace camada {

// Model-walk scratch state for the Ackermann array encoding; defined in
// camadaarray.cpp.
struct AckClassWalk;

// Renders Value as a Width-bit two's-complement bit-string. Only the
// backends need it -- each one hands its own API a binary literal -- so it
// lives here rather than in camadaerrors.h, where it was reachable by every
// translation unit that wanted fatalErrorIf.
static inline std::string toTwosComplementBin(int64_t Value, unsigned Width) {
  const uint64_t RawBits = static_cast<uint64_t>(Value);
  // Sign-fill, then overwrite the low min(Width, 64) bits: one allocation
  // instead of the bitset-to_string/substr/insert sequence.
  std::string Bits(Width, Value < 0 ? '1' : '0');
  const unsigned Low = Width < 64 ? Width : 64;
  for (unsigned I = 0; I < Low; ++I)
    Bits[Width - 1 - I] = ((RawBits >> I) & 1) != 0 ? '1' : '0';
  return Bits;
}

// Appends " " plus Child's dump() without its trailing newline, so the
// parts of a composite dump share one line.
template <typename T> void appendDumped(std::string &Out, const T &Child) {
  std::string ChildOut;
  Child.dump(ChildOut);
  if (!ChildOut.empty() && ChildOut.back() == '\n')
    ChildOut.pop_back();
  Out += " " + ChildOut;
}

class SMTSolverImpl : public SMTSolver {
public:
  /// Initialises the options the common layer itself consumes, so each
  /// backend does not re-derive them. Backends still read the fields they
  /// act on directly from their own SolverConfig argument -- Logic and
  /// OneShotModelAckTimeoutMs mean nothing here, and holding the whole
  /// struct would surface them on backends that cannot use them.
  ///
  /// There is deliberately no default constructor: a backend that forgot to
  /// forward its config would silently get ArrayEncoding::Native, so the
  /// compiler is made to ask for it.
  SMTSolverImpl(const SolverConfig &Config, SMTBackendKind Kind)
      : Config(Config), Kind(Kind) {}
  /// Backend destructors MUST call invalidateGeneratedObjects() before
  /// releasing backend resources (contexts, term managers, etc.). The arena
  /// destructors run during base-class teardown, after derived members are
  /// already gone, so any expression or sort still held by the arena would
  /// destruct against a dead backend. The check below catches a missed call
  /// before it becomes a use-after-free.
  virtual ~SMTSolverImpl() override {
    fatalErrorIf(
        !SortArena.empty() || !ExprArena.empty(),
        "Derived solver destructor must call invalidateGeneratedObjects() "
        "before releasing backend resources");
    // Bump generation so outstanding handles become invalid before the
    // arenas destroy the underlying objects.
    HandleState->bumpGeneration();
  }

public:
  /// Allocates an SMTExpr-derived object in the per-solver arena. Used by
  /// every backend's *Impl methods and by camadatuple.cpp to construct
  /// CamadaTupleExpr nodes. The first ctor argument of `SolverExpr` (and
  /// of CamadaTupleExpr) is `SMTExprKind` so it is forwarded explicitly
  /// rather than tucked inside ArgsV.
  template <typename SolverExpr, typename... Args>
  SMTExprRef makeExprRef(SMTExprKind Kind, Args &&...ArgsV) {
    auto *Exp =
        ExprArena.create<SolverExpr>(Kind, std::forward<Args>(ArgsV)...);
    assert(Exp->Sort->isWidthValidated());
    return SMTExprRef(Exp, HandleState, HandleState->Generation);
  }

  /// Allocates an SMTSort-derived object in the per-solver arena. Same
  /// shape as makeExprRef but takes the sort by value (each backend's
  /// SolverSort is cheap to construct in place at the call site).
  template <typename SolverSort> SMTSortRef makeSortRef(SolverSort Sort) {
    auto *OwnedSort = SortArena.create<SolverSort>(std::move(Sort));
    assert(OwnedSort->validateSortWidth());
    OwnedSort->markWidthValidated();
    return SMTSortRef(OwnedSort, HandleState, HandleState->Generation);
  }

  /// mkSymbol variant that bypasses the user-name validation. Used by
  /// internal lowerings (Camada tuple field decomposition, STP array
  /// extensionality, FP-to-BV shadowing) that mint symbols with the
  /// reserved __CAMADA_ prefix.
  SMTExprRef mkSymbolUnchecked(const std::string &Name, const SMTSortRef &Sort);

  /// The sorts lazyIndexModelBits can canonicalize, which the lazy
  /// constant array and Ackermann model queries compare indexes by. An
  /// index outside this set is a capability gap to report, not a failure
  /// to diagnose.
  static bool lazyCanEvaluateIndexSort(const SMTSortRef &Sort) {
    return Sort->isBoolSort() || Sort->isBVSort() || Sort->isIntSort() ||
           Sort->isRealSort();
  }
  static SMTError ackUnsupportedIndexSort(SMTBackendKind Backend) {
    return unsupportedError(
        Backend, "The Ackermann array encoding can only evaluate bool-, "
                 "bitvector-, Int- and Real-sorted indexes against a model");
  }
  static SMTError lazyUnsupportedIndexSort(SMTBackendKind Backend) {
    return unsupportedError(
        Backend, "Lazily lowered constant arrays can only evaluate bool-, "
                 "bitvector-, Int- and Real-sorted indexes against a model");
  }

  /// Model value of a bool/BV/Int/Real expression after a SAT check, used to
  /// compare index terms by model value. Empty string when the sort is
  /// unsupported or the model query fails. Callers that revisit the same
  /// index term pays a single backend query: the result is memoized for
  /// the lifetime of the current model.
  /// Public because the Camada tuple lowering is a free function.
  std::string lazyIndexModelBits(const SMTExprRef &Exp);

  /// The backend this solver drives. Public, like unsupportedError, for the
  /// Camada tuple lowering.
  SMTBackendKind backendKind() const { return Kind; }

  /// An UnsupportedOperation error from \p Backend saying \p Msg.
  static SMTError unsupportedError(SMTBackendKind Backend, const char *Msg) {
    return SMTError{SMTErrorCode::UnsupportedOperation, Backend, Msg};
  }

private:
  /// Memo for lazyIndexModelBits, valid for the lifetime of one model and
  /// cleared with it. Every caller resolves the same index terms repeatedly
  /// -- the array-model walks do so inside nested loops -- and each miss is
  /// a live backend query.
  std::unordered_map<const SMTExpr *, std::string> IndexBitsMemo;
  std::string lazyIndexModelBitsUncached(const SMTExprRef &Exp);
  /// Drops the memo and its bucket array. This sits on addConstraint's path
  /// via invalidateUnsatAssumptions, so it must be free when no model has
  /// been read: unordered_map::clear() is O(bucket_count), not O(size), and
  /// keeps the buckets, so a single large array-model read would otherwise
  /// tax every later addConstraint forever (measured: 55us per call once
  /// the map has held 100k entries, and it never shrinks).
  void dropIndexBitsMemo() {
    if (!IndexBitsMemo.empty())
      std::unordered_map<const SMTExpr *, std::string>().swap(IndexBitsMemo);
  }

  /// Drops every cache whose contents are only valid for one model. Called
  /// from invalidateUnsatAssumptions and again from finishCheck, because
  /// checkSatAssuming reaches the latter without the former and the
  /// backends implementing checkSatAssumingImpl natively never push/pop.
  void dropPerModelCaches() {
    dropIndexBitsMemo();
    if (!AckModelDefaults.empty())
      AckModelDefaults.clear();
  }

protected:
  void invalidateGeneratedObjects();
  void clearSortCaches();
  void clearExprCaches();
  void initializeCommonSingletons();

  ObjectArena SortArena;
  ObjectArena ExprArena;
  std::array<SMTExprRef, 2> CachedBoolExprs;
  std::array<SMTExprRef, 5> CachedRMBVExprs;
  // Indexed by width. Fixed size so a slot never moves while a literal is
  // being built, and an arbitrary width cannot grow it.
  static constexpr unsigned MaxCachedSmallBVWidth = 256;
  std::array<std::array<SMTExprRef, MaxCachedSmallBVWidth + 1>, 3>
      CachedSmallBVExprs;
  SMTSortRef CachedBoolSort;
  SMTSortRef CachedIntSort;
  SMTSortRef CachedRealSort;
  std::array<SMTSortRef, 2> CachedRMSorts;
  // Every symbol by name, one entry per sort it was made with. One map, so a
  // lookup and the "first sort owns the name" check (see mkSymbol) share a
  // single hash of the name.
  std::unordered_map<std::string, std::vector<SymbolCacheEntry>>
      SymbolExprCache;
  unsigned SymbolAliasCounter = 0;
  std::unordered_map<FPSpecialExprCacheKey, SMTExprRef,
                     FPSpecialExprCacheKeyHash>
      FPSpecialExprCache;
  std::unordered_map<FPConstExprCacheKey, SMTExprRef, FPConstExprCacheKeyHash>
      FPConstExprCache;
  std::unordered_map<unsigned, SMTSortRef> BVSortCache;
  std::array<std::unordered_map<FPSortCacheKey, SMTSortRef, FPSortCacheKeyHash>,
             2>
      FPSortCaches;
  std::unordered_map<FXPSortCacheKey, SMTSortRef, FXPSortCacheKeyHash>
      FXPSortCache;
  std::unordered_map<ArraySortCacheKey, SMTSortRef, ArraySortCacheKeyHash>
      ArraySortCache;
  std::unordered_map<SmallFunctionSortCacheKey, SMTSortRef,
                     SmallFunctionSortCacheKeyHash>
      SmallFunctionSortCache;
  std::unordered_map<FunctionSortCacheKey, SMTSortRef, FunctionSortCacheKeyHash>
      FunctionSortCache;
  std::unordered_map<SmallTupleSortCacheKey, SMTSortRef,
                     SmallTupleSortCacheKeyHash>
      SmallTupleSortCache;
  std::unordered_map<TupleSortCacheKey, SMTSortRef, TupleSortCacheKeyHash>
      TupleSortCache;

  // --- Lazy constant-array lowering ---
  // A lazy constant array is an ordinary backend array symbol whose
  // "every element equals Init" semantics live here, not in the backend:
  // the default axiom is instantiated as a ground constraint
  // `select(Root, i) = Init` at every index term the formula observes.
  // Derivations through store/ite are tracked so selects on derived arrays
  // reach their roots, and so model queries can resolve untouched indexes
  // to the default (the solver's model is unconstrained there).
  struct LazyConstArrayRoot {
    SMTExprRef Root;
    SMTExprRef Init;
  };
  struct LazyArrayStoreStep {
    const SMTExpr *Parent;
    SMTExprRef Index;
    SMTExprRef Value;
  };
  struct LazyArrayIteStep {
    SMTExprRef Cond;
    const SMTExpr *TrueArr;
    const SMTExpr *FalseArr;
  };
  std::unordered_map<const SMTExpr *, LazyConstArrayRoot> LazyConstArrayRoots;
  std::unordered_map<const SMTSort *, std::vector<const SMTExpr *>>
      LazyRootsByIndexSort;
  std::unordered_map<const SMTExpr *, std::vector<const SMTExpr *>>
      LazyConstArrayReach;
  std::unordered_map<const SMTExpr *, LazyArrayStoreStep> LazyArrayStores;
  std::unordered_map<const SMTExpr *, LazyArrayIteStep> LazyArrayItes;
  /// Follows the store/ite derivation chain of a lazily lowered array under
  /// the current model. \p Visit(Step, IndexBits) runs for each store; a
  /// non-null result stops the walk and becomes the answer. Otherwise the
  /// answer is the initializer of the const-array root reached. Errors when
  /// an index or ite condition cannot be evaluated or the chain leaves the
  /// tracked terms.
  SMTResult<SMTExprRef>
  walkLazyChain(const SMTExpr *Cur,
                const std::function<SMTExprRef(const LazyArrayStoreStep &,
                                               const std::string &)> &Visit);
  // Memo of instantiated (root, index term) pairs. Default axioms and
  // extensionality lemmas are scope-independent facts, so instead of
  // forgetting them when a push scope pops, pop() re-asserts the journaled
  // constraints at the outer level (see LazyConstraintLevels).
  std::unordered_set<std::pair<const SMTExpr *, const SMTExpr *>, PairKeyHash>
      LazyTouched;
  std::vector<std::vector<SMTExprRef>> LazyConstraintLevels{1};
  uint64_t LazyConstArrayCounter = 0;
  // Every distinct index term ever selected or stored at, grouped by index
  // sort.
  // Lazy default axioms and encoded-equality congruence are instantiated
  // at EVERY observed index of the matching sort — not just indexes seen
  // on the syntactic array operands — because reads can reach an array
  // through store/ite-derived terms and through terms built before an
  // equality existed. Sort-global instantiation is a superset of any
  // equivalence-class walk, so it is unconditionally sound, and complete
  // for quantifier-free formulas (only finitely many index terms exist).
  std::unordered_map<const SMTSort *, std::vector<SMTExprRef>>
      ObservedIndexesBySort;
  std::unordered_set<const SMTExpr *> ObservedIndexSeen;
  void observeArrayIndex(const SMTExprRef &Index);
  // Observed indexes alone are not complete once a constant array is in
  // play: two arrays can agree at every observed index and still differ at
  // all the others, where a constant array holds its default but nothing
  // says so. Each index sort with a lazy or Ackermann constant array gets
  // one outside index, kept distinct from every observed index, so
  // defaults and congruence also fire at a stand-in for all the others.
  std::unordered_map<const SMTSort *, SMTExprRef> OutsideIndexBySort;
  // Index sorts with an Ackermann constant array.
  std::unordered_set<const SMTSort *> AckConstIndexSorts;
  void ensureOutsideIndex(const SMTSortRef &IndexSort);
  void separateFromOutside(const SMTExprRef &Outside, const SMTExprRef &Index,
                           std::size_t K);
  /// True when Index's model value is that of an index the formula
  /// observes, other than the outside one.
  bool isObservedValue(const SMTExprRef &Index);
  // A native array disequality may pick its difference at an unobserved
  // index, where a lazy root is unconstrained, so every array equality at
  // an index sort with a lazy root gets an extensionality witness. Those
  // built before the sort's first lazy root wait here; each distinct
  // equality is handled once.
  struct NativeArrayEqual {
    SMTExprRef LHS;
    SMTExprRef RHS;
    SMTExprRef Eq;
  };
  std::unordered_map<const SMTSort *, std::vector<NativeArrayEqual>>
      UnwitnessedArrayEquals;
  std::unordered_set<const SMTExpr *> SeenArrayEquals;
  void witnessArrayEqual(const NativeArrayEqual &E);
  // True while a model query (getArrayElement) is evaluating: selects
  // built for evaluation must not instantiate default axioms or count as
  // formula observations — asserting after check() invalidates the
  // backend's model.
  bool InLazyModelQuery = false;

  /// True when the backend can express `((as const ...) v)` natively.
  /// Backends without it get constant arrays through mkLazyConstArray().
  virtual bool nativeConstArraySupport() const { return true; }

  /// True when the backend's native constant array can be built over this
  /// initializer. Most take any term; CVC5's takes only a value, so a symbol
  /// or a computed initializer needs the lazy lowering there. Consulted only
  /// when nativeConstArraySupport() is true.
  virtual bool nativeConstArrayAccepts(const SMTExprRef &InitValue) const {
    (void)InitValue;
    return true;
  }

  /// True when the backend decides array equality natively (extensional
  /// array theory). STP cannot: its only array predicate is select, so
  /// the common layer lowers array equality through mkEncodedArrayEqual()
  /// instead of mkEqualImpl().
  virtual bool nativeArrayExtensionality() const { return true; }

  // --- Encoded array equality (backends without native extensionality) ---
  // Each lowered equality is a fresh boolean EqVar tied to its arrays by:
  //   * the negative direction: EqVar \/ select(L,W) != select(R,W) for a
  //     fresh witness index W (a difference must be exhibitable), and
  //   * the positive direction: EqVar => select(L,i) = select(R,i) at
  //     every index i either array is observed at — replayed for past
  //     indexes and hooked into mkArraySelect/mkArrayStore for future
  //     ones. Store indexes count: a store constrains its array there,
  //     so congruence must fire there too.
  // Sound and complete for quantifier-free formulas: only finitely many
  // index terms are ever observed.
  struct ArrayEqualLink {
    SMTExprRef EqVar;
    SMTExprRef LHS;
    SMTExprRef RHS;
  };
  std::vector<ArrayEqualLink> ArrayEqualLinks;
  std::unordered_map<const SMTSort *, std::vector<std::size_t>>
      ArrayEqualLinksByIndexSort;
  std::unordered_set<std::pair<std::size_t, const SMTExpr *>, PairKeyHash>
      ArrayEqualCongruenceDone;
  uint64_t ArrayEqualCounter = 0;

  SMTExprRef mkEncodedArrayEqual(const SMTExprRef &LHS, const SMTExprRef &RHS);
  void assertArrayEqualCongruence(std::size_t LinkId, const SMTExprRef &Index);

  // --- Ackermann array encoding (opt-in, see ArrayEncoding) ---
  // Array terms are Camada-owned nodes with no backend representation
  // (see camadaarray.cpp); selects on symbol roots become fresh element
  // variables ("reads") tied by pairwise congruence axioms, so the theory
  // of arrays never reaches the backend. Array equality reuses the
  // encoded-equality machinery above; the congruence axioms are journaled
  // in LazyConstraintLevels like every other scope-independent fact.
  // Sound and complete for quantifier-free formulas only; the mode also
  // forces the Camada tuple encoding (native tuples cannot hold a
  // no-backend-term array member).
  struct AckArrayRead {
    SMTExprRef Index;
    SMTExprRef Value;
    // BV-constant index with bits known at build time (see
    // AckBVConstBits): canonicalized by value so equal constants share a
    // read and distinct constants skip the congruence axiom.
    bool IndexIsConst;
    std::string ConstBits;
  };
  struct AckArrayRootState {
    // Ordered: each new read emits congruence against all prior ones, so
    // every unordered pair is related exactly once.
    std::vector<AckArrayRead> Reads;
    std::unordered_map<const SMTExpr *, std::size_t> ReadsByIndex;
    std::unordered_map<std::string, std::size_t> ReadsByConstBits;
  };
  std::unordered_map<const SMTExpr *, AckArrayRootState> AckArrayRoots;
  // Lowered selects memoized per (chain node, index). Store/ite chains
  // share their bases by construction, so repeated selects — from user
  // code or the array-equality congruence machinery — reuse one lowered
  // term instead of rebuilding an ite cascade per call. Same key split
  // as AckArrayRootState: BV-constant indexes by value, everything else
  // by object identity. Terms outlive push/pop, so entries never need
  // scope invalidation.
  struct AckSelectMemoState {
    std::unordered_map<const SMTExpr *, SMTExprRef> ByIndex;
    std::unordered_map<std::string, SMTExprRef> ByConstBits;
  };
  std::unordered_map<const SMTExpr *, AckSelectMemoState> AckSelectMemo;
  // Bits of BV constants built through mkBVFromBin/mkBVFromDec, tracked
  // only in Ackermann mode (general expressions are not hash-consed, so
  // the value is otherwise unrecoverable at build time).
  std::unordered_map<const SMTExpr *, std::string> AckBVConstBits;
  uint64_t AckArrayCounter = 0;
  // Default values handed out for unconstrained (root, index value) model
  // queries, so repeated queries agree; cleared with the model (see
  // invalidateUnsatAssumptions).
  std::map<std::pair<const SMTExpr *, std::string>, SMTExprRef>
      AckModelDefaults;

  SMTSortRef mkAckArraySort(const SMTSortRef &IndexSort,
                            const SMTSortRef &ElemSort);
  SMTExprRef mkAckArraySymbol(const std::string &Name, const SMTSortRef &Sort);
  SMTExprRef mkAckArraySelect(const SMTExprRef &Array, const SMTExprRef &Index);
  SMTExprRef mkAckRootRead(const SMTExprRef &Array, const SMTExprRef &Index);
  SMTExprRef mkAckArrayStore(const SMTExprRef &Array, const SMTExprRef &Index,
                             const SMTExprRef &Element);
  SMTExprRef mkAckArrayIte(const SMTExprRef &Cond, const SMTExprRef &T,
                           const SMTExprRef &F);
  SMTExprRef mkAckArrayConst(const SMTSortRef &IndexSort,
                             const SMTExprRef &InitValue);
  bool ackWalkChain(const SMTExpr *Node, const std::string &QueryBits,
                    AckClassWalk &Walk);
  void ackClassValue(const SMTExprRef &Array, const std::string &QueryBits,
                     AckClassWalk &Walk);
  SMTExprRef ackDefaultElementValue(const SMTSortRef &Sort);
  SMTResult<SMTExprRef> resolveAckArrayElement(const SMTExprRef &Array,
                                               const SMTExprRef &Index);
  SMTResult<ArrayModel> ackArrayModel(const SMTExprRef &Array);
  void noteAckBVConstBits(const SMTExprRef &Exp, const std::string &Bits);
  void noteAckBVConstBits(const SMTExprRef &Exp, int64_t Value);

  // --- IEEE bit-pattern shadow for mkIEEEFPToBV ---
  // fp.to_ieee_bv is underspecified at NaN: the FP sort has one NaN value
  // while the encoding has millions of NaN patterns, so no function out
  // of the sort can recover which pattern produced a NaN, and a backend
  // may answer with any of them. That is unsound for callers that need
  // bit-exact fp<->bv round-trips (byte-level memory models). Where
  // camada can PROVE the bits — the FP term was built by mkBVToIEEEFP or
  // mkFPFromBin, or a top-level asserted equality ties it to such a term
  // — mkIEEEFPToBV returns the original bits instead of asking the
  // backend. This is a term-level rewrite, not a constraint: nothing is
  // asserted, so it composes with push/pop and every backend uniformly.
  //
  // Provenance entries (terms camada itself built from bits) are
  // scope-independent identity facts. Entries derived from asserted
  // equalities commit only at scope 0 (see commitShadowLink): inside a
  // scope the tying constraint would be retracted by pop(), and keeping
  // the bits without it could conjure contradictions out of thin air.
  std::unordered_map<const SMTExpr *, SMTExprRef> IEEEBVShadow;
  // mkEqual results pairing a native-FP term with a shadowed counterpart;
  // the shadow commits only if the equality is actually asserted
  // top-level (a negated or embedded equality proves nothing).
  struct PendingShadowLink {
    const SMTExpr *Target;
    SMTExprRef Bits;
  };
  std::unordered_map<const SMTExpr *, PendingShadowLink> PendingShadowLinks;
  // The asserted equalities behind committed shadows. renew() asserts them
  // on the new instance, since the terms already rewritten rely on them.
  std::vector<SMTExprRef> ShadowLinkFacts;
  void commitShadowLink(const SMTExprRef &Constraint);

  // --- IEEE bits function for backends without a native fp->bv ---
  // The old emulation minted a fresh constant per call, so two FP terms
  // asserted equal could report different bit patterns (the equality may
  // arrive before either side has shadow provenance, and to_fp is
  // many-to-one at NaN, so the inverse ties constrain nothing). Emulate
  // the FUNCTION instead: one uninterpreted function per FP sort, applied
  // to the term, tied per-term by `to_fp(fn(x)) == x`. Functional
  // congruence then makes value-equal terms agree by construction — the
  // same guarantee z3's native primitive has. The tie is a definitional,
  // scope-independent fact, journaled in LazyConstraintLevels so pop()
  // re-asserts it; applications are memoized per term.
  std::unordered_map<const SMTSort *, SMTExprRef> IEEEBVFnCache;
  std::unordered_map<const SMTExpr *, SMTExprRef> IEEEBVAppCache;
  SMTExprRef mkIEEEFPToBVViaUF(const SMTExprRef &Exp);

  /// Lower a constant array as a fresh backend array symbol whose
  /// "every element equals InitValue" semantics are enforced lazily: the
  /// default axiom is instantiated at each index term the formula observes
  /// (see the bookkeeping above). Reached through
  /// mkArrayConst(..., ConstArrayLowering::Lazy), which is how lowerings
  /// with no backend representation for the initializer (Camada tuple
  /// decomposition) should request it. The emitted constraints go through
  /// the public mkEqual/mkArraySelect, so such initializers compose with
  /// the other Camada lowerings.
  SMTExprRef mkLazyConstArray(const SMTSortRef &IndexSort,
                              const SMTExprRef &InitValue);

  std::vector<const SMTExpr *> lazyArrayRootsOf(const SMTExprRef &Exp) const;
  bool reachesLazyArray(const SMTExprRef &Exp) const;
  void instantiateLazyDefaultAt(const SMTExpr *RootKey,
                                const SMTExprRef &Index);
  SMTExprRef resolveLazyArrayElement(const SMTExprRef &Array,
                                     const SMTExprRef &Index);

  /// Wall-clock limit applied to each check, in milliseconds; 0 means no
  /// limit. Stored here so reset() can re-apply it after resetImpl()
  /// recreates backend state, and so backends that enforce the limit
  /// through per-check deadlines (termination callbacks, SIGALRM) can
  /// read the current value.
  uint64_t TimeoutMs = 0;

  /// Set by the backend's checkImpl when it answers UNKNOWN; cleared by
  /// any check that decides, so a stale reason cannot be read back.
  /// Why the last check answered UNKNOWN, and what the backend said about it.
  /// One value, so nothing that saves or clears it can leave the two apart.
  struct UnknownInfo {
    UnknownReason Reason = UnknownReason::NotApplicable;
    std::string Detail;
  };
  UnknownInfo LastUnknown;

  // --- Assumption-based solving ---
  // The assumptions of the most recent checkSatAssuming() call, kept so
  // backends can map the solver's native unsat core back to the caller's
  // SMTExprRefs. UnsatAssumptionsValid gates getUnsatAssumptions(): it is
  // set only when that call returned UNSAT and cleared by anything that
  // invalidates the solver's core — a plain check(), addConstraint(),
  // push(), pop(), or reset().
  std::vector<SMTExprRef> LastAssumptions;
  bool UnsatAssumptionsValid = false;
  void invalidateUnsatAssumptions();

  // --- Model availability ---
  // Gates every model getter. Set only by a check that answers SAT, and
  // cleared by anything that invalidates the model — addConstraint(),
  // push(), pop(), reset(), or a later check. Without this the getters
  // reach a backend that has no model to give: each one then aborts,
  // throws an uncaught exception, or (STP) fabricates a zero, all of
  // which contradict the documented "returns an SMTError" contract.
  bool ModelAvailable = false;
  /// Scope guard for an axiom Camada generates itself. Use it exactly when
  /// the axiom mentions no symbol the current model lacks: such an axiom is
  /// a consequence of the formula already asserted, so a model satisfying
  /// the formula satisfies it too. An axiom over freshly minted symbols
  /// (an extensionality witness, an Ackermann read) does NOT qualify --
  /// the model has no value for them and genuinely dies.
  ///
  /// Without this, merely building an array term after a SAT check destroys
  /// the model, breaking the read-back loop consumers use to extract a
  /// counterexample. Restores the unknown-reason too, which travels with
  /// the model and is not derivable from it.
  struct PreserveModelState {
    SMTSolverImpl &S;
    const bool Saved;
    const UnknownInfo SavedUnknown;
    explicit PreserveModelState(SMTSolverImpl &Solver)
        : S(Solver), Saved(Solver.ModelAvailable),
          SavedUnknown(Solver.LastUnknown) {}
    ~PreserveModelState() {
      S.ModelAvailable = Saved;
      S.LastUnknown = SavedUnknown;
    }
  };
  /// The SMTError every model getter returns when no model is available.
  /// Takes the queried expression only to name the backend in the error.
  static SMTError noModelError(const SMTExprRef &Exp) {
    return SMTError{SMTErrorCode::InvalidUsage, Exp->getBackendKind(),
                    "No model is available: the last check did not return "
                    "SAT, or the solver was modified since"};
  }

  /// Sparse model for an expression that reaches a lazily lowered constant
  /// array, built from the tracked derivation chain instead of the backend
  /// model (the backend's model is unconstrained at indexes whose defaults
  /// were never instantiated).
  SMTResult<ArrayModel> lazyArrayModel(const SMTExprRef &Array);
  SMTResult<ArrayModel> outsideArrayModel(const SMTExprRef &Array,
                                          const SMTExprRef &Outside);

  /// Process-lifetime (see makeProcessLifetimeHandleState): handles keep a
  /// raw pointer to it, so it must stay readable after this solver dies.
  SMTHandleState *HandleState = makeProcessLifetimeHandleState();

protected:
  /// Reject a handle minted by a different solver. Sort and expression
  /// handles only mean something to the instance that created them: the
  /// backends static_cast them to their own type, so a foreign one reads
  /// the wrong member (or an integer term id as a pointer) instead of
  /// being diagnosed. The backend kind alone cannot catch it -- two
  /// solvers of the same backend are indistinguishable that way.
  ///
  /// Handles built by Camada's own lowering carry this solver's state, so
  /// internal re-entry into the public API passes this unchanged.
  /// Unchecked handles carry no owner, so there is nothing to compare and
  /// a foreign handle stays undefined behaviour -- the same trade the mode
  /// already makes for stale ones.
  template <typename Ref>
  CAMADA_ALWAYS_INLINE void requireOwned(const Ref &R) const {
#if CAMADA_CHECKED_HANDLES
    fatalErrorIf(R.owner() != HandleState,
                 "Handle belongs to a different solver instance");
#else
    (void)R;
#endif
  }

public:
  /// The cached bit-vector literal for Value (-1, 0 or 1) at Width, or a null
  /// ref when there is none: Width not built yet, or Value not one of the
  /// three cached values.
  SMTExprRef cachedSmallBVExpr(int64_t Value, unsigned Width) const;
  SMTExprRef getRMExpr(RM R) const;
  SMTExprRef getFPSpecialExpr(unsigned ExpWidth, unsigned SigWidth,
                              FPSpecialValueKind Kind, bool Sign);

  SMTSortRef mkBoolSort() override final;
  SMTSortRef mkIntSort() override final;
  SMTSortRef mkRealSort() override final;
  SMTSortRef mkBVSort(const unsigned BitWidth) override final;
  FPEncoding effectiveFPEncoding(FPEncoding Encoding) const;
  SMTSortRef mkRMSort(FPEncoding Encoding) override final;
  SMTSortRef mkFPSort(const unsigned ExpWidth, const unsigned SigWidth,
                      FPEncoding Encoding) override final;
  SMTSortRef mkFP32Sort(FPEncoding Encoding) override final;
  SMTSortRef mkFP64Sort(FPEncoding Encoding) override final;
  SMTSortRef mkFXPSort(unsigned Width, unsigned FracBits,
                       bool IsSigned) override final;
  SMTSortRef mkArraySort(const SMTSortRef &IndexSort,
                         const SMTSortRef &ElemSort) override final;
  SMTSortRef mkFunctionSort(const std::vector<SMTSortRef> &DomainSorts,
                            const SMTSortRef &CodomainSort) override final;
  SMTSortRef
  mkTupleSort(const std::vector<SMTSortRef> &ElementSorts) override final;
  void addConstraint(const SMTExprRef &Exp) override final;

  /// Asserts an axiom Camada generated itself, keeping the model alive.
  ///
  /// Use this ONLY for an axiom every symbol of which the current model
  /// already values. Such an axiom is a consequence of the formula already
  /// asserted, so a model satisfying the formula satisfies it too, and
  /// invalidating on it would destroy a live model for no reason: merely
  /// building an array term after a SAT check would break the read-back
  /// loop consumers use to extract a counterexample.
  ///
  /// Most internal axioms do NOT qualify, and call addConstraint()
  /// directly: anything minting a symbol (an extensionality witness, an
  /// Ackermann read, a lazy array default's first select at an index, an
  /// FP-to-BV tie's uninterpreted function, an int-to-BV fresh variable)
  /// leaves the model with no value for it, so the model genuinely dies.
  void addInternalConstraint(const SMTExprRef &Exp);
  SMTExprRef mkBVAdd(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSub(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVMul(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSRem(const SMTExprRef &LHS,
                      const SMTExprRef &RHS) override final;
  SMTExprRef mkBVURem(const SMTExprRef &LHS,
                      const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSDiv(const SMTExprRef &LHS,
                      const SMTExprRef &RHS) override final;
  SMTExprRef mkBVUDiv(const SMTExprRef &LHS,
                      const SMTExprRef &RHS) override final;
  SMTExprRef mkBVShl(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVAshr(const SMTExprRef &LHS,
                      const SMTExprRef &RHS) override final;
  SMTExprRef mkBVLshr(const SMTExprRef &LHS,
                      const SMTExprRef &RHS) override final;
  SMTExprRef mkBVNeg(const SMTExprRef &Exp) override final;
  SMTExprRef mkBVNot(const SMTExprRef &Exp) override final;
  SMTExprRef mkBVXor(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVOr(const SMTExprRef &LHS,
                    const SMTExprRef &RHS) override final;
  SMTExprRef mkBVAnd(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVXnor(const SMTExprRef &LHS,
                      const SMTExprRef &RHS) override final;
  SMTExprRef mkBVNor(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVNand(const SMTExprRef &LHS,
                      const SMTExprRef &RHS) override final;
  SMTExprRef mkBVUlt(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSlt(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVUgt(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSgt(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVUle(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSle(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVUge(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSge(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSAddOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkBVUAddOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSSubOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkBVUSubOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSMulOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkBVUMulOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkBVSDivOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkBVNegOverflow(const SMTExprRef &Exp) override final;
  SMTExprRef mkBVSShlOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkBVUShlOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkNot(const SMTExprRef &Exp) override final;
  SMTExprRef mkEqual(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkImplies(const SMTExprRef &LHS,
                       const SMTExprRef &RHS) override final;
  SMTExprRef mkAnd(const SMTExprRef &LHS, const SMTExprRef &RHS) override final;
  SMTExprRef mkOr(const SMTExprRef &LHS, const SMTExprRef &RHS) override final;
  SMTExprRef mkXor(const SMTExprRef &LHS, const SMTExprRef &RHS) override final;

  SMTExprRef mkArithNeg(const SMTExprRef &Exp) override final;
  SMTExprRef mkArithAdd(const SMTExprRef &LHS,
                        const SMTExprRef &RHS) override final;
  SMTExprRef mkArithSub(const SMTExprRef &LHS,
                        const SMTExprRef &RHS) override final;
  SMTExprRef mkArithMul(const SMTExprRef &LHS,
                        const SMTExprRef &RHS) override final;
  SMTExprRef mkArithDiv(const SMTExprRef &LHS,
                        const SMTExprRef &RHS) override final;
  SMTExprRef mkArithMod(const SMTExprRef &LHS,
                        const SMTExprRef &RHS) override final;
  SMTExprRef mkArithShl(const SMTExprRef &Exp, unsigned Amount) override final;
  SMTExprRef mkArithShl(const SMTExprRef &LHS,
                        const SMTExprRef &RHS) override final;
  SMTExprRef mkArithLt(const SMTExprRef &LHS,
                       const SMTExprRef &RHS) override final;
  SMTExprRef mkArithGt(const SMTExprRef &LHS,
                       const SMTExprRef &RHS) override final;
  SMTExprRef mkArithLe(const SMTExprRef &LHS,
                       const SMTExprRef &RHS) override final;
  SMTExprRef mkArithGe(const SMTExprRef &LHS,
                       const SMTExprRef &RHS) override final;
  SMTExprRef mkInt2Real(const SMTExprRef &Exp) override final;
  SMTExprRef mkReal2Int(const SMTExprRef &Exp) override final;
  SMTExprRef mkIsInt(const SMTExprRef &Exp) override final;
  SMTExprRef mkInt2BV(const SMTExprRef &Exp, unsigned Width) override final;
  SMTExprRef mkBV2Int(const SMTExprRef &Exp, bool IsSigned) override final;
  SMTExprRef mkIte(const SMTExprRef &Cond, const SMTExprRef &T,
                   const SMTExprRef &F) override final;
  SMTExprRef mkBVSignExt(const SMTExprRef &Exp,
                         unsigned ExtraBits) override final;
  SMTExprRef mkBVZeroExt(const SMTExprRef &Exp,
                         unsigned ExtraBits) override final;
  SMTExprRef mkBVExtract(unsigned High, unsigned Low,
                         const SMTExprRef &Exp) override final;
  SMTExprRef mkBVConcat(const SMTExprRef &LHS,
                        const SMTExprRef &RHS) override final;
  SMTExprRef mkBVRedOr(const SMTExprRef &Exp) override final;
  SMTExprRef mkBVRedAnd(const SMTExprRef &Exp) override final;
  SMTExprRef mkFPAbs(const SMTExprRef &Exp) override final;
  SMTExprRef
  mkFPNeg(const SMTExprRef &Exp,
          FPNegBehavior Behavior = FPNegBehavior::FlipSignBit) override final;
  SMTExprRef mkFPIsInfinite(const SMTExprRef &Exp) override final;
  SMTExprRef mkFPIsNaN(const SMTExprRef &Exp) override final;

  SMTExprRef mkFPIsSubnormal(const SMTExprRef &Exp) override final;
  SMTExprRef mkFPIsNormal(const SMTExprRef &Exp) override final;
  SMTExprRef mkFPIsZero(const SMTExprRef &Exp) override final;
  SMTExprRef mkFPIsNegative(const SMTExprRef &Exp) override final;
  SMTExprRef mkFPIsPositive(const SMTExprRef &Exp) override final;
  SMTExprRef mkFPMul(const SMTExprRef &LHS, const SMTExprRef &RHS,
                     const SMTExprRef &R) override final;
  SMTExprRef mkFPDiv(const SMTExprRef &LHS, const SMTExprRef &RHS,
                     const SMTExprRef &R) override final;
  SMTExprRef mkFPRem(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkFPAdd(const SMTExprRef &LHS, const SMTExprRef &RHS,
                     const SMTExprRef &R) override final;
  SMTExprRef mkFPSub(const SMTExprRef &LHS, const SMTExprRef &RHS,
                     const SMTExprRef &R) override final;
  SMTExprRef mkFPSqrt(const SMTExprRef &Exp,
                      const SMTExprRef &R) override final;
  SMTExprRef mkFPFMA(const SMTExprRef &X, const SMTExprRef &Y,
                     const SMTExprRef &Z, const SMTExprRef &R) override final;
  SMTExprRef mkFPLt(const SMTExprRef &LHS,
                    const SMTExprRef &RHS) override final;
  SMTExprRef mkFPGt(const SMTExprRef &LHS,
                    const SMTExprRef &RHS) override final;
  SMTExprRef mkFPLe(const SMTExprRef &LHS,
                    const SMTExprRef &RHS) override final;
  SMTExprRef mkFPGe(const SMTExprRef &LHS,
                    const SMTExprRef &RHS) override final;
  SMTExprRef mkFPEqual(const SMTExprRef &LHS,
                       const SMTExprRef &RHS) override final;
  SMTExprRef mkFPToFP(const SMTExprRef &From, const SMTSortRef &To,
                      const SMTExprRef &R) override final;
  SMTExprRef mkSBVToFP(const SMTExprRef &From, const SMTSortRef &To,
                       const SMTExprRef &R) override final;
  SMTExprRef mkUBVToFP(const SMTExprRef &From, const SMTSortRef &To,
                       const SMTExprRef &R) override final;
  SMTExprRef mkFPToSBV(const SMTExprRef &From, unsigned ToWidth) override final;
  SMTExprRef mkFPToUBV(const SMTExprRef &From, unsigned ToWidth) override final;
  SMTExprRef mkFPToIntegral(const SMTExprRef &From,
                            const SMTExprRef &R) override final;
  // Fixed-point operations (all implemented once, in camadafxp.cpp, on top
  // of the public BV surface — no backend hooks).
  SMTExprRef mkFXPFromBin(const std::string &RawBits,
                          const SMTSortRef &To) override final;
  SMTExprRef mkFXPFromRawBV(const SMTExprRef &Exp,
                            const SMTSortRef &To) override final;
  SMTExprRef mkFXPToRawBV(const SMTExprRef &Exp) override final;
  SMTExprRef mkFXPAdd(const SMTExprRef &LHS,
                      const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPSub(const SMTExprRef &LHS,
                      const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPNeg(const SMTExprRef &Exp) override final;
  SMTExprRef mkFXPMul(const SMTExprRef &LHS, const SMTExprRef &RHS,
                      FXPRM Mode) override final;
  SMTExprRef mkFXPDiv(const SMTExprRef &LHS, const SMTExprRef &RHS,
                      FXPRM Mode) override final;
  SMTExprRef mkFXPShl(const SMTExprRef &Exp, unsigned Amount) override final;
  SMTExprRef mkFXPShr(const SMTExprRef &Exp, unsigned Amount) override final;
  SMTExprRef mkFXPLt(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPLe(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPGt(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPGe(const SMTExprRef &LHS,
                     const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPEqual(const SMTExprRef &LHS,
                        const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPAddOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPSubOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPMulOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPDivOverflow(const SMTExprRef &LHS,
                              const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPDivByZero(const SMTExprRef &RHS) override final;
  SMTExprRef mkFXPNegOverflow(const SMTExprRef &Exp) override final;
  SMTExprRef mkFXPShlOverflow(const SMTExprRef &Exp,
                              unsigned Amount) override final;
  SMTExprRef mkFXPToFXP(const SMTExprRef &Exp, const SMTSortRef &To,
                        FXPRM Mode) override final;
  SMTExprRef mkFXPToFXPOverflow(const SMTExprRef &Exp, const SMTSortRef &To,
                                FXPRM Mode) override final;
  SMTExprRef mkFXPFromBV(const SMTExprRef &Exp, bool SrcSigned,
                         const SMTSortRef &To) override final;
  SMTExprRef mkFXPToBV(const SMTExprRef &Exp, unsigned ToWidth,
                       FXPRM Mode) override final;
  SMTExprRef mkFXPToBVOverflow(const SMTExprRef &Exp, unsigned ToWidth,
                               bool ToSigned, FXPRM Mode) override final;
  SMTExprRef mkFXPAddSat(const SMTExprRef &LHS, const SMTExprRef &RHS) override;
  SMTExprRef mkFXPSubSat(const SMTExprRef &LHS, const SMTExprRef &RHS) override;
  SMTExprRef mkFXPNegSat(const SMTExprRef &Exp) override;
  SMTExprRef mkFXPMulSat(const SMTExprRef &LHS, const SMTExprRef &RHS,
                         FXPRM Mode) override;
  SMTExprRef mkFXPDivSat(const SMTExprRef &LHS, const SMTExprRef &RHS,
                         FXPRM Mode) override;
  SMTExprRef mkFXPShlSat(const SMTExprRef &Exp, unsigned Amount) override;
  SMTExprRef mkFXPShlExpr(const SMTExprRef &Exp,
                          const SMTExprRef &Amount) override;
  SMTExprRef mkFXPShrExpr(const SMTExprRef &Exp,
                          const SMTExprRef &Amount) override;
  SMTExprRef mkFXPShlOverflowExpr(const SMTExprRef &Exp,
                                  const SMTExprRef &Amount) override;
  SMTExprRef mkFXPShlSatExpr(const SMTExprRef &Exp,
                             const SMTExprRef &Amount) override;
  SMTExprRef mkFXPToFXPSat(const SMTExprRef &Exp, const SMTSortRef &To,
                           FXPRM Mode) override;
  SMTExprRef mkFXPToBVSat(const SMTExprRef &Exp, unsigned ToWidth,
                          bool ToSigned, FXPRM Mode) override;
  SMTExprRef mkFXPRound(const SMTExprRef &Exp, unsigned Digits,
                        FXPRM Tie) override final;
  SMTExprRef mkFXPAbs(const SMTExprRef &Exp) override final;
  SMTExprRef mkFXPCountls(const SMTExprRef &Exp,
                          unsigned ToWidth) override final;
  SMTExprRef mkFXPSqrt(const SMTExprRef &Exp, FXPRM Mode) override final;
  SMTExprRef mkFXPExp(const SMTExprRef &Exp) override final;
  SMTExprRef mkFXPToFP(const SMTExprRef &Exp, const SMTSortRef &To,
                       RM R) override final;
  SMTExprRef mkFPToFXP(const SMTExprRef &Exp, const SMTSortRef &To,
                       FXPRM Mode) override final;
  SMTExprRef mkFPToFXPOverflow(const SMTExprRef &Exp, const SMTSortRef &To,
                               FXPRM Mode) override final;
  SMTExprRef mkFPToFXPSat(const SMTExprRef &Exp, const SMTSortRef &To,
                          FXPRM Mode) override final;
  SMTExprRef mkArraySelect(const SMTExprRef &Array,
                           const SMTExprRef &Index) override final;
  SMTExprRef mkArrayStore(const SMTExprRef &Array, const SMTExprRef &Index,
                          const SMTExprRef &Element) override final;
  SMTExprRef mkTuple(const std::vector<SMTExprRef> &Elements) override final;
  SMTExprRef mkTupleSelect(const SMTExprRef &Tuple,
                           unsigned Index) override final;
  SMTExprRef mkTupleUpdate(const SMTExprRef &Tuple, unsigned Index,
                           const SMTExprRef &Value) override final;
  SMTExprRef mkApply(const SMTExprRef &Function,
                     const std::vector<SMTExprRef> &Args) override final;
  SMTExprRef mkForall(const std::vector<SMTExprRef> &Vars,
                      const SMTExprRef &Body) override final;
  SMTExprRef mkExists(const std::vector<SMTExprRef> &Vars,
                      const SMTExprRef &Body) override final;
  SMTResult<bool> getBool(const SMTExprRef &Exp) override final;
  SMTResult<int64_t> getBV(const SMTExprRef &Exp) override final;
  SMTResult<uint64_t> getBVUnsigned(const SMTExprRef &Exp) override final;
  SMTResult<RM> getRM(const SMTExprRef &Exp) override final;
  SMTResult<std::string> getBVInBin(const SMTExprRef &Exp) override final;
  SMTResult<std::string> getInt(const SMTExprRef &Exp) override final;
  SMTResult<std::pair<std::string, std::string>>
  getRational(const SMTExprRef &Exp) override final;
  SMTResult<std::string> getRealNumerator(const SMTExprRef &Exp) override final;
  SMTResult<std::string>
  getRealDenominator(const SMTExprRef &Exp) override final;
  SMTResult<std::string> getFPInBin(const SMTExprRef &Exp) override final;
  SMTResult<float> getFP32(const SMTExprRef &Exp) override final;
  SMTResult<double> getFP64(const SMTExprRef &Exp) override final;
  SMTResult<FXPValue> getFXP(const SMTExprRef &Exp) override final;
  SMTResult<SMTExprRef> getArrayElement(const SMTExprRef &Array,
                                        const SMTExprRef &Index) override final;
  SMTResult<ArrayModel> getArrayValues(const SMTExprRef &Array) override final;
  SMTExprRef mkBool(const bool b) override final;
  SMTExprRef mkInt(int64_t v) override final;
  SMTExprRef mkInt(const std::string &v) override final;
  SMTExprRef mkReal(const std::string &v) override final;
  SMTExprRef mkReal(int64_t v) override final;
  SMTExprRef mkReal(int64_t num, int64_t den) override final;
  SMTExprRef mkBVFromDec(const int64_t Int,
                         const SMTSortRef &Sort) override final;
  SMTExprRef mkBVFromDec(const int64_t Int, unsigned BitWidth) override final;
  SMTExprRef mkBVFromBin(const std::string &Int,
                         const SMTSortRef &Sort) override final;
  SMTExprRef mkBVFromBin(const std::string &Int,
                         unsigned BitWidth) override final;
  SMTExprRef mkBVFromBin(const std::string &Int) override final;
  SMTExprRef mkSymbol(const std::string &Name,
                      const SMTSortRef &Sort) override final;
  SMTExprRef mkFPFromBin(const std::string &FP, unsigned EWidth,
                         FPEncoding Encoding) override;
  SMTExprRef mkFP32(const float Float, FPEncoding Encoding) override final;
  SMTExprRef mkFP64(const double Double, FPEncoding Encoding) override final;
  SMTExprRef mkRM(const RM &R, FPEncoding Encoding) override final;
  SMTExprRef mkNaN(const bool Sgn, const unsigned ExpWidth,
                   const unsigned SigWidth, FPEncoding Encoding) override final;
  SMTExprRef mkNaN32(const bool Sgn, FPEncoding Encoding) override final;
  SMTExprRef mkNaN64(const bool Sgn, FPEncoding Encoding) override final;
  SMTExprRef mkInf(const bool Sgn, const unsigned ExpWidth,
                   const unsigned SigWidth, FPEncoding Encoding) override final;
  SMTExprRef mkInf32(const bool Sgn, FPEncoding Encoding) override final;
  SMTExprRef mkInf64(const bool Sgn, FPEncoding Encoding) override final;
  SMTExprRef mkArrayConst(const SMTSortRef &IndexSort,
                          const SMTExprRef &InitValue) override final;
  SMTExprRef mkArrayConst(const SMTSortRef &IndexSort,
                          const SMTExprRef &InitValue,
                          ConstArrayLowering Lowering) override final;
  SMTExprRef mkBVToIEEEFP(const SMTExprRef &Exp,
                          const SMTSortRef &To) override final;
  SMTExprRef mkIEEEFPToBV(const SMTExprRef &Exp) override final;
  CheckResult check() override final;

  UnknownReason reasonUnknown() const override final {
    return LastUnknown.Reason;
  }
  std::string reasonUnknownDetail() const override final {
    return LastUnknown.Detail;
  }

protected:
  /// Called by a backend's checkImpl when it can tell why the search did
  /// not decide. Leaving it unset means Camada attributes the UNKNOWN to
  /// its own timeout, if one was configured, and to Incomplete otherwise.
  void noteUnknownReason(UnknownReason Reason, std::string Detail = {}) {
    LastUnknown = {Reason, std::move(Detail)};
  }

private:
  /// The precondition mkForall and mkExists share.
  void requireQuantifierOperands(const std::vector<SMTExprRef> &Vars,
                                 const SMTExprRef &Body);
  /// True when a BV rounding mode holds one of the five valid codes: it
  /// is three bits wide, so codes 5 to 7 would act as a sixth mode.
  SMTExprRef isValidBVRM(const SMTExprRef &R);
  /// The conjunction of isValidBVRM over the BV rounding modes in Vars, or
  /// null when there are none.
  SMTExprRef validBoundRMs(const std::vector<SMTExprRef> &Vars);

  /// Settles LastUnknown once the backend has answered.
  CheckResult finishCheck(CheckResult Result);
  /// Runs a backend check. An exception out of it is the backend failing to
  /// run the query (an internal error on valid input), so it answers UNKNOWN
  /// with reason BackendError and the exception's text as the detail, rather
  /// than ending the host.
  CheckResult runBackendCheck(const std::function<CheckResult()> &Check);

public:
  bool setTimeout(uint64_t Milliseconds) override final;

  CheckResult
  checkSatAssuming(const std::vector<SMTExprRef> &Assumptions) override final;
  SMTResult<std::vector<SMTExprRef>> getUnsatAssumptions() override final;

  bool supports(SolverFeature Feature) const override final;

  void renew() override final;

  // --- Creation-time options ---
  //
  // The config is stored once and read through these, so no backend keeps
  // its own copy of a field and none can drift from what the caller asked
  // for. A backend that must diverge overrides the accessor rather than
  // shadowing the state.

  /// Array encoding the caller asked for. Read by the common layer itself
  /// (the Ackermann lowering) as well as by the backends.
  ArrayEncoding arrayMode() const override { return Config.Arrays; }

  /// Tuple lowering the caller asked for. Only reaches a decision on
  /// backends with datatypes -- see nativeTupleSupport().
  TupleEncoding tupleMode() const override { return Config.Tuples; }

  /// Whether the caller asked for unsat-assumption production. Backends
  /// whose engine must opt in at creation (Bitwuzla, CVC5) consult this;
  /// the rest answer cores regardless.
  bool produceUnsatAssumptions() const override {
    return Config.UseUnsatAssumptions;
  }

  /// Caller-chosen logic, empty when the backend should keep its default.
  const std::string &logic() const override { return Config.Logic; }
  void reset() override final;
  void push(unsigned nscopes = 1) override final;
  void pop(unsigned nscopes = 1) override final;
  void dump() override final;
  void dump(std::string &Out) override final;
  void dumpModel() override final;
  void dumpModel(std::string &Out) override final;

protected:
  // Rewrap an existing backend payload with a different Camada-facing
  // sort/kind. This is still needed for lowered/common-layer operations where
  // the semantic API node differs from the literal backend term shape, even
  // though backend-native operations should construct expressions with the
  // final kind directly.
  virtual SMTExprRef rewrapExprImpl(const SMTExpr &Exp, const SMTSortRef &Sort,
                                    SMTExprKind Kind) = 0;

  /// rewrapExprImpl keeping the expression's own sort.
  SMTExprRef rewrapAs(const SMTExprRef &Exp, SMTExprKind Kind) {
    return rewrapExprImpl(*Exp, Exp->Sort, Kind);
  }

  virtual SMTSortRef mkBoolSortImpl() = 0;

  virtual SMTSortRef mkIntSortImpl();

  virtual SMTSortRef mkRealSortImpl();

  virtual SMTSortRef mkBVSortImpl(const unsigned BitWidth) = 0;

  virtual SMTSortRef mkRMSortImpl();

  virtual SMTSortRef mkFPSortImpl(const unsigned ExpWidth,
                                  const unsigned SigWidth);

  virtual SMTSortRef mkArraySortImpl(const SMTSortRef &IndexSort,
                                     const SMTSortRef &ElemSort) = 0;

  virtual SMTSortRef mkFunctionSortImpl(const std::vector<SMTSortRef> &,
                                        const SMTSortRef &);

  virtual SMTSortRef mkTupleSortImpl(const std::vector<SMTSortRef> &);

  /// SMT-LIB one-shot ack deadline; meaningless elsewhere.
  unsigned oneShotModelAckTimeoutMs() const {
    return Config.OneShotModelAckTimeoutMs;
  }

  /// True when tuples reach the backend as datatypes rather than being
  /// lowered per-field by Camada. The rule is the same everywhere -- the
  /// caller asked for Native, the backend has datatypes, and Ackermann
  /// arrays are not in play, since a datatype cannot hold an array member
  /// with no backend term -- so it lives here instead of being repeated
  /// identically in every backend that has datatypes. This is the internal
  /// routing predicate; supports(NativeTuples) reports the backend
  /// capability and ignores the configuration.
  virtual bool nativeTupleSupport() const final {
    return tupleMode() == TupleEncoding::Native &&
           arrayMode() != ArrayEncoding::Ackermann && nativeDatatypeSupport();
  }

  /// Whether values of \p Sort are lowered by the common layer instead of
  /// reaching the backend: the sort involves a tuple and the backend has no
  /// native tuples (arrays of tuples decompose into per-leaf arrays).
  bool lowersTuples(const SMTSortRef &Sort) const;

  /// Whether the backend implements SMT-LIB datatypes at all. A fixed
  /// property of the backend, unlike nativeTupleSupport() which also
  /// depends on what the caller asked for.
  virtual bool nativeDatatypeSupport() const { return false; }

  // --- Capability hooks, one per SolverFeature ---
  //
  // Each defaults to what a typical SMT backend does, so a backend
  // overrides only to disable. supports() answers from these, so there is
  // no per-backend switch to keep in step with the enum: adding a feature
  // means adding a hook here, and every backend inherits a default.

  /// Int and Real sorts and arithmetic (mkIntSort, mkRealSort, mkArith*).
  virtual bool intRealArithmeticSupport() const { return true; }
  /// What mkIntSort/mkRealSort abort with when the hook above says no. A
  /// backend whose arithmetic exists but is switched off says how to switch
  /// it on.
  virtual std::string noIntRealArithmeticMessage(const char *Feature) const {
    return std::string(Feature) + " is not supported by this backend";
  }

  /// Quantified formulas (mkForall, mkExists).
  virtual bool quantifierSupport() const { return true; }

  /// Uninterpreted functions (mkFunctionSort, mkApply).
  virtual bool uninterpretedFunctionSupport() const { return true; }

  /// RM::ROUND_TO_AWAY as a native rounding mode.
  virtual bool nativeRoundToAwaySupport() const { return true; }

  /// FPEncoding::Native sorts and operations. FPEncoding::BV works on
  /// every backend regardless, through the common layer's bit-blast.
  virtual bool nativeFloatingPointSupport() const { return true; }

  /// Whole-array model values (getArrayValues).
  virtual bool arrayModelSupport() const { return true; }
  virtual bool renewSupport() const { return false; }
  /// Replaces the backend's solver instance, keeping terms and sorts. Only
  /// called when renewSupport() is true.
  virtual void renewImpl() { unsupportedFeature("renew"); }

  /// A solve-time limit that the backend actually enforces.
  virtual bool timeoutSupport() const { return true; }

  /// Whether the backend can report unsat assumptions after an UNSAT
  /// checkSatAssuming().
  ///
  /// A capability, like the hooks above: it says what the backend is able
  /// to do, not what this context was configured to do. Engines that make
  /// core tracking opt-in still report true here -- ask
  /// produceUnsatAssumptions() to find out whether this instance has it
  /// enabled.
  virtual bool unsatAssumptionSupport() const { return true; }

  virtual void addConstraintImpl(const SMTExprRef &Exp) = 0;

  virtual SMTExprRef mkBVAddImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVSubImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVMulImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVSRemImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVURemImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVSDivImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVUDivImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVShlImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVAshrImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVLshrImpl(const SMTExprRef &LHS,
                                  const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVNegImpl(const SMTExprRef &Exp) = 0;

  virtual SMTExprRef mkBVNotImpl(const SMTExprRef &Exp) = 0;

  virtual SMTExprRef mkBVXorImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVOrImpl(const SMTExprRef &LHS,
                                const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVAndImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVXnorImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkBVNorImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkBVNandImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkBVUltImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVSltImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVUgtImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkBVSgtImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkBVUleImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVSleImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVUgeImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkBVSgeImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  // Overflow predicates. The default implementations encode the checks with
  // ordinary BV operations; backends with native overflow predicates
  // override them.
  virtual SMTExprRef mkBVAddOverflowImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS, bool IsSigned);

  virtual SMTExprRef mkBVSubOverflowImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS, bool IsSigned);

  virtual SMTExprRef mkBVMulOverflowImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS, bool IsSigned);

  virtual SMTExprRef mkBVSDivOverflowImpl(const SMTExprRef &LHS,
                                          const SMTExprRef &RHS);

  virtual SMTExprRef mkBVNegOverflowImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkBVShlOverflowImpl(const SMTExprRef &LHS,
                                         const SMTExprRef &RHS, bool IsSigned);

  virtual SMTExprRef mkNotImpl(const SMTExprRef &Exp) = 0;

  virtual SMTExprRef mkEqualImpl(const SMTExprRef &LHS,
                                 const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkImpliesImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS);

  virtual SMTExprRef mkAndImpl(const SMTExprRef &LHS,
                               const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkOrImpl(const SMTExprRef &LHS, const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkXorImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkArithNegImpl(const SMTExprRef &);

  virtual SMTExprRef mkArithAddImpl(const SMTExprRef &, const SMTExprRef &);

  virtual SMTExprRef mkArithSubImpl(const SMTExprRef &, const SMTExprRef &);

  virtual SMTExprRef mkArithMulImpl(const SMTExprRef &, const SMTExprRef &);

  virtual SMTExprRef mkArithDivImpl(const SMTExprRef &, const SMTExprRef &);

  virtual SMTExprRef mkArithModImpl(const SMTExprRef &, const SMTExprRef &);

  virtual SMTExprRef mkArithShlImpl(const SMTExprRef &Exp, unsigned Amount);

  virtual SMTExprRef mkArithShlImpl(const SMTExprRef &, const SMTExprRef &);

  virtual SMTExprRef mkArithLtImpl(const SMTExprRef &, const SMTExprRef &);

  virtual SMTExprRef mkArithGtImpl(const SMTExprRef &, const SMTExprRef &);

  virtual SMTExprRef mkArithLeImpl(const SMTExprRef &, const SMTExprRef &);

  virtual SMTExprRef mkArithGeImpl(const SMTExprRef &, const SMTExprRef &);

  virtual SMTExprRef mkInt2RealImpl(const SMTExprRef &);

  virtual SMTExprRef mkReal2IntImpl(const SMTExprRef &);

  virtual SMTExprRef mkIsIntImpl(const SMTExprRef &);

  /// Int -> BV conversion. The default lowers through a fresh BV symbol
  /// constrained via mkBV2IntImpl (no portable SMT-LIB operator exists);
  /// backends with a native conversion (Z3, cvc5, MathSAT) override.
  virtual SMTExprRef mkInt2BVImpl(const SMTExprRef &Exp, unsigned Width);

  /// BV -> Int conversion. The default composes the value as a sum of
  /// bit-tests, which works on any backend with both theories.
  virtual SMTExprRef mkBV2IntImpl(const SMTExprRef &Exp, bool IsSigned);

  /// Fresh-symbol counter for the mkInt2BVImpl fallback.
  unsigned NextInt2BVId = 0;

  virtual SMTExprRef mkIteImpl(const SMTExprRef &Cond, const SMTExprRef &T,
                               const SMTExprRef &F) = 0;

  virtual SMTExprRef mkBVSignExtImpl(const SMTExprRef &Exp,
                                     unsigned ExtraBits) = 0;

  virtual SMTExprRef mkBVZeroExtImpl(const SMTExprRef &Exp,
                                     unsigned ExtraBits) = 0;

  virtual SMTExprRef mkBVExtractImpl(unsigned High, unsigned Low,
                                     const SMTExprRef &Exp) = 0;

  virtual SMTExprRef mkBVConcatImpl(const SMTExprRef &LHS,
                                    const SMTExprRef &RHS) = 0;

  virtual SMTExprRef mkBVRedOrImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkBVRedAndImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkFPAbsImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkFPNegImpl(const SMTExprRef &Exp, FPNegBehavior Behavior);

  virtual SMTExprRef mkFPIsInfiniteImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkFPIsNaNImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkFPIsSubnormalImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkFPIsNormalImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkFPIsZeroImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkFPIsNegativeImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkFPIsPositiveImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkFPMulImpl(const SMTExprRef &LHS, const SMTExprRef &RHS,
                                 const SMTExprRef &R);

  virtual SMTExprRef mkFPDivImpl(const SMTExprRef &LHS, const SMTExprRef &RHS,
                                 const SMTExprRef &R);

  virtual SMTExprRef mkFPRemImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkFPAddImpl(const SMTExprRef &LHS, const SMTExprRef &RHS,
                                 const SMTExprRef &R);

  virtual SMTExprRef mkFPSubImpl(const SMTExprRef &LHS, const SMTExprRef &RHS,
                                 const SMTExprRef &R);

  virtual SMTExprRef mkFPSqrtImpl(const SMTExprRef &Exp, const SMTExprRef &R);

  virtual SMTExprRef mkFPFMAImpl(const SMTExprRef &X, const SMTExprRef &Y,
                                 const SMTExprRef &Z, const SMTExprRef &R);

  virtual SMTExprRef mkFPLtImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkFPGtImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkFPLeImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkFPGeImpl(const SMTExprRef &LHS, const SMTExprRef &RHS);

  virtual SMTExprRef mkFPEqualImpl(const SMTExprRef &LHS,
                                   const SMTExprRef &RHS);

  virtual SMTExprRef mkFPToFPImpl(const SMTExprRef &From, const SMTSortRef &To,
                                  const SMTExprRef &R);

  /// Shared body of mkSBVToFPImpl/mkUBVToFPImpl (camadafp.cpp).
  SMTExprRef bvToFPCore(const SMTExprRef &From, const SMTExprRef &Magnitude,
                        const SMTExprRef &SgnBit, const SMTSortRef &To,
                        const SMTExprRef &R, SMTExprKind Kind);

  virtual SMTExprRef mkSBVToFPImpl(const SMTExprRef &From, const SMTSortRef &To,
                                   const SMTExprRef &R);

  virtual SMTExprRef mkUBVToFPImpl(const SMTExprRef &From, const SMTSortRef &To,
                                   const SMTExprRef &R);

  virtual SMTExprRef mkFPToSBVImpl(const SMTExprRef &From, unsigned ToWidth);

  virtual SMTExprRef mkFPToUBVImpl(const SMTExprRef &From, unsigned ToWidth);

  virtual SMTExprRef mkFPToIntegralImpl(const SMTExprRef &From,
                                        const SMTExprRef &R);

  virtual SMTExprRef mkArraySelectImpl(const SMTExprRef &Array,
                                       const SMTExprRef &Index) = 0;

  virtual SMTExprRef mkArrayStoreImpl(const SMTExprRef &Array,
                                      const SMTExprRef &Index,
                                      const SMTExprRef &Element) = 0;

  virtual SMTExprRef mkTupleImpl(const std::vector<SMTExprRef> &);

  virtual SMTExprRef mkTupleSelectImpl(const SMTExprRef &, unsigned);

  /// Default: select-and-rebuild through the public mkTupleSelect/mkTuple,
  /// which dispatch per regime (native datatypes vs the Camada per-field
  /// lowering) — the semantic definition of the operation. Backends with a
  /// native datatype updater can override if profiling ever justifies it.
  virtual SMTExprRef mkTupleUpdateImpl(const SMTExprRef &Tuple, unsigned Index,
                                       const SMTExprRef &Value);

  virtual SMTExprRef mkApplyImpl(const SMTExprRef &,
                                 const std::vector<SMTExprRef> &);

  virtual SMTExprRef mkForallImpl(const std::vector<SMTExprRef> &,
                                  const SMTExprRef &);

  virtual SMTExprRef mkExistsImpl(const std::vector<SMTExprRef> &,
                                  const SMTExprRef &);

  virtual SMTResult<bool> getBoolImpl(const SMTExprRef &Exp) = 0;

  SMTResult<int64_t> getBVImpl(const SMTExprRef &Exp);
  SMTResult<uint64_t> getBVUnsignedImpl(const SMTExprRef &Exp);

  /// Decodes a rounding-mode model value. The default handles the BV
  /// encoding, where the mode is the RM enum in three bits; backends with
  /// native rounding modes override it to read their own term.
  virtual SMTResult<RM> getRMImpl(const SMTExprRef &Exp);

  virtual SMTResult<std::string> getBVInBinImpl(const SMTExprRef &Exp) = 0;

  virtual SMTResult<std::string> getIntImpl(const SMTExprRef &);

  virtual SMTResult<std::pair<std::string, std::string>>
  getRationalImpl(const SMTExprRef &);

  virtual SMTResult<std::string> getFPInBinImpl(const SMTExprRef &Exp);

  SMTResult<float> getFP32Impl(const SMTExprRef &Exp);

  SMTResult<double> getFP64Impl(const SMTExprRef &Exp);

  virtual SMTResult<SMTExprRef>
  getArrayElementImpl(const SMTExprRef &Array, const SMTExprRef &Index) = 0;

  /// Reads one array element through the generic model getters and rebuilds
  /// it as a Camada constant. For backends whose model API cannot hand back
  /// an element term directly (STP, Yices); the others evaluate the select
  /// natively instead.
  SMTResult<SMTExprRef> getArrayElementByModelValue(const SMTExprRef &Array,
                                                    const SMTExprRef &Index,
                                                    const char *SortErrorMsg);

  /// Walk the backend model's representation of Array (store chains over a
  /// constant array, function interpretations, ...) into an ArrayModel.
  /// The default returns UnsupportedOperation for backends without a
  /// walkable array model.
  virtual SMTResult<ArrayModel> getArrayValuesImpl(const SMTExprRef &Array);

  /// SMTExprKind of a model-value constant of the given sort, for backends
  /// wrapping walked model terms.
  static SMTExprKind valueKindForSort(const SMTSortRef &Sort);

  virtual SMTExprRef mkBoolImpl(const bool b) = 0;

  virtual SMTExprRef mkIntImpl(int64_t);

  virtual SMTExprRef mkIntImpl(const std::string &);

  virtual SMTExprRef mkRealImpl(const std::string &);

  virtual SMTExprRef mkRealImpl(int64_t);

  virtual SMTExprRef mkRealImpl(int64_t, int64_t);

  virtual SMTExprRef mkBVFromDecImpl(const int64_t Int,
                                     const SMTSortRef &Sort) = 0;

  virtual SMTExprRef mkBVFromBinImpl(const std::string &Int,
                                     const SMTSortRef &Sort) = 0;

  virtual SMTExprRef mkSymbolImpl(const std::string &Name,
                                  const SMTSortRef &Sort) = 0;

  virtual SMTExprRef mkFPFromBinImpl(const std::string &FP, unsigned EWidth);

  SMTExprRef mkFP32Impl(const float Float, FPEncoding Encoding);

  SMTExprRef mkFP64Impl(const double Double, FPEncoding Encoding);

  virtual SMTExprRef mkRMImpl(const RM &R);

  virtual SMTExprRef mkNaNImpl(const bool Sgn, const unsigned ExpWidth,
                               const unsigned SigWidth);

  virtual SMTExprRef mkInfImpl(const bool Sgn, const unsigned ExpWidth,
                               const unsigned SigWidth);

  virtual SMTExprRef mkArrayConstImpl(const SMTSortRef &IndexSort,
                                      const SMTExprRef &InitValue) = 0;

  virtual SMTExprRef mkBVToIEEEFPImpl(const SMTExprRef &Exp,
                                      const SMTSortRef &To);

  virtual SMTExprRef mkIEEEFPToBVImpl(const SMTExprRef &Exp);

  virtual SMTExprRef mkToBV(const SMTExprRef &Exp, bool isSigned,
                            unsigned int width);

  virtual SMTExprRef round(const SMTExprRef &R, const SMTExprRef &Sgn,
                           SMTExprRef &Sig, SMTExprRef &Exp, unsigned EWidth,
                           unsigned SWidth);

  virtual CheckResult checkImpl() = 0;

  /// Apply a per-check wall-clock limit (milliseconds; 0 disables) to the
  /// backend. Returns false when the backend cannot enforce it — the
  /// default for backends without a native limit or interrupt mechanism.
  /// reset() re-applies the stored limit through this hook, so overrides
  /// must be idempotent and callable right after resetImpl().
  virtual bool setTimeoutImpl(uint64_t Milliseconds);

  /// Default fallback for backends without native assumption support:
  /// push a scope, assert each assumption, check, pop. Goes through the
  /// public push/pop/addConstraint so the lazy constant-array journal
  /// stays consistent.
  virtual CheckResult
  checkSatAssumingImpl(const std::vector<SMTExprRef> &Assumptions);

  /// Only dispatched right after checkSatAssumingImpl returned UNSAT for a
  /// non-empty assumption set (the wrapper answers the trivial cases).
  virtual SMTResult<std::vector<SMTExprRef>> getUnsatAssumptionsImpl();

  /// Backend feature bits for everything supports() cannot answer from
  /// the existing capability hooks (nativeTupleSupport,
  /// nativeConstArraySupport). The default claims nothing; backends
  /// override with a switch over the features they implement.

  virtual void resetImpl() = 0;

  virtual void pushImpl(unsigned nscopes) = 0;

  virtual void popImpl(unsigned nscopes) = 0;

  virtual void dumpImpl(std::string &Out);

  virtual void dumpModelImpl(std::string &Out);

  virtual SMTSortRef mkBVFPSortImpl(const unsigned ExpWidth,
                                    const unsigned SigWidth) = 0;

  virtual SMTSortRef mkBVRMSortImpl() = 0;

  /// Constructs the backend-native BV sort of the given width tagged as a
  /// fixed-point sort. Purely mechanical per backend, mirroring
  /// mkBVFPSortImpl; all fixed-point semantics live in camadafxp.cpp.
  virtual SMTSortRef mkFXPSortImpl(unsigned Width, unsigned FracBits,
                                   bool IsSigned) = 0;

private:
  /// The options this solver was constructed with, frozen for its lifetime.
  /// Private on purpose: everything reads it through the accessors above,
  /// so a backend cannot cache a field and drift from the caller's request,
  /// and a field a backend has no use for simply never gets read.
  const SolverConfig Config;
  /// Fixed by the concrete backend, so it stays valid while the expression
  /// caches are empty during reset() and destruction.
  const SMTBackendKind Kind;
};

} // namespace camada

#endif
