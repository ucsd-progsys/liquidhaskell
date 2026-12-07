# Plan: REST rewriting with side conditions and non-equational lemmas

## 0. Review of the specification

### Current state (code map)
* `liquidhaskell-boot/.../Constraint/ToFixpoint.hs`: `makeRewrites`,
  `makeRewriteOne`, `canRewrite` turn a lemma `forall xs. {lhs == rhs}` into
  `F.AutoRewrite xs lhs rhs` (both directions).
* `liquid-fixpoint/.../Types/Constraints.hs`: `data AutoRewrite = AutoRewrite
  { arArgs :: [SortedReft], arLHS, arRHS :: Expr }`; `aenvAutoRW` maps
  `SubcId` to rewrites. Args' refinements are the side conditions (today they
  are only *checked* with `isRWValid`, never used to drive unification).
* `liquid-fixpoint/.../Solver/Rewrite.hs`: `getRewrite` (match one side with
  `matchExpr`/`unifyAll`, all vars at once, instantiate other side, `refine`
  ordering constraints), `subExprs`, `ordConstraints`, `convert`.
* `liquid-fixpoint/.../Solver/PLE.hs`: `evalOne` / `evalREST` drive the REST
  exploration over a single expression `e` (`RP oc [(e, PLE)] constraints`).
* `rest/` (vendored `rest-rewrite`): `OCAlgebra` (`refine`, `union`, `top`,
  `isSat`, `notStrongerThan`).
* Tests: `tests/pos`, `tests/neg`, `tests/errors` (`ReWrite*.hs`), run with
  `scripts/tests/test_plugin.sh`.

### Assumptions (no interactive user; flagged so they can be corrected)
1. **Lemma shape.** A lemma's refinement type is `forall xs. H0 => ... => Hn
   => C`, where `Hi` and `C` are boolean expressions (equalities or not). In
   Haskell-level terms: arguments whose refinements are the hypotheses, and
   the result refinement is `C`. Binders that are plain value arguments are
   the quantified variables.
2. **Equality detection** is syntactic: `PAtom Eq l r` or `PIff l r`.
   Anything else is a "predicate conclusion/hypothesis".
3. **Polarity** of a candidate: goal (RHS of subtyping constraint) = positive;
   hypotheses (environment bindings' refinements and the LHS refinement) =
   negative. A subexpression of a boolean connective inherits/flips polarity
   (`not`, left of `=>` flip; `&&`, `||` keep). A subexpression that is a
   *term* (argument of an uninterpreted function/measure, not boolean) has
   polarity "both" (bivalent) because equalities are bidirectional.

   Answer: A subexpression that is not boolean has the polarity of its parent.

4. **Partial instantiation is stored as a "pending lemma"**: lemma, partial
   `Subst`, set of still-unmatched components (hypotheses/conclusion sides)
   and accumulated ordering constraint `oc`.
5. **Fully instantiated** = every quantified variable is bound. A variable that
   appears in no matchable component (e.g. only in a non-matched hypothesis
   after all other components are consumed) makes the lemma not
   instantiable; it is dropped (never guessed).

   Answer: In principle, all components of a lemma can be matched with
   candidates. If there are uninstantiated variables, the lemma remains pending
   and cannot be applied until more candidates are found.

6. **Termination**: besides REST ordering checks per new candidate, we bound
   the number of live pending lemmas per constraint (configurable fuel,
   default generous) to guard against blowup. Pending lemmas are never
   re-registered with the same (lemma, subst) pair (dedupe by hash).

   Answer: collect statitistics of the maximum amount of pending lemmas that
   have been observed and keep them together with the other stats from
   liquid-fixpoint.

7. **What is sent to the SMT solver.** A fully instantiated lemma
   `H0[s] => H1[s] => C[s]` is added as an equation/assumption in the PLE
   output (same channel as today's `e == e'` equalities, i.e. as an `Expr`
   that PLE conjoins into the constraint environment). For lemmas with
   hypotheses, the implication is sent as-is, so the solver only gets `C`
   when the `Hi` hold. Hypotheses that are refinement-typed arguments in the
   current code (`arArgs`, validated with `isRWValid`) are subsumed: they
   become ordinary hypotheses of the lemma. For an equality conclusion the
   hypotheses are checked with the SMT solver (`isRWValid`) before rewriting;
   see "Conditional rewrites".

   Answer: The instantiated lemma is added as an assumption in the PLE output,
   but it is also sent to the SMT solver during PLE, in order to enable the
   PLE/REST search to do more unfoldings and rewrites.

8. **Backward compatibility.** Lemmas accepted today (pure equalities where
   the variables of one side are a subset of the other's) must keep producing
   the same rewrites, since matching one side instantiates the whole other
   side. The regression baseline is the existing test suite and benchmark
   timings, *except* tests that encode the old restriction on variables
   (see below), which are expected to change. The old code path is not kept as
   a separate special case: the general engine subsumes it.

   Answer: The current implementation requires that variables in one side of
   an equality are a subset of the variables on the other side. This constraint
   can be removed now, as we allow to match each side of the equality with
   different candidates.

9. **Implementation requirements.** (Resolved: the earlier `embed`/`*` text was
   a copy-paste error, now fixed in the prompt.) The plan covers: tests for each
   case and each specific aspect of the implementation; informative errors
   when a lemma is in a form whose components cannot be matched;
   documentation in `docs/mkDocs/docs/specifications.md`.

### Resolved decisions (from the answers above)
* Terminology: "match" (not "unify") is used for relating candidates to lemma
  components.
* Polarity: a non-boolean subexpression inherits the polarity of its parent
  (there is no `Both` polarity for terms). Equalities in the conclusion still
  match candidates of any polarity.
* Lemmas with variables not yet instantiated stay pending; they are never
  dropped. Every non-variable component is in principle matchable by some candidate.
* Statistics: the maximum number of simultaneously pending lemmas is recorded
  with the other liquid-fixpoint statistics. No hard fuel bound is added
  initially.
* Fully instantiated lemmas are added as assumptions to the PLE output and
  also sent to the SMT solver during PLE, so that PLE/REST can find more
  unfoldings and rewrites.
* Conjunctions in conclusions *and* hypotheses are split into separate
  conclusions / hypotheses.
* Pending lemmas can be completed by candidates from different constraints,
  when the candidates derive from expressions shared among constraints (follow
  how PLE already shares expressions across constraints).
* Equality detection: both `==` (`PAtom Eq`) and `<=>` (`PIff`) are equalities
  (`isEquality` must recognise both; rewriting a boolean term via `<=>` goes
  through the same path as `==`).
* The restriction that the variables of one side of an equality be a subset of
  the variables of the other side (`canRewrite` in `ToFixpoint.hs`) is removed.
  Each side may be matched against a different candidate, so lemmas like
  `ReWrite7`-style (free variables on both sides) become valid. Remaining
  variables stay pending until other candidates instantiate them. There is no
  separate one-sided path: when matching one side binds all variables of the
  other side, the general engine registers the instantiated equality and
  `evalREST` rewrites with it right away, which gives
  the old behaviour as a consequence. `tests/errors/ReWrite7.hs` (and any
  test expecting the old restriction) must be revisited in G3/G4.
* Components (from the updated prompt): a lemma is
  `forall vars. bexp` with
  `bexp := bexp => bexp | ECOMP <=> ECOMP | bexp && bexp | ECOMP == ECOMP | ECOMP`,
  where an `ECOMP` is any expression whose top-level operator is not `==`,
  `=>`, `<=>` or `&&`; boolean and non-boolean `ECOMP`s are allowed. Each
  `ECOMP` is a component. Equality sides are separate components;
  a bare `ECOMP` (non-equality hypothesis or conclusion) is one component.
  A component that is just a variable is *not matchable* (it would match every
  candidate). Instead, lemma elaboration checks that the variables occurring
  in the matchable (non-variable) components cover all the quantified
  variables; otherwise the lemma could never be fully instantiated and an
  error is reported. This covers variables that occur nowhere, and variables
  that occur only as bare-variable components (e.g. `x == f y` fails for `x`).
  Top-level `||` or `not` are ordinary `ECOMP`s, not errors. Lemmas outside
  the grammar (an equality side that is itself an `==`, `<=>`, `=>` or `&&`)
  produce an informative error, as do lemmas failing the coverage check (see
  G3 examples).
* Q4 clarified: a component is either matched or not matched; independently,
  its variables may be fully or partially instantiated by matches of other
  components. Ordering constraints are kept per matched component (those of
  the candidate matched with it) and combined into the lemma's ordering
  constraints once the lemma is fully instantiated (see Step E).

### Open questions (answered by the assumptions above if no feedback)
* Q1. Should `<=>` (PIff) conclusions be treated as equalities? (assumed no)

  Answer: Yes, they can be treated as equalities.

* Q2. Should lemmas with several conclusions (conjunction `C1 && C2`) be split
  into one lemma per conjunct? (assumed yes, at conversion time, hypotheses
  copied)

  Answer: Conjunctions in hypotheses might also be split in separate hypotheses.

* Q3. Is the same pending lemma allowed to be completed by candidates from
  *different* subtyping constraints? (assumed no: scope is one `SubcId`)

  The PLE implementation is structured so candidates of different constraints
  are allowed when the candidates are derived from expressions shared among the
  constraints.

* Q4. Ordering constraints for a candidate matched to a hypothesis: the
  spec's `refine c E1 C[...]` treats `E1` as source and the new component as
  target. For components with several unified sources we take `union`.
  Confirm that components not derived from any candidate (only possible when
  no component unified yet) cannot exist, since a pending lemma always has
  >= 1 unified component.

  Answer: The question is unclear. A component can be matched or not matched.
  And a component can have all or some of its variables instantiated by the
  matching done with other components of the same lemma. I updated the prompt
  to use the term "match" instead of "unify" for accuracy.

## 1. Architecture

Introduce a *lemma-driven candidate engine* in a new module
`liquid-fixpoint/src/Language/Fixpoint/Solver/Lemmas.hs`, next to `Rewrite.hs`
(add it to `other-modules`/`exposed-modules` of liquid-fixpoint's cabal file).
The lemma types, the state, the index and their operations (everything below)
live in `Lemmas.hs`. It imports the generic REST pieces from `Rewrite.hs`
(`matchExpr`, `subExprs`, `convert`, `ordConstraints`), which stays free of
lemma state; `getRewrite` is removed from `Rewrite.hs` once the engine
replaces it (F1). `PLE.hs` holds the `LemmaState` inside its own state and
calls the operations.

```haskell
data Polarity = Pos | Neg

data Component = Component { cmpPath :: ComponentPath, cmpExpr :: Expr }
  -- an ECOMP of the lemma grammar; the path records whether it sits in a
  -- hypothesis (index) or the conclusion, and whether it is a side (L/R) of
  -- an equality or a whole boolean component

-- Lemma ::= forall vars. bexp, normalized to hypotheses and conclusions
-- (implications are flattened, '&&' split), over ECOMPs
data LemmaBody
  = LImp LemmaBody LemmaBody
  | LAnd LemmaBody LemmaBody
  | LEq  Component Component      -- ECOMP == ECOMP or ECOMP <=> ECOMP
  | LAtom Component               -- any other ECOMP

data Lemma = Lemma
  { lmVars  :: [Symbol]
  , lmHyps  :: [LemmaBody]
  , lmConcl :: LemmaBody
  }

-- A candidate expression itself lives in PLE's `icCands` (see below); the
-- engine only attaches the metadata it needs.
data Candidate oc = Candidate { cdExpr :: Expr, cdPol :: Polarity, cdOC :: oc }

data PendingLemma oc = PL
  { plLemma   :: Lemma
  , plSubst   :: Subst            -- partial instantiation
  , plMatched :: [(Component, Candidate oc)]
  }

-- Index key: the top-level operation of a component or candidate.
-- Bare variables have no key (they are never matched).
data HeadKey
  = HKApp Symbol Int              -- function/measure application: name, arity
  | HKOp  Bop | HKRel Brel        -- arithmetic / relational operator
  | HKBool BoolOp                 -- ||, not, ite, ... (other boolean heads)
  | HKLit | HKOther ...
  | HKWild                        -- pattern headed by a quantified variable
                                  --   (e.g. `f x` with `f` quantified)

headKey :: [Symbol] -> Expr -> Maybe HeadKey
```

### State and index

```haskell
data LemmaState oc = LemmaState
  { lsLemmas       :: [Lemma]                       -- the lemmas in scope
  , lsPending      :: HashMap HeadKey [PendingLemma oc]
      -- index: a pending lemma is stored under the head key of each of its
      -- *unmatched, matchable* components (so it appears once per key)
  , lsPendingSeen  :: HashMap PendingKey (PendingLemma oc)  -- dedupe pending lemmas
  , lsInstantiated :: HashMap InstKey (InstLemma oc) -- instantiated lemmas: hypotheses,
                                                    --   conclusion, ordering constraints
  , lsInstEqs      :: HashMap Expr [InstKey]        -- index of instantiated lemmas whose
                                                    --   conclusion is an equality, by each
                                                    --   (fully instantiated) side
  , lsCandInfo     :: HashMap (Expr, Polarity) oc   -- metadata only, see below
  , lsMaxPending   :: Int                           -- statistic
  }
```

Candidates are *not* duplicated in the engine. PLE already keeps the candidate
expressions in `icCands` (`HashMap ExScope (HashSet Expr)`, filled by `updCtx`
and revisited by `evalCandsLoop`). The engine reads candidates from there:
`addCandidate` is called for each candidate of `icCands` that the engine has
not processed in this scope, and candidates produced by lemma emission (D2) are
inserted into `icCands`, so PLE also unfolds them like any other candidate.
`addCandidate` is idempotent (a repeated candidate only reproduces pending and
instantiated lemmas whose keys are already known), so no separate "seen
candidates" set is required. The only extra information is per candidate
polarity and ordering constraints, which `icCands` does not record. It is kept
in `lsCandInfo` keyed by `(expr, polarity)`; initial candidates (from the
goal and hypotheses) have constraints `top`. B2 decides whether to extend the
element type of `icCands` instead of using a side table.

Lookup operation (`O(bucket)` thanks to the index):
* `pendingFor :: HeadKey -> Polarity -> LemmaState oc -> [(PendingLemma oc, Component)]`
  returns the pending lemmas that have an unmatched component with that head
  key and whose polarity rules admit the candidate's polarity. A lookup for
  `k` also returns the `HKWild` bucket.

There is deliberately no reverse lookup (candidates by head key). Components
are present from the start (root pending lemmas), and every pending lemma
derived from them is indexed too, so a candidate arriving later is matched
against all of them, including those built from earlier candidates. A lemma
matched with `{(c1, comp1), (c2, comp2)}` is thus reached whichever of `c1`,
`c2` arrives first; the other path produces the same `PendingKey` and is
deduplicated (merging ordering constraints, see below).

Equality of lemmas (for dedupe) and collisions:
* `PendingKey = (lemmaId, [(Symbol, Expr)] sorted subst, set of matched component paths)`.
  Variable names in a lemma are fixed, so no alpha-renaming is needed. Two
  pending lemmas with the same key produce the same instantiations later; they
  can differ only in the ordering constraints of their matched components.
  When a pending lemma is produced a second time, the stored one is updated
  component by component: for each matched component keep the *weaker* of the
  two ordering constraints (`a` is weaker than `b` when
  `notStrongerThan a b`); when neither is weaker than the other, use their
  `union`. If the merge changes something, the pending lemma is updated in
  the state (the index holds the same entry) and re-processed, since weaker
  constraints might admit instantiations that were rejected before.
* `InstKey` = the instantiated formula `(H0 => ... => C)[s]` after
  normalization (hypotheses/conjuncts sorted). Different matches can produce
  the same formula. The formula is added to the PLE output and sent to the
  SMT solver only the first time; later collisions never resend it. The
  ordering constraints of the lemma only decide whether to keep producing
  candidates from it. On a collision they are merged with the same criterion
  (the weaker one, or the `union` if neither is weaker). When the merge is
  weaker than the stored constraints, the lemma's unmatched components are
  (re)offered as candidates under the new constraints: their entries in
  `lsCandInfo` are updated (merged the same way), and any candidate whose
  info changed is passed through `addCandidate` again so the pending lemmas
  matching it pick up the weaker constraints.

### Lifecycle of a pending lemma

1. *Initialization.* For each lemma `L` in scope the state starts with a root
   pending lemma `PL L {} []` (empty substitution, nothing matched), indexed
   under the head key of every matchable component. All lemmas therefore start
   as pending.
2. *Adding a candidate `c`* (polarity `p`, constraints `oc`, recorded in
   `lsCandInfo`; the expression itself is already in `icCands`). For each
   `(pl, comp)` in `pendingFor (headKey c) p`, try
   `matchPartial (plSubst pl) (cmpExpr comp) c`. On success create
   `pl' = pl { subst = su', matched = (comp, c) : matched }`.
   The original `pl` is *kept*: the same component can later match a
   different candidate. Therefore pending lemmas are only ever added, never
   consumed by matching (they are dropped only at the end of the PLE run for
   the shared state).
3. *Registering `pl'`.* If its key is in `lsPendingSeen`, merge the ordering
   constraints per component as described above. Otherwise add it to
   `lsPendingSeen` and to the index
   under its remaining unmatched components, and update `lsMaxPending`.
   The same candidate `c` is then retried against the new `pl'` only (not
   against older candidates), because one candidate may match two components of
   one lemma (e.g. `f a` against both sides of `f x == f y`, giving
   `x = y = a`). Termination: each step adds a new, deduplicated pending
   lemma with strictly more matched components or stops, and the number of
   candidates is bounded by the ordering constraints (E).
4. *Full instantiation.* If `subst pl'` binds every quantified variable, `pl'`
   leaves the pending state (nothing more can be bound by further matches). It
   is instantiated and `InstKey`-checked against `lsInstantiated`. If new, it
   is emitted: added to the PLE output and sent to the SMT solver as the
   implication `(H0 => ... => C)[s]`. If it has an equality conclusion
   `l == r` (or `<=>`), it is also registered in `lsInstEqs` under `l` and `r`
   so that `evalREST` can use it as a conditional rewrite (see
   "Conditional rewrites"). If already known, it is not sent again; only its
   ordering constraints are merged (see above). In both cases, when the
   lemma's ordering constraints are satisfiable, its unmatched components are
   added as candidates to `icCands` (or their `lsCandInfo` is updated), which
   re-enters step 2.
5. *End.* The state is discarded together with the other PLE state; only its
   statistics (max pending) survive.

### Conditional rewrites from instantiated equality lemmas

`evalREST` must keep rewriting candidate subexpressions with equality lemmas,
now also when the lemma has hypotheses. `getRWs` (in `PLE.hs`) is extended to
consult `lsInstEqs` in addition to `getRewrite` for the not-yet-instantiated
`AutoRewrite`s (which the engine eventually replaces, F1). For each
subexpression `subE` of the last expression of the REST path:

1. Look up `subE` in `lsInstEqs` (exact match: both sides are fully
   instantiated, so this is a hash lookup and no matching is needed).
   Equalities are bidirectional: a lemma registered under `l` rewrites `l` to
   `r` and the one registered under `r` rewrites `r` to `l`.
2. Check the hypotheses `H_i[s]` of the lemma with the SMT solver, through the
   same `isValid`/`isRWValid` (the existing `RWArgs` field, backed by
   `isValid cacheRef`). Only if *all* hypotheses are valid is the rewrite
   produced.
3. As today, the REST ordering check applies to every step:
   `refine c subE subE'` on the path constraints, and the result is dropped
   by `allowedRW`/`passesTerminationCheck` if unsatisfiable. These are the
   constraints of the *path*, unrelated to the lemma's own ordering
   constraints (which only decide whether the unmatched components become
   candidates).

If some hypothesis is not (yet) valid, the rewrite is not produced, but the
instantiated lemma stays in the state. It is tried again the next time
`evalREST` visits an expression that contains `l` or `r`. This is how
`evalCandsLoop` works for unfoldings: it re-evaluates all candidates on each
iteration as long as new facts (assumptions, equalities) have been emitted to
the SMT solver, and a new iteration is guaranteed whenever new facts were
emitted (that is when a hypothesis could have become valid). `isValid` only
caches `True` answers, so an invalid hypothesis is queried again on later
iterations and never stuck as `False`. The REST explored-terms cache
(`ExploredTerms`) must not suppress the retry: terms whose rewrite was skipped
only because of an invalid hypothesis must not be marked as exhaustively
explored (task D3 checks this).

Core operations:
* `matchTargets :: Lemma -> [(Component, [Polarity], Maybe HeadKey)]` -
  which pieces of the lemma can match which polarity, and under which key they
  are indexed. Bare-variable components are excluded.
* `addCandidate :: Candidate oc -> LemmaState oc -> SmtM (LemmaState oc, [Emission oc])`
  runs steps 2-4 to a fixed point.
* `matchPartial :: [Symbol] -> Subst -> Expr -> Expr -> Maybe Subst`
  (extends an existing substitution; consistent with it).
* `emit :: PendingLemma -> SmtM (Maybe Emission)`: fully instantiated lemma ->
  either a rewrite (equality conclusion) or an implication plus new
  candidates for the unmatched components.
* Ordering (as in the prompt): the ordering constraints of a lemma are the
  `union` of the refinements of its matched components:
  `union_i (refine c_i E_i T[...])`, where `E_i` is the candidate matched with
  component `i`, `c_i` its constraints (the merged ones described above) and
  `T[...]` the instantiated target: for a lemma whose hypotheses were
  matched it is the conclusion `C[...]`, and for one matched with some
  hypotheses and the conclusion it is each remaining hypothesis `H[...]`
  (the constraints are computed per unmatched component, with the same
  matched sources). A component matched with a subexpression of a
  candidate uses the constraints of that candidate and ignores the context
  of the subexpression. The unmatched components are admitted as candidates
  iff these constraints are satisfiable (`isSat`). `union` accepts the
  orderings accepted by either input, so it is no stronger than either one.

`evalOne` in `PLE.hs` is extended: besides running REST on the expression `e`,
the candidates derived from the constraint (goal and hypotheses) seed the
engine. Plain equalities are not a separate path: they are lemmas with one
equality conclusion and no hypotheses; once matching one side binds all
variables, the instantiated equality is registered and `evalREST` rewrites
with it (no hypotheses to check).

`AutoRewrite` is generalized (new type `AutoLemma` or extended record) to carry
`[Symbol]` vars, hypotheses and conclusion. The serialization (`autoRWToFix`,
`Store`, `NFData`, `Hashable`, fixpoint parser if any) is updated accordingly.

Statistics: add a counter for the maximum number of pending lemmas observed to
the liquid-fixpoint stats record (see `Types/Statistics`/`Solver/Stats`), and
report it with the other stats.

Cross-constraint sharing: pending lemmas live in the PLE state that is shared
across constraints, keyed by the shared expressions their matches derive from,
following the existing sharing of PLE equations.

## 2. Incremental steps

Each step ends with a green `scripts/tests/test_plugin.sh` (subset) and a
passing liquid-fixpoint test run.

### Step A - Data model and parsing of lemmas (no behaviour change)
A1. Add `Lemma`, `LemmaBody`, `Component`, `Polarity` types plus
    `lemmaFromExpr` that parses `forall xs. bexp` following the component
    grammar (`=>`, `&&`, `==`, `<=>`; any other expression is an `ECOMP`),
    splitting conjunctions in hypotheses and conclusions. It returns an error
    naming the offending subexpression when the grammar is violated. Unit tests.
A2. Extend `AutoRewrite` to carry hypotheses and a general conclusion (the
    `Lemma` body). A smart constructor `mkEqRewrite` builds the plain-equality
    lemma for convenience; both directions are no longer generated separately
    since each side is a matchable component. Update instances and `autoRWToFix`.
A3. Update `makeRewriteOne` / `canRewrite` in `ToFixpoint.hs` to produce the
    general lemma for any lemma shape; remove the "free variables of one side
    must be a subset of the other" restriction.
    Informative errors (during renaming/lemma elaboration) for the unhandled
    lemmas listed in the prompt: non-component equality sides, and failure of
    the coverage check (the variables of the matchable, non-variable components
    must include all quantified variables; bare-variable components are not
    matchable), replacing the silent drop.

### Step B - Polarity-aware candidate extraction
B1. Adapt `subExprs` in `Rewrite.hs` so it also provides polarities, instead of
    adding a separate subexpression function. Candidates carry a polarity and
    the context-rebuilding function that `subExprs` already provides (needed
    to rewrite a subexpression in place, see D3). Proposed shape:

        type SubExpr = (Expr, Polarity, Expr -> Expr)
        subExprsPol :: Polarity -> Expr -> [SubExpr]
        subExprs    :: Expr -> [(Expr, Expr -> Expr)]   -- projection, same
                                                        -- results as today

    so existing callers (`getRWs`, the old `getRewrite` path) keep working
    unchanged. Polarity rules, implemented in each case of `subExprs'`:
    * `PNot e`: operand has the flipped polarity;
    * `PImp a b`: `a` flipped, `b` kept;
    * `PAnd`/`POr`: operands keep the polarity;
    * `PIff a b`: operands appear in *both* polarities (once per polarity);
    * `PAtom`, `EBin`, `EApp`, `ECst`, `ELet`, `EIte` and other non-boolean
      subexpressions inherit the polarity of their parent.
    The current `subExprs'` does not descend into `PNot` and only into the
    condition of `EIte`; check whether that is intentional for REST (PLE
    rewrites) before changing it. If it is, the candidate extraction needs
    `PNot` (and `EIte` branches) while rewriting keeps the current traversal,
    which is why the polarity-aware version is parameterised. Tests: golden
    list for `x < y => not (member k m)`, `<=>`, nested measures, and a check
    that `subExprs` results are unchanged for the existing traversal.
B2. Provide the candidates to the engine from PLE's existing `icCands`
    (do not keep a second set of candidate expressions). Decide how polarity
    and ordering constraints are attached: preferred is the `lsCandInfo` side
    table keyed by `(expr, polarity)`; alternative is extending the element
    type of `icCands`. Candidates from different constraints are shared
    because `icCands` is shared per `ExScope`. Expose `getCandidates`.

### Step C - Partial matching
C1. `matchPartial` extending a given substitution; consistency check on
    already bound vars; reuse `matchExpr` internals.
C2. `PendingLemma` creation from the lemma on first match against any
    admissible component (polarity rules in the spec):
    * equality in conclusion: either side, any polarity;
    * equality in a hypothesis: either side, `Neg` only;
    * non-equality conclusion: whole conclusion, `Pos` only;
    * non-equality hypothesis: whole hypothesis, `Neg` only.
C3. Lemma state and index in `Lemmas.hs`: `HeadKey`/`headKey`, `LemmaState`,
    `PendingKey`/`InstKey` with their dedupe and collision merging (hashable,
    normalized; weaker-or-union rule for ordering constraints), root
    pending lemmas for every lemma, and the lookup `pendingFor`.
C4. `addCandidate`: the worklist of the lifecycle (match the candidate against
    indexed pending lemmas, register new pending lemmas, retry the same
    candidate against them). Lemmas with uninstantiated variables stay pending.
    Record the maximum number of pending lemmas in the liquid-fixpoint stats.
    Result must not depend on the order in which candidates arrive.

### Step D - Emission and new candidates
D1. Full instantiation check; instantiate `(H0 => ... => C)[s]`, add it to the
    PLE output as an assumption, and also send it to the SMT solver during
    PLE so that further unfoldings/rewrites can be found. Register
    instantiated equality lemmas in `lsInstEqs`.
D2. Non-matched components become new candidates with the polarity given by
    their location in the lemma (hyp of lemma => `Pos` when the lemma is used
    backward / goal; conclusion => `Neg` when forward). Document the table in
    code.
D3. Conditional rewrites in `evalREST`: `getRWs` consults `lsInstEqs`; a
    subexpression equal to a side of an instantiated equality lemma is
    rewritten to the other side when all hypotheses are valid (SMT check) and
    the REST ordering check passes. Lemmas with invalid hypotheses stay in
    the state and are retried on later `evalCandsLoop` iterations. Make sure
    `ExploredTerms` does not mark a term as explored when a rewrite was skipped
    only because of an invalid hypothesis.

### Step E - Ordering constraints
E1. Implement the lemma ordering constraints (`union` of `refine c_i E_i T[...]`
    over matched components) and the merge of constraints on collisions
    (`mergeOC`: weaker of the two by `notStrongerThan`, else `union`), used
    for pending lemmas (per component) and instantiated lemmas (constraints
    only; the formula is never resent to the solver, and `lsCandInfo` of the
    unmatched components is updated). Gate the
    admission of new candidates with `isSat` (reusing the cached
    `OCAlgebra`).
E2. Termination tests: lemma that would loop (e.g. `member x m => member x
    (f m)`), verify the sequence stops.

### Step F - Integration
F1. Wire engine into `evalOne`/`evalREST` loop with fixpoint iteration until
    no new candidates; `getRewrite` is subsumed by the engine (rewrites come
    from `lsInstEqs`, D3).
F2. Config flag (e.g. `--rest-side-conditions`, default on once stable) for
    safe rollout; benchmark against `tests/benchmarks` for regressions.

### Step G - Tests, errors and docs
G1. Positive tests in `tests/pos` (`ReWriteSide*.hs`): lemmas 2 and 3 from
    the spec (maps), multiple hypotheses, conjunctions split, partial matching
    across several candidates, matching across constraints, backward use on a
    goal, forward use on a hypothesis, one test per aspect.
G2. Negative tests in `tests/neg`: polarity misuse must not prove the goal;
    unsatisfiable side condition.
G3. Error tests in `tests/errors`: informative messages for malformed lemmas,
    one test per case in the "Unhandled lemmas" section of the prompt:
    (1) an equality side that is not a component (`l1`-`l3`), (2) the coverage
    check failing: a quantified variable occurring in no matchable component
    (`l4`, `l5`), or occurring only in bare-variable components (`l6`, `l7`,
    and `x == f y`). Each message names the lemma and the
    offending subexpression/variable. Also add positive tests for the "Not
    errors" cases (`a || b`, `not (..) => ..`, `f x == g y`, split
    conjunctions). Update `ReWrite5`/`ReWrite7` expectations if message text
    changes.
G4. Update existing rewrite tests that relied on the old restrictions.
G5. Update `docs/mkDocs/docs/specifications.md` ("Rewriting" and
    "Limitations"): lemma shapes, side conditions, polarity, partial
    matching, termination caveats, remaining limitations.
G6. `CHANGES.md` entry.

## 3. Coding prompts per task

**A1.** "In `liquid-fixpoint/src/Language/Fixpoint/Solver/Lemmas.hs` (new module,
next to `Rewrite.hs`; register it in the cabal file) add
`Polarity`, `Component`, `Lemma`, `LemmaBody` and `lemmaFromExpr :: [Symbol] -> Expr ->
Either Error Lemma` following the component grammar (`bexp := bexp => bexp |
ECOMP <=> ECOMP | bexp && bexp | ECOMP == ECOMP | ECOMP`), splitting top-level
conjunctive conclusions and hypotheses. Add `isEquality :: Expr -> Maybe (Expr, Expr)` recognising `==` and `<=>`.
Tests: new tasty cases in `liquid-fixpoint/tests` for nested implications,
conjunction conclusions, bare components, equality / non-equality detection,
and grammar violations.
Integration: not yet used by callers."

**A2.** "Change `AutoRewrite` in `Types/Constraints.hs` to
`{ arVars :: [Symbol], arHyps :: [Expr], arConcl :: Expr, arArgs :: [SortedReft] }`,
and provide `mkEqRewrite args lhs rhs` for the old shape. Update `Store`,
`NFData`, `Hashable`, `autoRWToFix` and all uses (`Rewrite.getRewrite`,
`PLE.hs`, `ToFixpoint.hs`). Tests: existing tests must pass, except those
encoding the old variable restriction (update them deliberately, e.g.
`ReWrite7`) (run
`ReWrite*.hs` in tests/pos and tests/errors)."

**A3.** "In `ToFixpoint.makeRewriteOne` build lemmas for any shape using
`lemmaFromExpr` from the lemma's `SpecType`: refinement-typed args become
hypotheses, result refinement the conclusion. Emit a `Warning`/`Error` with
the lemma name and reason when the coverage check fails (a quantified
variable occurs in no matchable component; bare-variable components are not
matchable). Tests: tests/errors case with the
exact expected message."

**B1.** "In `Rewrite.hs` extend `subExprs`/`subExprs'` (and `subs`) with a
polarity: add `subExprsPol :: Polarity -> Expr -> [(Expr, Polarity, Expr -> Expr)]`
and define `subExprs = map (\(e,_,f) -> (e,f)) . subExprsPol Pos` so current
callers are untouched. Rules: `PNot` flips; `PImp` flips the antecedent;
`PAnd`/`POr` keep; `PIff` yields both polarities; non-boolean subterms inherit
their parent's polarity. Investigate whether `PNot` and `EIte` branches should
be traversed (the current code skips them) and keep the rewriting traversal
unchanged unless existing tests show otherwise. Tests: golden lists for
`x < y => not (member k m)`, `p <=> q` and nested measures; for every result
`f e == original` (the context rebuild law, like the one documented for `subs`);
`subExprs` output equal to the old one on a sample of expressions."

**B2.** "In `PLE.hs` feed the engine with the candidates already in `icCands`
(no second candidate set), keeping polarity and ordering constraints in the
`lsCandInfo` side table (or by extending `icCands`, whichever is simpler once
the code is read). Tests: unit test on `getCandidates`; candidates shared across constraints of the same
scope are processed once."

**C1.** "Implement `matchPartial vars su pat e :: Maybe Subst` extending `su`;
fail on conflicting bindings; only variables in `vars` are bindable. Tests:
property tests (consistent extension, idempotence), conflict case."

**C2.** "Implement `initialPending :: Lemma -> Candidate oc -> [PendingLemma oc]`
following the polarity table in section 0/1. Tests: one test per table row,
including rejection of wrong polarity."

**C3.** "In `Lemmas.hs` define `HeadKey`, `headKey` (Nothing for bare
variables, `HKWild` for patterns headed by a quantified variable), `LemmaState`,
`PendingKey`, `InstKey`, root pending lemmas and `pendingFor`
as described in 'State and index'. Tests: lookup returns exactly the pending
lemmas whose unmatched component has the candidate's head and admissible
polarity; wildcard bucket; dedupe of equal pending/instantiated keys; on a
collision the weaker constraints win, and the union is used when neither is
weaker."

**C4.** "Implement `addCandidate :: Candidate oc -> LemmaState oc -> SmtM
(LemmaState oc, [Emission oc])` following the lifecycle (steps 2-4): matching,
registering new pending lemmas (original kept), retrying the same candidate
against the new pending lemmas, moving fully instantiated lemmas to
`lsInstantiated`, and updating the max-pending statistic. Tests: a
three-candidate lemma completes with the same final subst in every arrival
order; a candidate matching both sides of `f x == f y`; the same candidate
added twice changes nothing; duplicates collapse; the stat is reported."

**D1.** "Implement `emit` producing an `InstLemma` (hypotheses, conclusion,
ordering constraints). Add the implication `(H0 => ... => C)[s]` to the PLE
output and send it to the SMT solver during PLE; index equality conclusions in
`lsInstEqs` by both sides. Tests: the lemma
`member x m0 => isMapSubsetOf m0 m1 => member x m1` proves
`member x m1` from `member x m0` and `isMapSubsetOf m0 m1` in `tests/pos`."

**D2.** "After emission add unmatched components as new candidates with
polarity by location. Tests: backward use: goal `member x m0` with `m00`
discovered through another candidate."

**D3.** "Extend `getRWs` in `PLE.hs` to look up each subexpression of the last
path expression in `lsInstEqs` and, for every instantiated equality lemma
found, check all its hypotheses with `isRWValid` (backed by `isValid`); if they
are all valid produce the rewrite `(subE, other side)` with the REST
constraints `refine c subE subE'`, as the existing autorewrites do. Keep
instantiated lemmas whose hypotheses are not valid so that they are retried on
later `evalCandsLoop` iterations. Do not mark a term as fully explored in
`ExploredTerms` if a rewrite was skipped because of an invalid hypothesis.
Tests (`tests/pos`): `lookup x m0 == lookup x m1` with side conditions
`member x m0` and `isMapSubsetOf m0 m1` rewrites `lookup x m0` in the goal;
a hypothesis that only becomes valid after another lemma/unfolding emits facts
is applied in a later iteration; a lemma whose hypothesis never holds does not
rewrite (`tests/neg`); the rewrite is rejected when the ordering constraints are
unsatisfiable."

**E1.** "Compute the lemma ordering constraints as `union` of `refine c_i E_i T[...]`
over matched components, implement `mergeOC` (weaker by `notStrongerThan`, else
`union`) for pending (per component) and instantiated lemma collisions, and
admit new candidates only if `isSat`. On an instantiated-lemma collision do not
resend the formula to the solver; update the `lsCandInfo` of the unmatched
components with the merged constraints and re-run `addCandidate` for those
whose info changed. Tests: unit tests with `RESTFuel`/`KBO` ordering
checking a new candidate is accepted/rejected, the three `mergeOC` outcomes,
a duplicate instantiation is sent to the solver once, and a weaker duplicate
admits candidates that the first one rejected."

**E2.** "Add `tests/pos/ReWriteSideTerm.hs` with a self-feeding lemma; assert
it terminates within the default timeout and still verifies."

**F1.** "Integrate engine into `evalOne`; loop until no new candidates/pending
lemmas; replace `getRewrite` with the engine, and check that previously
accepted lemmas yield the same rewrites on the existing tests."

**F2.** "Add CLI flag in `Types/Config.hs` and `UX/CmdLine.hs`; document it;
benchmark `tests/benchmarks` before/after (no timing regression > 10%)."

**G1-G6.** As described in Step G; each test file must contain both a verified
and (where meaningful) an unsafe counterpart.
