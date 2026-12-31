# Coinduction and Codata in LiquidHaskell

**Status:** Working design proposal

**Last modified:** 2026-12-16

## Goal and scope

Add sound support for potentially infinite data, productive corecursion, and coinductive proofs in LiquidHaskell. This addresses the difficulty of reflecting non-terminating generators such as `ones = Cons 1 ones` in a logic that assumes total definitions.

For v1, scope is **first-order algebraic codata** (such as streams and infinite trees) with direct recursion. Higher-order/negative codata and mutual coinduction are out of scope.

The `EqC1` example in `FPinProposedSyntax.hs` uses GADT-style constructor syntax and refinement-indexed values. Whether indexed or GADT-style codata are supported in v1 remains an open question. The restriction to first-order algebraic codata does not by itself settle this.

## Proposed annotations

```haskell
{-@ codata Stream a @-}
data Stream a = SCons a (Stream a)

{-@ reflect up @-}
up :: Int -> Stream Int
up n = SCons n (up (n + 1))

{-@ copredicate allPos @-}
allPos :: Stream Int -> Bool
allPos (SCons x xs) = x > 0 && allPos xs

type Proof = ()

{-@ colemma upPos :: n:{Int | n > 0} -> {allPos (up n)} @-}
upPos :: Int -> Proof
upPos n = upPos (n + 1)
```

- `codata T` targets a Haskell datatype (`TyCon`). In v1, its fields must be first-order algebraic: higher-order/negative fields such as `Input -> Stream` are excluded. A base constructor is not required; a codata type may still have one.
- `copredicate P` targets a reflected function returning `Bool`/`Prop` with at least one argument of a declared codata type. It may take multiple codata arguments and additional ordinary first-order parameters. For example, `streamEq :: Stream a -> Stream a -> Bool` expresses stream bisimulation, while `allAtLeast :: Int -> Stream Int -> Bool` expresses a parameterized stream property. It marks a greatest-fixed-point (`ν`) property, such as stream bisimulation or an infinite-trace invariant. It is not a measure. The annotation is explicit: a function can accept codata and still be an ordinary terminating function, as with `take :: Nat -> Stream a -> [a]`, which terminates on `Nat`.
- `colemma thm` targets a proof function returning `Proof` (`()`), whose postcondition contains at least one copredicate application. The postcondition may be a Boolean formula combining copredicate applications with ordinary refinement predicates, provided every copredicate occurrence is positive and continuous. Recursive proof calls are interpreted through finite-prefix induction rather than ordinary structural induction on codata.

Colemma argument refinement types remain ordinary LH preconditions. They are not subject to the positivity and continuity restrictions on colemma postconditions, and are not transformed into prefix predicates. They may use already-declared copredicates as assumptions, subject to ordinary LH refinement well-formedness and totality requirements.

## Positivity and continuity

Copredicate self-occurrences must be **positive** (monotone) and **continuous**. The same requirements apply to copredicate occurrences in colemma postconditions. Positivity and continuity are distinct requirements: positivity establishes monotonicity, while continuity is additionally needed for the finite-prefix characterization.

Positivity is determined compositionally through the predicate expression:

- Positive contexts preserve polarity.
- Negation reverses polarity.
- Implication antecedents reverse polarity; consequents preserve it.
- Nested contexts compose these polarity changes. Double negation therefore preserves positivity.
- Conjunctions and disjunctions preserve polarity.
- An implication with an ordinary antecedent containing no copredicate occurrence and a copredicate in its consequent is permitted.
- Copredicate occurrences in implication antecedents are negative and are rejected.
- Unsupported or opaque contexts must not be assumed positive.

Continuity must also be checked compositionally:

- Finite conjunctions and disjunctions preserve continuity.
- Implications with ordinary, copredicate-free antecedents preserve continuity when the copredicate occurrences in the consequent are continuous.
- Universal quantification over a domain independent of the prefix depth preserves continuity, provided occurrences remain positive.
- Existential quantification is permitted when its range is known to be finite or bounded. Unbounded existential quantification over recursive copredicate occurrences is excluded because different witnesses may satisfy successive finite approximations without any single witness satisfying the greatest-fixed-point property.
- Other quantified or opaque contexts are permitted only when their continuity can be established. Unsupported contexts must not be assumed continuous.

For colemma postconditions, the prefix transformation preserves the surrounding Boolean formula and replaces each eligible copredicate application with its corresponding prefix predicate at the same depth.

Productivity checking applies to codata producers; copredicate checking concerns monotonicity and continuity, independently of constructor guardedness or runtime termination.

## **Codata representation**

A codata declaration targets an existing Haskell datatype. Its representation in Liquid Fixpoint must not accidentally retain inductive assumptions that are invalid for potentially infinite data.

The existing `DataDecl` mechanism should be investigated to determine whether it can represent codata without requiring inductive grounding or well-foundedness. A `SortDecl`-style representation is one possible alternative, but this is an architectural question rather than a settled design decision.

If an LF extension is necessary, it should provide generic functionality useful independently of LiquidHaskell. Coinductive semantics, productivity checking, and colemma reasoning should remain in the LiquidHaskell frontend.

## **Codata and recursive-call checking**

A codata declaration identifies potentially infinite data and removes inductive grounding requirements that do not apply to it:

- A base/terminating constructor is not required.
- Inductive well-foundedness obligations such as generated decreasing `autolen` metrics do not apply to the codata type.
- Recursive calls guarded by a constructor of the codata type contribute to productivity rather than requiring an ordinary termination metric.

This must **not** disable termination checking for an entire function. Recursive calls are checked according to how they make progress:

- A recursive call beneath a codata constructor is guarded only when the constructor can be exposed without evaluating that recursive call. Such calls contribute to the productivity obligation.
- Recursive calls in strict fields do not establish constructor progress, since evaluating the field may require evaluating the recursive call before exposing the constructor.
- An unguarded recursive call in a finite pre-constructor computation must satisfy ordinary well-founded termination checking. This ensures that the computation cannot postpone constructor production indefinitely.
- An unguarded recursive path that can repeat indefinitely without exposing a constructor violates productivity, even if another branch produces codata.
- Mixed recursive/corecursive definitions must satisfy both checks on their respective calls. Termination of an unguarded recursive segment does not establish productivity of subsequent guarded recursion, and guardedness does not waive termination obligations on other branches.

`FivesUp` illustrates the mixed case. Calls that skip values until the next multiple of five are unguarded and decrease the metric `4 - ((n - 1) mod 5)`. Once a multiple of five is emitted under `SCons`, the recursive call is guarded. Both termination of the unguarded segment and productivity of the guarded recursion must be established.

A definition with both guarded and unguarded recursive paths must not be accepted merely because one branch is productive:

```haskell
badMixed :: Bool -> Stream Int
badMixed True  = SCons 1 (badMixed True)
badMixed False = badMixed False
```

`badMixed` must be rejected. Its `True` branch produces constructors, but its `False` branch can recurse indefinitely without exposing one. The guarded branch must not exempt the unguarded recursive call from its termination/productivity obligations.

Conversely, `filterStream` must be rejected: its `otherwise` branch can recurse without producing a constructor, and it can skip forever on an input with no matching elements. Its unguarded recursive path cannot be established as a finite pre-constructor computation.

## **Producers, consumers, and reflection**

Productivity of a producer does not make every computation over its output terminating. A producer such as `ones = SCons 1 ones` can be valid because each recursive call is guarded. A consumer that traverses an arbitrary codata value can still diverge.

For example, `take :: Nat -> Stream a -> [a]` is an ordinary terminating function because it decreases its `Nat` argument. By contrast, consider a codata type with both `SEmpty` and `SCons`:

```haskell
slength SEmpty = 0
slength (SCons _ xs) = 1 + slength xs

ones = SCons 1 ones
```

`slength ones` does not terminate. Reflecting both definitions would allow a refinement such as `{slength ones == 0}` to contain a non-terminating computation. Codata support must not admit such a computation into LiquidHaskell's total logic; a consumer must be known to terminate over its reflected input domain.

A function consuming codata remains subject to ordinary termination checking unless its recursive calls are independently justified by a coinductive production rule. Productivity of the input does not imply termination of its consumer.

A function may consume codata while producing codata. Its recursive calls must be classified individually: calls guarded by constructors of the output codata contribute to productivity, while unguarded recursive calls must be justified by termination on finite inputs or arguments. Such calls must not permit unbounded traversal of the input before producing the next output constructor.

## **Coinduction through finite prefixes**

The proposed proof mechanism reduces coinduction to ordinary induction on a finite depth `k`:

1. For each copredicate `P`, LiquidHaskell synthesizes an indexed prefix predicate `P_prefix args k`. It retains all original arguments, including ordinary parameters and all codata arguments, and adds a natural-number depth parameter `k`. A single depth is shared across all codata arguments.
2. The prefix predicate is trivially true at `k = 0`; larger depths inspect the relevant outer codata layer(s) and recurse with a smaller `k`.
3. A `colemma` is desugared into an inductive helper proving the prefix-transformed postcondition for every `k`. Each copredicate application is replaced by its corresponding prefix predicate at the same depth, while the surrounding Boolean formula is retained.
4. The result is lifted to the original postcondition through the generalized prefix bridge (Axiom D).

For a single copredicate application, the bridge is:

`((forall k : Nat. P_prefix args k)) => P args`

For a colemma postcondition `C`, let `C_prefix k` denote the formula obtained by replacing each eligible copredicate application in `C` with its corresponding prefix predicate at depth `k`. The generalized bridge is:

`((forall k : Nat. C_prefix k)) => C`

This generalization is valid only for postconditions whose copredicate occurrences satisfy the positivity and continuity requirements above. It does not apply to arbitrary Boolean formulas.

This is the proposed route from finite observations to a coinductive property. For example, `upPos` should let users prove positivity of `up n` without manually defining indexed predicates or writing the bridge proof. Existing `TruePositives.hs` contains manual prefix proofs that illustrate this desugaring.

The soundness of the prefix bridge must be justified from the codata semantics and the construction of the prefix predicate. It must not be introduced as an unchecked axiom merely because the finite-prefix approximation has been generated. Its logical justification and representation are part of the design.

## **PLE and corecursive generators**

Non-terminating definitions are unsound in LiquidHaskell's total logic independently of PLE. PLE has a separate operational concern: unrestricted unfolding of a generator such as `ones = SCons 1 ones` can produce an infinite unfolding loop.

The proposed behavior is to withhold the bare recursive generator equation from PLE's unconditional unfolding set and expose constructor-field observations instead. For example, selector applications can reduce `hd ones` to `1` and `tl ones` to `ones`, revealing one constructor layer when demanded. General coinductive properties are handled through finite-prefix approximations.

This accounts for the difference between ordinary recursive definitions, whose case analysis can stop unfolding, and generators such as `ones`, whose definition has no case split to stop repeated unfolding.

## **Example coverage**

PR #2777 adds four groups of baseline examples, written in existing LiquidHaskell syntax. They establish current behavior against intended behavior; they do not exercise the proposed `codata`, `copredicate`, or `colemma` annotations.

| File                | Cases                         | Current LH | Intended behavior |
| ------------------- | ----------------------------- | ---------- | ----------------- |
| `TruePositives.hs`  | 10                            | Accept     | Accept            |
| `TrueNegatives.hs`  | 12 (+3 Dafny reference cases) | Reject     | Reject            |
| `FalsePositives.hs` | 7                             | Accept     | Reject            |
| `FalseNegatives.hs` | 15                            | Reject     | Accept            |

`TruePositives.hs` is especially relevant to the proposed proof mechanism: it defines indexed predicates such as `eqK`, proves properties by induction on `k`, and lifts them through bridge lemmas such as `approx`. Under the proposed annotations, examples such as `upPos` and `mapFusion` should express the same reasoning without this manual prefix boilerplate.

Representative intended rejections include:

- `filterStream`: an unguarded recursive call can skip output forever.
- `badCopredicate`: recursive occurrence under negation violates monotonicity.
- `falseStream`: an unguarded recursive proof claims `False`.
- `sink`, mutual unguarded recursion, and strict recursive fields: no productive constructor progress.

Representative intended acceptances include productive generators and coinductive proofs for `up`/`upPos`, `FivesUp`, stream mapping and fusion, merging/interleaving, bisimulation, and Moessner's construction.

`FPinProposedSyntax.hs` provides representative valid and invalid examples using the proposed annotations. It is a design sketch and is not expected to compile with the current LiquidHaskell implementation.

`expectedErrorsForFP.txt` records the corresponding expected diagnostics, including invalid colemma targets, failed finite-prefix proof obligations, and diagnostic provenance. These are illustrative expected diagnostics, not output produced by the current compiler.

The four baseline example groups and their original counts remain separate from the proposed-syntax examples. The latter supplement the baseline by showing how representative cases would use the proposed annotations.

The initial proposal keeps the coinductive proof principle in the LiquidHaskell frontend by reducing it to well-founded induction on `k`, rather than adding coinduction to SMT reasoning.

## **Diagnostic expectations**

Diagnostics should identify the failed verification obligation rather than assign a single checking mode to an entire function.

| Diagnostic           | Report when |
| -------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `Termination Error`  | An unguarded recursive call fails ordinary well-founded termination checking. This also applies to reflected consumers of codata. |
| `Productivity Error` | A codata producer cannot establish constructor progress along potentially infinite recursive paths. |
| `Copredicate Error`  | A recursive occurrence is non-positive or non-continuous, preventing establishment of monotonicity or the finite-prefix characterization. |
| `Colemma Error`      | A colemma has an invalid target, its postcondition violates positivity or continuity requirements, or its finite-prefix proof obligation cannot be established. |

These categories represent distinct obligations; they are not mutually exclusive at function level:

- **Call-level classification:** Calls beneath codata constructors undergo productivity checking only when the constructor can be exposed without evaluating the recursive call. Unguarded calls retain ordinary termination checking where a finite pre-constructor computation is expected. Mixed definitions can require both.
- **Mixed definitions:** A function may produce multiple diagnostic categories at different call sites. An unguarded recursive call that fails its termination obligation must not be accepted merely because another branch contains guarded recursion. Conversely, a valid termination metric for unguarded calls does not establish productivity of the definition.
- **Termination vs. productivity:** A productive generator does not imply that consumers of its output terminate. Conversely, finite unguarded recursion may precede a guarded recursive call. An unguarded recursive path in a producer that can repeat indefinitely without exposing a constructor is a productivity failure. A termination failure should also be reported when the same call independently violates an ordinary well-founded termination obligation.
- **Strict fields:** Recursive calls in strict codata fields do not count as guarded calls because evaluating the field may require evaluating the recursive call before exposing the constructor.
- **Copredicate monotonicity and continuity:** These concern logical positivity and continuity of recursive copredicate occurrences, independently of runtime termination or constructor guardedness. Both must be checked compositionally, including nested contexts. Unsupported or opaque contexts must not be assumed positive or continuous.
- **Colemma validity:** Invalid targets, postconditions with non-positive or non-continuous copredicate occurrences, and failed finite-prefix proof obligations are separate failure causes. Report which obligation failed. A colemma annotation does not waive termination, productivity, or copredicate obligations. Argument refinement types remain ordinary LH preconditions and are checked under the usual LH rules; they are not prefix-transformed.
- **Diagnostic multiplicity:** Multiple obligations may fail within one function, and each should be reported. Avoid duplicate diagnostics for the same underlying failure; suppress cascading errors caused solely by an already-rejected obligation.
- **Diagnostic provenance:** Failures originating in generated prefix helpers should be associated with the originating colemma and its postcondition. Where available, diagnostics should also identify the failed proposition in the original copredicate. Generated expressions may be shown as supplementary debugging context, but diagnostics should not require translating every generated expression back into a user-written subterm.
