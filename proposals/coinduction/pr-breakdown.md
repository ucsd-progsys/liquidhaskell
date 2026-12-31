# Coinduction Implementation — PR Breakdown

## PR 1 — Syntax and Specification Plumbing
- Parse `codata`, `copredicate`, and `colemma`.
- Carry annotations through `BareSpec`, `TargetSpec`, and `GhcSpec`.
- Add parser and specification tests.
- No change to verification semantics yet.

## PR 2 — Codata Representation
- Investigate and implement codata representation in the LH/LF pipeline.
- Ensure codata does not inherit inductive grounding or well-foundedness assumptions.
- Resolve whether existing `DataDecl` machinery is sufficient or a generic LF extension is needed.
- Add representation tests.

## PR 3 — Copredicate Validation and Positivity
- Validate copredicate targets and types.
- Implement compositional positivity checking.
- Handle negation, implication, and nested polarity changes.
- Reject unsupported opaque contexts.
- Add positive and negative tests.

## PR 4 — Recursive Call Guardedness Analysis
- Identify recursive call sites in Core.
- Classify calls as constructor-guarded or unguarded.
- Account for strict fields and constructor exposure.
- Add tests for guarded, unguarded, and mixed recursion.

## PR 5 — Productivity and Termination Integration
- Integrate guarded calls with productivity checking.
- Retain ordinary termination checking for unguarded calls.
- Support finite unguarded recursion before productive recursion.
- Keep codata consumers subject to ordinary termination checking.
- Test producers, consumers, mixed recursion, and mutual recursion rejection.

## PR 6 — Reflection and PLE
- Prevent unrestricted unfolding of corecursive generator equations.
- Preserve observations through constructors and selectors.
- Test destructor observations with PLE enabled and disabled.

## PR 7 — Finite-Prefix Predicate Generation
- Generate indexed prefix predicates for copredicates.
- Handle depth zero and recursive observations at decreasing depth.
- Support predicates over multiple codata arguments.
- Establish the soundness requirements for the finite-prefix bridge.
- Test generated predicates against manual prefix constructions.

## PR 8 — Colemma Checking and Desugaring
- Validate colemma targets and postconditions.
- Introduce the finite depth parameter.
- Desugar colemma proofs into terminating finite-prefix induction.
- Apply the finite-prefix bridge to establish the copredicate.
- Test valid proofs, invalid proofs, and ordinary recursive lemmas.

## PR 9 — Diagnostic Provenance
- Associate generated proof failures with the originating colemma and postcondition.
- Report the relevant copredicate proposition and source location where available.
- Report independent failures without duplicates.
- Suppress cascading diagnostics caused solely by an earlier failure.
- Add diagnostic regression tests.

## PR 10 — Additional Examples
- Add broader examples only where they exercise distinct supported capabilities.
- Consider fusion, merging/interleaving, bisimulation, and Moessner's construction.
- Keep each example within the established v1 scope.

## General
- Each PR includes focused tests and relevant documentation updates.
- LF changes to be kept generic; coinductive semantics remain in LiquidHaskell.
- Deferring higher-order/negative codata fields, mutual productive corecursion, mutual colemmas, and unrestricted recursive predicates.
