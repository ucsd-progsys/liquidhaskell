copilot --resume=8e9424d9-cfab-4608-9b35-93da1c88a75d

I need help making a plan to generalize automatic applications of lemmas
in LiquidHaskell. The goal is to allow lemmas with side conditions to be
applied automatically, while ensuring that the rewriting process terminates.

LiquidHaskell is integrated with rest-rewrite to allow rewriting
terms while ensuring termination.

rest-rewrite allows to determine whether a sequence of terms has
an order where the sequence is non-increasing.
While constructing the sequence, we can use rest-rewrite to determine if
such an order exists, and stop when the order is missing.

In PLE, this is used to automatically apply lemmas with equalities.
For instance, a lemma of the form

    1) forall x. A x == B x

can be used to rewrite a term of the form `A t` into `B t`.

One of the limitations of the current implementation is that it doesn't allow
side conditions in the lemmas, or lemmas without equalities. For instance,

    2) forall x m0 m1.
        member x m0 => isMapSubsetOf m0 m1 => lookup x m0 == lookup x m1

    3) forall x m0 m1.
        member x m0 => isMapSubsetOf m0 m1 => member x m1

However, the applications of the lemmas are still possible to express as a
sequence of terms, and the existence of a non-increasing order can be determined
by rest-rewrite.


## Design considerations

### Polarity of candidates

Equalities are bidirectional. It doesn't matter if we are rewriting
a goal or an hypothesis. The result of the lemma application produces
potentially useful information in both cases. This is not the case for
implications, where the polarity of the candidate expressions matters.
For instance, if our goal is to prove `member x m0`, it doesn't make
sense to apply lemma 3 in the forward direction, to derive something
from it.

We would want instead to apply lemma 3 in the backward direction, to
maybe prove next `member x m00` and `isMapSubsetOf m00 m0` for some
map `m00` that needs to be discovered.

Conversely, if our hypothesis is `member x m0`, then we do want to apply
lemma 3 in the forward direction, to derive `member x m1` for some map
`m1` that is a supermap of `m0`.


### Unification of variables

We consider a lemma schema of the form

    forall x y z. H0 => H1 => C

The implementation should allow any number of hypotheses, and any number of
variables.

It needs to instantiate the variables `x`, `y`, and `z` before we can communicate
the application to the solver as `(H0 => H1 => C)[x:=E1, y:=E2, z:=E3]`.

So far, rest-rewrite accomplishes this by matching the variables on one side of
an equality, and then using the matching to instantiate the other side. All
the variables in the lemma have to be instantiated with a single matching.

A first generalization is to allow matching of only a subset of the
variables. With subsequent mathings instantiating the remaining variables.

Whenever the candidate expressions can be matched with either side of an
equality lemma, the instantiated variables are recorded, and the partially
instantiated is kept in reserve until other candidate expressions allow further
mathing with other parts of the lemma.

When the lemma is fully instantiated, it is sent to the SMT solver.

When the equality is in the conclusion of the lemma, the sides can be matched
with candidates of any polarity.

When the equality is in the hypotheses of the lemma, the sides can only be
matched with candidates of negative polarity (i.e. hypothesis in our
environment).

When there is no equality in the conclusion of the lemma, the whole conclusion
can be matched with candidates of positive polarity (i.e. our goal).

When there is no equality in the hypotheses of the lemma, the whole hypotheses
can be matched with candidates of negative polarity.


### Candidate expressions

When analyzing subtyping constraints, candidate expressions start containing the
expressions in the goal and the hypotheses. Any subexpressions of a candidate
are also candidates, although the polarity might vary.

When a lemma is fully instantiated, and the conclusion is an equality, the
candidate is rewritten the same as REST does today.

When a lemma is fully instantiated, and the conclusion is not an equality, the
non-matched parts of the lemma are added as candidate expressions with the
polarity corresponding to their location in the lemma.


### Ordering constraints

A newly emitted lemma needs to be given ordering constraints. When the ordering
constraint of a lemma are satisfiable, the unmatched components can be added as
new candidate expressions.

The ordering constraints of a lemma are computed as the union of the refinements
of the matched components.

For instance, if `E1` and `E2` are candidates that matched with hypothesis
`H0` and `H1`, then the ordering constraints of the lemma are

    union (refine c1 E1 C[...]) (refine c2 E2 C[...])

`[...]` denotes the instantiation of the variables in the lemma, and `c1` and
`c2` are the ordering constraints of the candidates `E1` and `E2`.

Conversely, if `E1` and `E2` were matched with the hypothesis `H0` and the
conclusion `C`, then the ordering constraints of the lemma are

    union (refine c1 E1 H1[...]) (refine c2 E2 H1[...])

When a component is matched with a subexpression `E1` or `E2` of a candidate,
the ordering constraints are computed just as described in previous paragraphs
for full expressions. Tthat is, ignoring the context in which they appear for
the sake of the ordering constraints computation.

### Components

A lemma is assembled from components. They can be boolean or non-boolean
expressions, and each component can be matched with candidates to instantiate
variables of the lemma. In the following grammar, `ECOMP` stands for a
components. Any expression with a top level operation other than `==`, `=>`,
`<=>`, or `&&` is considered a component.

    lemma := forall var* . bexp
    var := x | y | z | ...
    bexp := bexp => bexp
          | ECOMP <=> ECOMP
          | bexp && bexp
          | ECOMP == ECOMP
          | ECOMP

### Unhandled lemmas

Here are lemmas that would produce errors under the plan, with `member`,
`lookup` and `isMapSubsetOf`.

#### 1. An equality side that is not a component

```haskell
{-@ l1 :: x:_ -> y:_ -> z:_ -> { (x == y) == z } @-}      -- side `x == y` is an equality
{-@ l2 :: x:_ -> y:_ -> { (member x m && p y) == q y } @-} -- side contains `&&`
{-@ l3 :: x:_ -> y:_ -> { (p x => q x) <=> r y } @-}       -- side contains `=>`
```
`==` and `<=>` need components on both sides, and a component can't have `==`,
`<=>`, `=>` or `&&` at the top. The error would name the offending
subexpression, e.g. `x == y`, and the lemma.

#### 2. A quantified variable that occurs in no component

```haskell
{-@ l4 :: x:_ -> y:_ -> { f x == g x } @-}      -- `y` is never used
{-@ l5 :: x:_ -> y:_ -> { p x => q x } @-}      -- `y` is never used
```
`y` could never be instantiated, so the lemma would stay pending forever. The
error would name `y` and the lemma. Under the plan this is an error rather
than a silent drop. The related-looking `{ x == x }` is not an error, only
useless.

#### 3. A bare-variable component

```haskell
{-@ l6 :: p:Bool -> { p => q } @-}   -- hypothesis `p` is just a variable
{-@ l7 :: x:_ -> y:_ -> { x == y } @-}   -- both sides are bare variables
```
A bare variable matches every candidate, so it would pile up pending lemmas
without bound. These should be reported as errors.

#### Not errors

`{ a || b }` and `{ not (member x m) => p x }` are valid components. So are
`{ f x == g y }` with variables on both sides (now allowed)
and `{ member x m0 && ok x => member x m1 }`, where the conjunction is split.


## Request

Please, review the above specification and ask any relevant questions that could
help clarify the requirements. Once the specification is clear, please
elaborate a plan to implement these features. You can put it in a file
`PLAN_rest_side.md`.

### Plan requirements

* Break down the specification into an incremental development plan
* Break down each step into specific implementation tasks that are:
    * Focused on a single responsibility
    * Small enough to implement and test confidently
    * Large enough to provide meaningful progress
    * Connected to previous work
* For each task, create a specific coding prompt that:
    * Clearly states what needs to be implemented
    * References previous code as needed
    * Includes test requirements
    * Explains integration with existing components

Produce a TODO_rest_side.md file with a checklist of all the tasks that need to be
completed. Each task should have a checkbox and a brief description of what
needs to be done.

### Implementation requirements

* The implementation should provide tests for the different cases.
* The errors from the renaming phase of LiquidHaskell should be informative
  when the lemmas are not in a form where components cannot be matched.
* New test should be added to test each of the specific aspects of the
  implementation.
* The documentation in `docs/mkDocs/docs/specifications.md` should be updated
  to describe the new constraints on lemmas for the rewriteWith annotation.

LiquidHaskell tests can be found in the `tests` directory. They are executed
with `scripts/tests/test_plugin.sh`.
