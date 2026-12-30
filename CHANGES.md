# Changes

## Next

- Fix a stack overflow in the plugin on a parameterised data type that is
  recursive through a synonym of a synonym, like `data F a = Node a (Ts a)`
  with `type Ts a = Fs a` and `type Fs a = [F a]`. The variance computation
  did not expand synonyms and never reached the data type behind them
  [#2874](https://github.com/ucsd-progsys/liquidhaskell/issues/2874)
  [#2875](https://github.com/ucsd-progsys/liquidhaskell/pull/2875)
- Report where an abstract refinement is applied to a type that isn't a type
  constructor, as in `(Int -> Int)<{\x -> true}>`. The error had no source
  location, and with a type synonym of a function type it was a panic
  [#2872](https://github.com/ucsd-progsys/liquidhaskell/issues/2872)
- Keep the variables of specs apart from the functions that other modules
  introduce with `define`. With `Data.Set` imported, refinements took a
  parameter named `empty` for the empty set, so a wrong signature could pass.
  Refinements mentioning a parameter named `rem` were rejected, even without any
  import. Such a variable now hides the function, which can still be used with a
  qualified name, as in `P.rem y 2` after `import qualified Prelude as P`
  [#2867](https://github.com/ucsd-progsys/liquidhaskell/pull/2867)
- Fix the signatures of inlines with `--typeclass`, as in `const x _ = x`,
  which were checked against the result of the last argument. The arguments
  that Liquid Haskell gives them, `x##1`, `x##2`, ..., were all named `x` when
  elaborating the refinement with GHC, so the last one shadowed the others
  [#2870](https://github.com/ucsd-progsys/liquidhaskell/issues/2870)
  [#2871](https://github.com/ucsd-progsys/liquidhaskell/pull/2871)
- Don't take a local variable for the field or function of a `measure`,
  `inline`, `reflect` or `define` annotation. `{-@ measure f @-}` could fail for
  a record field `f` when a let-bound variable had the same name
  [#2879](https://github.com/ucsd-progsys/liquidhaskell/pull/2879)
- Leave the callers of a function out of `--check-var` when the function has a
  signature without holes. The callers that have no signature themselves were
  always checked too
  [#2877](https://github.com/ucsd-progsys/liquidhaskell/pull/2877)
- Check the refinements of data and type families, as in `{v:Foo Int | false}`.
  They were dropped when the arguments of the family had no refinements, so
  wrong signatures could pass. A refinement that needs the instance of a type
  family, as in `{v:F Int | v > 0}`, was dropped too and now gives an error
  [#1519](https://github.com/ucsd-progsys/liquidhaskell/issues/1519)
  [#2876](https://github.com/ucsd-progsys/liquidhaskell/pull/2876)
- Don't panic with `Unexpected empty cases in casesToLg` on `case v of {}`, nor
  on a match on pattern synonyms, like `Empty` and `:<|` of `Data.Sequence`.
  Such a match is reported as not exhaustive, even with a `COMPLETE` pragma, and
  `--no-totality` accepts it
  [#2878](https://github.com/ucsd-progsys/liquidhaskell/pull/2878)
- Report an error when a type constructor is given only some of the abstract
  refinements it declares, as in `T <p> a` when `T` declares two. This used to
  panic with `meets: unbalanced rs`, or to be accepted silently. Giving none
  is still allowed
  [#297](https://github.com/ucsd-progsys/liquidhaskell/issues/297)
  [#2882](https://github.com/ucsd-progsys/liquidhaskell/pull/2882)
- Suggest class methods, data constructors and reflected functions in scope
  when a name in a specification cannot be resolved, written with the
  qualifier they are in scope with, like `L.int` for a typo `L.it`, or for
  `it`, with `import qualified Lib as L`
  [#2836](https://github.com/ucsd-progsys/liquidhaskell/issues/2836)
  [#2862](https://github.com/ucsd-progsys/liquidhaskell/pull/2862)
- Allow class measures like `len` in specifications with `--typeclass`. They
  were reported as not in scope, because the elaboration of specifications
  with GHC only knew about the other measures
  [#2863](https://github.com/ucsd-progsys/liquidhaskell/issues/2863)
  [#2869](https://github.com/ucsd-progsys/liquidhaskell/pull/2869)
- Give each wildcard of a measure equation, as in `third (P _ _ z) = z`, its own
  name. They shared one, so LiquidHaskell took the fields they stand for to be
  equal: `{p:P | fa p == 2}`, on the first field, was accepted for `P 1 2 3`,
  and fields of different types made it reject the constructor
  [#2865](https://github.com/ucsd-progsys/liquidhaskell/pull/2865)
- Allow reflecting functions with `--typeclass` when they use an instance
  dictionary built from other instances, like `HasInt [Bool]` from
  `HasInt a => HasInt [a]`. GHC binds such dictionaries at the top level, and
  they are now inlined in the definition of the reflected function
  [#2849](https://github.com/ucsd-progsys/liquidhaskell/issues/2849)
  [#2861](https://github.com/ucsd-progsys/liquidhaskell/pull/2861)
- Report the failures of Liquid Fixpoint on ill-sorted refinements as errors
  at the location of the code, instead of an internal `Uh oh` error. These
  happen, for instance, with `/` on `Rational` when `Ratio` is embedded as
  `int`, or with `/` on a type that has no numeric embedding, like `Centi`
  [#2807](https://github.com/ucsd-progsys/liquidhaskell/issues/2807)
  [#2856](https://github.com/ucsd-progsys/liquidhaskell/pull/2856)
- Flush stdout after the plugin prints, so that the `LIQUID: SAFE` line, the
  output of `--help` and `--version`, and the core dumps show up on Windows
  [#2854](https://github.com/ucsd-progsys/liquidhaskell/issues/2854)
  [#2858](https://github.com/ucsd-progsys/liquidhaskell/pull/2858)
- Warn when a lazy variable has a signature, since its refinements are neither
  checked against its definition nor assumed where it is used, and document it
  [#2854](https://github.com/ucsd-progsys/liquidhaskell/issues/2854)
  [#2868](https://github.com/ucsd-progsys/liquidhaskell/pull/2868)
- Fix a panic with `--typeclass` when a signature mentions a poly-kinded type
  constructor, like a class `C a` with a method on `Proxy a` under `PolyKinds`.
  The kind arguments were passed to GHC as visible arguments when elaborating
  the signature
  [#2443](https://github.com/ucsd-progsys/liquidhaskell/issues/2443)
  [#2855](https://github.com/ucsd-progsys/liquidhaskell/pull/2855)
- Without `--typeclass`, reject reflecting functions that use class
  dictionaries, as in `r = k (Nothing :: Maybe Int)` for a method `k`,
  opaque-reflecting functions with class constraints, like `k`, measures and
  inlines that use class dictionaries, and specifications that use imported
  reflected functions with class constraints. Before, the dictionaries were
  erased when translating definitions and specifications to the logic, so calls
  with different instances could be proved equal. Implicit parameters, like the
  one of `HasCallStack`, are rejected too. In the definitions that are lifted to
  the logic, the only dictionaries still erased are the ones of embedded
  classes, like `Eq`, `Ord` and `Num`, the call stacks passed to `error`, the
  ones passed to functions with a `define`, and the ones that a definition takes
  but doesn't use. The calls in other code are not checked. When a dependency is
  checked with `--typeclass`, its reflected functions that use dictionaries are
  imported without their definitions
  [#2443](https://github.com/ucsd-progsys/liquidhaskell/issues/2443)
  [#2864](https://github.com/ucsd-progsys/liquidhaskell/pull/2864)
- Reject `qualif` annotations whose body is ill-sorted, as in
  `{-@ qualif Bad(v:Int, x:Bool) { v > x } @-}`. Liquid Fixpoint ignored such
  qualifiers without any warning. Qualifiers with sort variables in their
  parameters, like `{-@ qualif CmpZ(v:a) { v < 0 } @-}`, are not checked yet
  [#2851](https://github.com/ucsd-progsys/liquidhaskell/issues/2851)
  [#2853](https://github.com/ucsd-progsys/liquidhaskell/pull/2853)
- Allow reflecting functions with local recursive definitions, as in
  `foldr f z = go where go [] = z; go (x:xs) = f x (go xs)`. The local
  definitions are lifted to functions of their own, which take the variables
  they capture as arguments. Local recursive values, like `ones = 1 : ones`,
  are lifted too, and as at the top level they need the termination check to
  be disabled
  [#2480](https://github.com/ucsd-progsys/liquidhaskell/issues/2480)
  [#2842](https://github.com/ucsd-progsys/liquidhaskell/pull/2842)
- Refinement holes `_` in exported signatures, as in
  `{-@ g :: x:Int -> {v:Int | _} @-}`, are inferred from the implementation of
  the module like any other hole, and importing modules see `True` in their
  place. Before, the hole itself was exported, and importing modules could
  solve it as `False`, which made all of their checks pass. This replaces the
  error for such holes added in #2829
  [#2410](https://github.com/ucsd-progsys/liquidhaskell/issues/2410)
  [#2829](https://github.com/ucsd-progsys/liquidhaskell/pull/2829)
  [#2843](https://github.com/ucsd-progsys/liquidhaskell/pull/2843)
- Reject a data constructor that is refined both in a `data` declaration and
  with a signature. It used to get both types, which could contradict each
  other
  [#2821](https://github.com/ucsd-progsys/liquidhaskell/issues/2821)
  [#2822](https://github.com/ucsd-progsys/liquidhaskell/pull/2822)
- Accept and check the constructors of a stratified type when they are refined
  in a `data` declaration, as is done when they are refined with signatures.
  Refining a stratified constructor in both places is an error
  [#2793](https://github.com/ucsd-progsys/liquidhaskell/issues/2793)
  [#2802](https://github.com/ucsd-progsys/liquidhaskell/pull/2802)
- Reject refinements on the return type of data constructors given in
  `data ... where` declarations unless `--allow-unsafe-constructors` is set, as
  is already done for constructor signatures
  [#2725](https://github.com/ucsd-progsys/liquidhaskell/issues/2725)
  [#2792](https://github.com/ucsd-progsys/liquidhaskell/pull/2792)
- With `--typeclass`, report a class constraint that a specification needs but
  that cannot be satisfied, such as a missing instance, with the error from GHC,
  instead of a sort error about an unbound dictionary
  [#2745](https://github.com/ucsd-progsys/liquidhaskell/issues/2745)
  [#2797](https://github.com/ucsd-progsys/liquidhaskell/pull/2797)
- With `--typeclass`, report the GHC errors in the specification of a class
  method at that specification, instead of at the class
  [#2798](https://github.com/ucsd-progsys/liquidhaskell/issues/2798)
  [#2800](https://github.com/ucsd-progsys/liquidhaskell/pull/2800)
- With `--typeclass`, allow refinements to use class methods together with
  measures that only exist in the logic, such as uninterpreted measures
  [#2791](https://github.com/ucsd-progsys/liquidhaskell/issues/2791)
  [#2803](https://github.com/ucsd-progsys/liquidhaskell/pull/2803)
- With `--typeclass`, allow the specifications of class methods to use measures
  that only exist in the logic too
  [#2791](https://github.com/ucsd-progsys/liquidhaskell/issues/2791)
  [#2811](https://github.com/ucsd-progsys/liquidhaskell/pull/2811)
- Support GHC 9.14.2, which instantiates unconstrained type variables with
  `UnusedType` instead of `ZonkAny`
  [#2804](https://github.com/ucsd-progsys/liquidhaskell/pull/2804)
- Keep the refinements on the type arguments of a newtype when unwrapping it,
  as for data types, and stop crashing on `{-@ newtype @-}` specifications of
  newtypes with type parameters
  [#2808](https://github.com/ucsd-progsys/liquidhaskell/issues/2808)
  [#2812](https://github.com/ucsd-progsys/liquidhaskell/pull/2812)
- Check the `{-@ newtype @-}` specification of a newtype with type parameters
  when a value of it is constructed, which was skipped when GHC eta-reduced the
  newtype axiom or wrapped a polymorphic value all at once
  [#2813](https://github.com/ucsd-progsys/liquidhaskell/issues/2813)
  [#2817](https://github.com/ucsd-progsys/liquidhaskell/pull/2817)
- Handle nested newtypes like single-level ones: keep the refinements when
  unwrapping them, and check the `{-@ newtype @-}` specification of an inner
  newtype when wrapping, which was skipped before
  [#2819](https://github.com/ucsd-progsys/liquidhaskell/issues/2819)
  [#2820](https://github.com/ucsd-progsys/liquidhaskell/pull/2820)
- Check the right-hand side of pattern bindings that bind no variables, like
  `let () = e`, which GHC's simple optimizer used to drop before LH could see
  it
  [#2714](https://github.com/ucsd-progsys/liquidhaskell/issues/2714)
  [#2823](https://github.com/ucsd-progsys/liquidhaskell/pull/2823)
- With PLE, unfold local functions defined with `let` or `where`, like
  `where p = churchPair x y`, where they are applied, as is done for the same
  expression written inline. They are given to PLE as local rewrites
  [#2707](https://github.com/ucsd-progsys/liquidhaskell/issues/2707)
  [#2824](https://github.com/ucsd-progsys/liquidhaskell/pull/2824)
- With `--typeclass`, allow specifications to use the methods of an instance
  with a context, like `instance C T => C Int`. Its dictionary function was
  given a sort without the dictionary arguments, which caused a sort error
  [#2799](https://github.com/ucsd-progsys/liquidhaskell/issues/2799)
  [#2825](https://github.com/ucsd-progsys/liquidhaskell/pull/2825)
- With `--typeclass`, allow specifications to use data constructors, like
  `v == []`, `v == [x]`, `v == (x, y)`, `v == Just x` or the constructors of the
  module, which made LH panic or fail to find the constructors
  [#2826](https://github.com/ucsd-progsys/liquidhaskell/issues/2826)
  [#2827](https://github.com/ucsd-progsys/liquidhaskell/pull/2827)
- With `--typeclass`, opaque-reflect functions with class constraints with
  their dictionaries as arguments, so that reflected functions can call them
  [#2833](https://github.com/ucsd-progsys/liquidhaskell/issues/2833)
  [#2834](https://github.com/ucsd-progsys/liquidhaskell/pull/2834)
- With `--typeclass`, lift every class defined in the module to the logic,
  not only the classes with a specification for some method, so that their
  methods can be used in specifications. The default methods of these classes
  are reflected too
  [#2744](https://github.com/ucsd-progsys/liquidhaskell/issues/2744)
  [#2831](https://github.com/ucsd-progsys/liquidhaskell/pull/2831)
- Fix sort errors in modules without `--typeclass` that import a module where
  a class is lifted. The reflected functions of such a module can be used, and
  the methods of the class are opaque, as in modules without `--typeclass`
  [#2838](https://github.com/ucsd-progsys/liquidhaskell/issues/2838)
  [#2839](https://github.com/ucsd-progsys/liquidhaskell/pull/2839)
- With `--typeclass`, fix a panic with `Not in scope` when a specification uses
  a function or a method that is in scope through a module other than the one
  that defines it, like a reexport or `Prelude`. Also resolve class methods
  that are imported with a qualifier or without their class
  [#2832](https://github.com/ucsd-progsys/liquidhaskell/issues/2832)
  [#2835](https://github.com/ucsd-progsys/liquidhaskell/pull/2835)
- With `--typeclass`, lift the imported classes whose methods are used in the
  specifications of the module, so that methods like `show` or `mappend` can be
  used in specifications
  [#2832](https://github.com/ucsd-progsys/liquidhaskell/issues/2832)
  [#2844](https://github.com/ucsd-progsys/liquidhaskell/pull/2844)

## 0.9.14.1.2 (2026-12-01)

- Reject `ple` and `automatic-instances` annotations in modules that enable
  neither `--ple-local` nor `--ple`
  [#2737](https://github.com/ucsd-progsys/liquidhaskell/issues/2737)
  [#2739](https://github.com/ucsd-progsys/liquidhaskell/pull/2739)
- Emit the `autosize` measure under its resolved name, so constraints that
  mention it are no longer rejected as having a free variable
  [#2736](https://github.com/ucsd-progsys/liquidhaskell/issues/2736)
  [#2738](https://github.com/ucsd-progsys/liquidhaskell/pull/2738)
- Skip the termination metric of a recursive group whose decreasing parameters
  have different types, instead of building one the solver cannot sort check
  [#2736](https://github.com/ucsd-progsys/liquidhaskell/issues/2736)
  [#2738](https://github.com/ucsd-progsys/liquidhaskell/pull/2738)
- Count the fields of every autosized type in the `autosize` measure, so the
  size grows along the edges between mutually recursive types
  [#2736](https://github.com/ucsd-progsys/liquidhaskell/issues/2736)
  [#2742](https://github.com/ucsd-progsys/liquidhaskell/pull/2742)
- Point to workarounds when a name cannot be resolved in the specification of a
  local definition, since desugaring can rename the parameters it refers to
  [#2704](https://github.com/ucsd-progsys/liquidhaskell/issues/2704)
  [#2778](https://github.com/ucsd-progsys/liquidhaskell/pull/2778)
- Expand type aliases in the signatures of class measures and instance measures,
  instead of panicking
  [#2528](https://github.com/ucsd-progsys/liquidhaskell/issues/2528)
  [#2779](https://github.com/ucsd-progsys/liquidhaskell/pull/2779)
- Allow holes in specifications for arguments and data constructor fields with a
  higher-rank type, instead of crashing
  [#2512](https://github.com/ucsd-progsys/liquidhaskell/issues/2512)
  [#2785](https://github.com/ucsd-progsys/liquidhaskell/pull/2785)
- Implement rapier-style substitution
  [#2682](https://github.com/ucsd-progsys/liquidhaskell/pull/2682)
  [#2683](https://github.com/ucsd-progsys/liquidhaskell/pull/2683)
  [#2687](https://github.com/ucsd-progsys/liquidhaskell/pull/2687)
- Implement flag --allocs to plot allocations in benchmark comparisons
  [#2685](https://github.com/ucsd-progsys/liquidhaskell/pull/2685)
- Change desugaring of dependent tuples.
  Now it is desugared as `(ta, _) <{\a -> tb}>`, which works even if `tb` uses
  type aliases.
  [#2688](https://github.com/ucsd-progsys/liquidhaskell/pull/2688)
  [#2764](https://github.com/ucsd-progsys/liquidhaskell/pull/2688)
- Fix typeSort for type-level Nat literals and type families
  [#2690](https://github.com/ucsd-progsys/liquidhaskell/pull/2690)
- Fix error message dropping predicates with inlined functions
  [#2691](https://github.com/ucsd-progsys/liquidhaskell/pull/2691)
- Fix panic when data type name collides with imported type alias
  [#2699](https://github.com/ucsd-progsys/liquidhaskell/pull/2691)
- Implement ignore annotation for methods in class instances
  [#2700](https://github.com/ucsd-progsys/liquidhaskell/pull/2700)
- Detect derived type class instances with source spans and ignore annotation for methods
  [#2700](https://github.com/ucsd-progsys/liquidhaskell/pull/2700)
- Add Refcore calculus, extraction and test. RefCore is a language to export
  LiquidHaskell specifications to other tools like proof assistants.
  [#2708](https://github.com/ucsd-progsys/liquidhaskell/pull/2708)
- Restore typeclass support
  [#2716](https://github.com/ucsd-progsys/liquidhaskell/pull/2716)
  [#2747](https://github.com/ucsd-progsys/liquidhaskell/pull/2747)
  [#2762](https://github.com/ucsd-progsys/liquidhaskell/pull/2762)
- Eliminate uses of const when eliminating (?) as well. This speeds up
  verification when const is used to apply lemmas.
  [#2732](https://github.com/ucsd-progsys/liquidhaskell/pull/2732)
- Change div/mod specification to match Haskell semantics
  [#2734](https://github.com/ucsd-progsys/liquidhaskell/pull/2734)
- Better support for newtypes
  [#2754](https://github.com/ucsd-progsys/liquidhaskell/pull/2754)
  [#2755](https://github.com/ucsd-progsys/liquidhaskell/pull/2755)
- Added experimental support to check the specifications of reflected
  functions and measures.
  [#2765](https://github.com/ucsd-progsys/liquidhaskell/pull/2765)
- Reduce memory overhead when storing and loading LiquidHaskell specifications
  [#2767](https://github.com/ucsd-progsys/liquidhaskell/pull/2767)
- Expand type aliases in class measures and instance measures
  [#2779](https://github.com/ucsd-progsys/liquidhaskell/pull/2779)
- Allow holes for arguments with a higher-rank type
  [#2785](https://github.com/ucsd-progsys/liquidhaskell/pull/2785)
- Fix specifications of bytestring functions
  [#2782](https://github.com/ucsd-progsys/liquidhaskell/pull/2782)
- Fix specifications of div/mod/quot/rem
  [#2786](https://github.com/ucsd-progsys/liquidhaskell/pull/2786)
  [#2787](https://github.com/ucsd-progsys/liquidhaskell/pull/2787)

## 0.9.14.1.1 (2026-06-04)

- Stop shadowing reflected signatures with assumed signatures
  [#2675](https://github.com/ucsd-progsys/liquidhaskell/pull/2675)
- Allow parenthesis in arguments to type aliases. Require type aliases to start with upper-case
  [#2674](https://github.com/ucsd-progsys/liquidhaskell/pull/2674)
- Add `--save-bfq-on-error` flag for liquidhaskell and include it in CI
  [#2648](https://github.com/ucsd-progsys/liquidhaskell/pull/2648)
- Migrate from cmdargs to base:System.Console.GetOpt
  [#2672](https://github.com/ucsd-progsys/liquidhaskell/pull/2672)
  [#2677](https://github.com/ucsd-progsys/liquidhaskell/pull/2677)
  [#2678](https://github.com/ucsd-progsys/liquidhaskell/pull/2678)
- Avoid name resolution errors in define annotations
  [#2604](https://github.com/ucsd-progsys/liquidhaskell/pull/2667)

## 0.9.14.1 (2026-05-06)

- Upgrade to GHC 9.14.1 [#2604](https://github.com/ucsd-progsys/liquidhaskell/pull/2604)
- Expand defines in define bodies, allowing defines to reference other defines [#2666](https://github.com/ucsd-progsys/liquidhaskell/pull/2666)
- Add `--modern` flag that bundles recommended defaults for new projects [#2637](https://github.com/ucsd-progsys/liquidhaskell/pull/2637)
- Rename `--exact-data-cons` to `--adt` and remove `--no-adt` [#2642](https://github.com/ucsd-progsys/liquidhaskell/pull/2642)
- Strengthen data constructor specs independently of `--adt` [#2628](https://github.com/ucsd-progsys/liquidhaskell/pull/2628)
- Always strengthen environment of case alternatives during constraint generation [#2642](https://github.com/ucsd-progsys/liquidhaskell/pull/2642)
- Only produce selectors for data constructors in use [#2642](https://github.com/ucsd-progsys/liquidhaskell/pull/2642)
- Reject conflicting selector types across constructors [#2642](https://github.com/ucsd-progsys/liquidhaskell/pull/2642)
- Add `--warn-on-term-holes` flag for typed holes support [#2486](https://github.com/ucsd-progsys/liquidhaskell/pull/2486)
- Add PLE sort-compatibility check for measure application [#2663](https://github.com/ucsd-progsys/liquidhaskell/pull/2663)
- Add Core pass to eliminate `(?)` operator after ANF [#2664](https://github.com/ucsd-progsys/liquidhaskell/pull/2664)
- Remove refinement type signature of `(?)` and document it [#2664](https://github.com/ucsd-progsys/liquidhaskell/pull/2664)
- Add support for fractional literals in the logic [#2619](https://github.com/ucsd-progsys/liquidhaskell/pull/2619)
- Add `Bool` embed always, regardless of imports [#2642](https://github.com/ucsd-progsys/liquidhaskell/pull/2642)
- Preserve dead bindings by marking Ids as exported [#2661](https://github.com/ucsd-progsys/liquidhaskell/pull/2661)
- Keep dependent binds in scope regardless of their types [#2627](https://github.com/ucsd-progsys/liquidhaskell/pull/2627)
- Fix LHAssumptions module lookup with `-plugin-package` [#2665](https://github.com/ucsd-progsys/liquidhaskell/pull/2665)
- Fix spurious invariant propagation for measures on type synonyms [#2660](https://github.com/ucsd-progsys/liquidhaskell/pull/2660)
- Fix polymorphic kvar type variable mismatch [#2649](https://github.com/ucsd-progsys/liquidhaskell/issues/2649) [#2651](https://github.com/ucsd-progsys/liquidhaskell/pull/2651)
- Fix shifted argument binding when lambda has fewer args than predicate [#2657](https://github.com/ucsd-progsys/liquidhaskell/pull/2657)
- Propagate abstract refinement predicates on parenthesized types [#2657](https://github.com/ucsd-progsys/liquidhaskell/pull/2657)
- Improve error messages for predicate arity mismatch and misplaced abstract refinement arguments [#2657](https://github.com/ucsd-progsys/liquidhaskell/pull/2657)
- Add constraint IDs to termination check error messages [#2659](https://github.com/ucsd-progsys/liquidhaskell/pull/2659)
- Add an indication of precedence to checkBind errors [#2631](https://github.com/ucsd-progsys/liquidhaskell/pull/2631)
- Remove stack support (stack.yaml removed) [#2616](https://github.com/ucsd-progsys/liquidhaskell/pull/2616)

## 0.9.12.2.1 (2026-01-14)

- Disable LH when collecting Haddock comments and the noBackend is set [#2611](https:://github.com/ucsd-progsys/liquidhaskell/pull/2611)
- Make assume reflect error sensitive to dflags [#2607](https:://github.com/ucsd-progsys/liquidhaskell/pull/2607)
- Add a flag to dump the a-normalized core [#2605](https:://github.com/ucsd-progsys/liquidhaskell/pull/2605)
- Show solutions of non-cut kvars in error messages [#2596](https:://github.com/ucsd-progsys/liquidhaskell/pull/2596)
- Remove question marks as a distinction of predicates from other expressions [#2595](https:://github.com/ucsd-progsys/liquidhaskell/pull/2595)
- Require braces when declaring qualifier [#2594](https:://github.com/ucsd-progsys/liquidhaskell/pull/2594)
- Retire implementation of gradual refinement types [#2588](https:://github.com/ucsd-progsys/liquidhaskell/pull/2588)
- Remove old versions of PLE [#2587](https:://github.com/ucsd-progsys/liquidhaskell/pull/2587)
- Add new syntax for indexed types (Ix instead of Prop) [#2586](https:://github.com/ucsd-progsys/liquidhaskell/pull/2586)
- Handle `ByteArray#` as int in the logic [#2581](https:://github.com/ucsd-progsys/liquidhaskell/pull/2581)
- Do not ignore user qualifiers when using `--reflection` [#2580](https:://github.com/ucsd-progsys/liquidhaskell/pull/2580)
- Add set cardinality support when using cvc5 [#2577](https:://github.com/ucsd-progsys/liquidhaskell/pull/2577)
- Support the finite field theory when using cvc5 [#2571](https:://github.com/ucsd-progsys/liquidhaskell/pull/2571) [#2614](https:://github.com/ucsd-progsys/liquidhaskell/pull/2614)
- Allow to qualify predicate aliases [#2566](https:://github.com/ucsd-progsys/liquidhaskell/pull/2566)
- Implement stratified types [#2559](https:://github.com/ucsd-progsys/liquidhaskell/pull/2559)
- Resolve occurrences of imported opaquely-reflected functions [#2548](https:://github.com/ucsd-progsys/liquidhaskell/pull/2548)
- Allow to qualify type aliases [#2550](https:://github.com/ucsd-progsys/liquidhaskell/pull/2550)
- Print the amount of checked constraints when verification fails [#2545](https:://github.com/ucsd-progsys/liquidhaskell/pull/2545)
- Fix SMT crashes on reflected functions on polymorphic data types [#2542](https://github.com/ucsd-progsys/liquidhaskell/pull/2542)
- Look for cvc5 before cvc4 [#2513](https://github.com/ucsd-progsys/liquidhaskell/pull/2513)
- Change `--cores` default to 1 [#2564](https://github.com/ucsd-progsys/liquidhaskell/pull/2564)

## 0.9.12.2 (2025-03-22)

- Simplify kvar solutions in fqout files [liquid-fixpoint#741](https://github.com/ucsd-progsys/liquid-fixpoint/pull/741).
- Upgrade ghc to 9.12.2 [#2474](https://github.com/ucsd-progsys/liquidhaskell/pull/2474).

## 0.9.10.1.2 (2025-03-06)

- Implement opaque reflection, a feature to allow reflecting functions which
  call to non-reflected functions [#2323](https://github.com/ucsd-progsys/liquidhaskell/pull/2323).
- Implement reflection from interface files, which can reflect functions from
  their unfoldings [#2326](https://github.com/ucsd-progsys/liquidhaskell/pull/2326).
  The feature is limited at the moment by the constraints that affect reflecting
  functions in general. But we hope it becomes more interesting as reflection is
  made more flexible.
- Operators in the logic cannot be shadowed locally anymore since
  [#2327](https://github.com/ucsd-progsys/liquidhaskell/pull/2327).
- Added a flag `--dump-pre-normalized-core` to show core before A normalization
  and constraint generation [#2336](https://github.com/ucsd-progsys/liquidhaskell/pull/2336).
- Augmented the context of error messages [#2350](https://github.com/ucsd-progsys/liquidhaskell/pull/2350).
- Add a new flag `--etabeta` to reason with lambdas in PLE [#2356](https://github.com/ucsd-progsys/liquidhaskell/pull/2356)
- Add a new flag `--dependentcase` to expand support for higher-order reasoning [#2384](https://github.com/ucsd-progsys/liquidhaskell/pull/2384)
- Add support for reflecting lambda expressions [#2465](https://github.com/ucsd-progsys/liquidhaskell/pull/2465).
- Enabling the LiquidHaskell plugin now enables `-fno-ignore-interface-pragmas` ([#2326](https://github.com/ucsd-progsys/liquidhaskell/pull/2326))
  and `-dkeep-comments` ([#2367](https://github.com/ucsd-progsys/liquidhaskell/pull/2367)).
- LiquidHaskell earned a new `--minimal` verbosity level as default that prints the banner with the
  amount of constraints checked ([#2395](https://github.com/ucsd-progsys/liquidhaskell/pull/2395)).
  This banner is now suppressed when the verbosity is set to `--quiet` ([#2391](https://github.com/ucsd-progsys/liquidhaskell/pull/2391)).
- Avoid reparsing and retypechecking when verifying modules [#2389](https://github.com/ucsd-progsys/liquidhaskell/pull/2389).
- Name resolution is done only when verifying a module. It is no longer done when
  importing it [#2169](https://github.com/ucsd-progsys/liquidhaskell/issues/2169). One
  side effect of this change is that LH can now pick up names in scope using import aliases
  in most places (but see [#2481](https://github.com/ucsd-progsys/liquidhaskell/issues/2481)).
- Allow to link Haskell definitions with logical primitives via `define` declarations [#2463](https://github.com/ucsd-progsys/liquidhaskell/pull/2463).
- CVC5 solver is now supported for all logical theories, including Sets/Bags [#2483](https://github.com/ucsd-progsys/liquidhaskell/pull/2483)

## 0.9.10.1 (2024-08-21)

- Add support for GHC 9.10.1.

## 0.9.8.2 (2024-08-21)

- Support for GHC 9.8.2.
- Implement assume-reflect, a feature to assume the reflection of functions in dependencies [2313](https://github.com/ucsd-progsys/liquidhaskell/pull/2313).
- Fixed the polymorphism-related crash in liquid-fixpoint caused by a restrictive theory encoding [#2272](https://github.com/ucsd-progsys/liquidhaskell/issues/2272).

## 0.9.8.1 (2024-02-05)

- Set support for GHC 9.8.1 [#2248](https://github.com/ucsd-progsys/liquidhaskell/pull/2248)
- Embedded files `include/CoreToLogic.lg` and `syntax/liquid.css` in the source code [#2265](https://github.com/ucsd-progsys/liquidhaskell/issues/2265)

## 0.9.6.3.1 (2024-03-07)

- Avoid enabling plugins in ghc-options (workaround for #9375)

## 0.9.6.3 (2024-01-29)

- Set support for GHC 9.6.3

## 0.9.4.7.0

- Set support for GHC 9.4.7

## 0.9.2.8.0

- Support for GHC 9.2.8
- Fix A normalization when type binder and lets are mixed in the input (#2236)
- Move KMeansHelper from liquid-prelude to tests

## 0.9.2.5

- Introduce package liquidhaskell-boot and eliminate wrapper packages for boot libraries
- List all definitions used from the GHC API
- Allow LH to verify modules in parallel (remove withArgs call)
- Remove some calls to HashMap.toList which caused some non-determinisms in different machines
- Implement a Haskell script to plot performance without gnuplot

## 0.9.0.2

- **breaking change** Remove the implicit types mechanism and corresponding tests
- **breaking change** Remove the `decrease` keyword and mechanism in favor of the terminating expressions syntax (`/ [a,b]`)

## 0.8.10.1

- Support for GHC 8.10.1
- LiquidHaskell is now available as a GHC Plugin

## 0.8.6.0

- Automatically check (transitive) dependencies
- Built with GHC 8.6.4
- Structural termination checker (on by default)
- Support for specifying class-laws and that they hold on instances
- Bug fixes for PLE
- Need to run LH on imported libs (with source) first; can use `--compile-spec` to avoid checking.

## 0.8.4.0

- Support for GHC 8.4.3
- Significant restructuring of `Bare` front-end to shrink dependency on GHC-API

## 0.8.2.2

- Support for GHC 8.2.2

- Support for GADTs and TypeFamilies, see
        - `tests/{pos,neg}/ExactGADT*.hs`

- Add support for Bags/Multisets, see
        - `tests/pos/bag.hs`
        - `tests/neg/bag.hs`
        - `tests/pos/ListISort-bag.hs`

- Add support for *inductive predicates* see
        - `tests/pos/IndEven.hs`
        - `tests/pos/IndPerm.hs`
        - `tests/pos/IndStar.hs`

## 0.8.0.1

- Support for GHC 8.0.2

## 0.7.0.1

- **DELETED** the gsDcons and generally carrying DataConP beyond Bare; this _may_ cause
  problems with `target` as I removed the `dconEnv` field in `TargetState`. Is it live?
  To restore: have to apply the substitution syms/su in Bare.hs ALSO to gsDconsP (after
  restoring the gsDconsP field to [(DataCon, DataConP)])


- **breaking change** Remove the `Bool` vs. `Prop` distinction. This means that:

    * signatures that use(d) `Prop` as a type, e.g.
      `foo :: Int -> Prop` should just be `foo :: Int -> Bool`.

    * refinements that use(d) `Prop v` e.g.
      `isNull :: xs:[a] -> {v:Bool | Prop v <=> len xs > 0}`
      should just be `isNull :: xs:[a] -> {v:Bool | v <=> len xs > 0}`.

- Add `--eliminate={none, some, all}`. Here
  * `none` means don't use eliminate at all, use qualifiers everywhere (old-style)
  * `some` which is the **DEFAULT**  -- means eliminate all the **non-cut** variables
  * `all`  means eliminate where you can, and solve *cut* variables to `True`.

- Change `--higherorder` so that it uses *only* the qualifiers obtained from
  type aliases (e.g. `type Nat = {v:Int | ... }`) and nothing else. This
  requires `eliminate=some`.

- Add a `--json` flag that runs in quiet mode where all output is
  suppressed and only the list of errors is returned as a JSON object to be
  consumed by an editor.

- Add `--checks` flag (formerly `--binders`), which checks a given binder's
  definition, assuming specified types for all callees (but inferring types for
  callees without signatures.)

- Add `--time-binds` which is like the above, but checks all binders in a module
  and prints out time taken for each.

## 0.5.0.1

- Fixed a bug in the specification for `Data.Traversable.sequence`
- Make interpreted mul and div the default, when `solver = z3`
- Use `--higherorder` to allow higher order binders into the fixpoint environment

## 0.5.0.0

- Added support for building with `stack`

- Added support for GHC 7.10 (in addition to 7.8)

- Added '--cabaldir' option that will automatically find a .cabal file in the ancestor
  path from which the target file belongs, and then add the relevant source and dependencies
  to the paths searched for by LiquidHaskell.

  This means we don't have to manually do `-i src` etc. when checking large projects,
  which can be tedious e.g. within emacs.


## 0.4.0.0

- Bounds as an alternative for logical constraints see `benchmarks/icfp15/pos/Overview.lhs`

## 0.3.0.0

- Logical constraints: add extra subtyping constraints to signatures, e.g.

    {-@
    (.) :: forall <p :: b -> c -> Prop, q :: a -> b -> Prop, r :: a -> c -> Prop>.
           {x::a, w::b<q x> |- c<p w> <: c<r x>}
           (y:b -> c<p y>)
        -> (z:a -> b<q z>)
        ->  x:a -> c<r x>
    @-}
    (.) f g x = f (g x)

- Inlining haskell functions as predicates and expressions, e.g.

    {-@ inline max @-}
    max x y = if x >= y then x else y

- Refining class instances. For example

    {-@ instance Compare Int where
        cmax :: Odd -> Odd -> Odd @-}

- Major restructuring of internal APIs

## 0.2.1.0
- Experimental support for lifting haskell functions to measures
If you annotate a Haskell function `foo` with {-@ measure foo @-}, LiquidHaskell will attempt to derive an equivalent measure from `foo`'s definition. This should help eliminate some boilerplate measures that used to be required.

## 0.2.0.0

- Move to GHC-7.8.3
LiquidHaskell now *requires* ghc-7.8.3.

- Termination
LiquidHaskell will now attempt to prove all recursive functions terminating. It tries to prove that some parameter (or combination thereof) decreases at each recursive callsite. By default, this will be the first parameter with an associated size measure (see Size Measures), but can be overridden with the `Decreases` annotation or a termination expression (see Termination Expressions).

If proving termination is too big of burden, it can be disabled on a per-module basis with the `--no-termination` flag, or on a per-function basis with the `Lazy` annotation.

- Size Measures
Data declarations now optionally take a *size measure*, which LiquidHaskell will use to prove termination of recursive functions. The syntax is:

    {-@ data List a [len] = Nil | Cons a (List a) @-}

- Termination Expressions
Termination Expressions can be used to specify the decreasing metric of a recursive function. They can be any valid LiquidHaskell expression and must be placed after the function's LiquidHaskell type, e.g.

    {-@ map :: (a -> b) -> xs:[a] -> [a] / [len xs] @-}

- Type Holes
To reduce the annotation burden, LiquidHaskell now accepts `_` as a placeholder for types and refinements. It can take the place of any base Haskell type and LiquidHaskell will query GHC to fill in the blanks, or it can take the place of a refinement predicate, in which case LiquidHaskell will infer an appropriate refinement. For example,

    {-@ add :: x:_ -> y:_ -> {v:_ | v = x + y} @-}
    add x y = x + y

becomes

    {-@ add :: Num a => x:a -> y:a -> {v:a | v = x + y} @-}
    add x y = x + y

- Assumed Specifications
The `assume` annotation now works as you might expect it to, i.e. LiquidHaskell will *not* verify that the implementation is correct. Furthermore, `assume` can be used to locally override the type of an imported function.

- Derived Measure Selectors
Given a data definition

    {-@ data Foo = Foo { bar :: Int, baz :: Bool } @-}

LiquidHaskell will automatically derive measures

    {-@ measure bar :: Foo -> Int @-}
    {-@ measure baz :: Foo -> Bool @-}

- Type-Class Specifications
LiquidHaskell can now verify prove that type-class instances satisfy a specification. Simply use the new `class` annotation

    {-@ class Num a where
          (+) :: x:a -> y:a -> {v:a | v = x + y}
          (-) :: x:a -> y:a -> {v:a | v = x - y}
          ...
      @-}

and LiquidHaskell will attempt to prove at each instance declaration that the implementations satisfy the class specification.

When defining type-class specifications you may find the need to use overloaded measures, to allow for type-specific definitions (see Type-Indexed Measures).

- Type-Indexed Measures
LiquidHaskell now accepts measures with *type-specific* definitions, e.g. a measure to describe the size of a value. Such measures are defined using the `class measure` syntax

    {-@ class measure size :: forall a. a -> Int @-}

and instances can be defined using the `instance measure` syntax, which mirrors the regular measure syntax

    {-@ instance measure size :: [a] -> Int
        size ([])   = 0
        size (x:xs) = 1 + size xs
      @-}
    {-@ instance measure size :: Tree a -> Int
        size (Leaf)       = 0
        size (Node l x r) = 1 + size l + size r
      @-}

- Parsing
We have greatly improved our parser to require fewer parentheses! Yay!

- Emacs/Vim Support
LiquidHaskell now comes with syntax checkers for [flycheck](https://github.com/flycheck/flycheck) in Emacs and [syntastic](https://github.com/scrooloose/syntastic) in Vim.

- Incremental Checking
LiquidHaskell has a new `--diffcheck` flag that will only check binders that have changed since the last run, which can drastically improve verification times.

- Experimental Support for Z3's theory of real numbers with the `--real` flag.
