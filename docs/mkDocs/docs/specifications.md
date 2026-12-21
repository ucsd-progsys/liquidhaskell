# Writing Specifications

This section documents how you can actually annotate new or existing code with
refinement types, leveraging the full power of LiquidHaskell. As syntax reference you can
also check [this index](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests-by-syntax.md).

There are a lot of different ways to annotate your code, and so we've included a brief summary
of each here.

* `{-@ inline <binding-name> @-}` copies a Haskell definition to the refinement logic.
  ([Jump to: Inlines](#inlines))
    * All parts of the definition must already be available to the refinement logic.
    * The definition cannot be recursive.
* `{-@ measure <function-name>[ <refinement-type>] @-}` copies a Haskell function to the refinement logic,
  adds an inferred refinement type to the constructor of the function's first argument,
  and emits an inferred global invariant related to the refinement.
  ([Jump to: Measures](#specifying-measures))
    * All parts of the definition must already be available to the refinement logic.
    * The function must have only one argument and it must pattern match on the constructors of the type.
    * The function may structurally recurse on the single argument.
* `{-@ reflect <function-name> @-}` creates an uninterpreted function of the same name in the refinement logic,
  copies the implementation to a refinement type alias,
  and adds a refinement to the type of the uninterpreted function that specifies the type alias as a post-condition.
  ([See more: Section 2.2 of this paper](http://goto.ucsd.edu/~nvazou/refinement-reflection/refinement-reflection.pdf))
    * If not all parts of the definition are in the refinement logic, then uninterpreted functions will be introduced for all symbols that
      are not in the logic. To list those symbols, you can use the `--dump-opaque-reflections` flag.
    * The function may be recursive.
* `{-@ assume reflect <actual-function-name> as <pretended-function-name> @-}` creates an assumption that the actual function
  behaves as the pretended function. Whence the actual function becomes reflected and can be used in the logic. Its refinement type is strengthened with
  the post-condition that the result of the actual function is the same as the result of the pretended function.
  ([Jump to: Theorem Proving](http://ucsd-progsys.github.io/liquidhaskell/options/#theorem-proving))
    * The pretended function must be already reflected in the logic
* `{-@ type <type-alias-head> = <refinement-type> @-}` introduces a type alias that looks like Haskell syntax but can contain refinements and may be parameterized over both types and values.
  ([Jump to: Type Aliases](#type-aliases))
* `{-@ predicate .. @-}` introduces something like `{-@ type .. @-}`.
  (_Deprecated, use `inline` instead_, [Jump to: Predicate Aliases](#predicate-aliases))
* `{-@ invariant <refinement-type> @-}` introduces a globally available refinement which may be used by Liquid Haskel, but is not checked.
  (_Unchecked_, _Deprecated_, [Jump to: Invariants](#invariants))
* `{-@ data <data-type-head><termination-measure>[ <data-type-body] @-}` introduces a refined datatype,
  and introduces measures for each field of a record datatype.
  ([Jump to: Data Refinements](http://ucsd-progsys.github.io/liquidhaskell/specifications/#modules-with-code-data))
    * Optionally you may also add refinements to datatype fields.
    * Optionally you may also add a termination measure to the datatype.
* `{-@ assume <binding-signature-with-refinement-type> @-}` introduces a refinement type for the named Haskell definition.
  (_Unchecked_)
    * For a function, the refinements become pre and post conditions for the functions use.
* `{-@ <binding-signature-with-refinement-type> @-}` introduces a refinement type for the named Haskell definition.
    * For a function, the refinements become pre and post conditions for the functions use.
    * This is probably the most used Liquid Haskell annotation!
* `{-@ stratified <data-type-declaration> @-}` the datatype is treated as a stratified type by the well-definedness checker.
  ([Jump to: Stratified Types](http://ucsd-progsys.github.io/liquidhaskell/specifications/#stratified-types))


The following sections detail more variety for the uses of the above annotations.

## Modules WITHOUT code

See the [installation](install.md) section, which cointains a link to a walkthrough document that describes how to add
refinements for external packages (cfr. **"Providing Specifications for Existing Packages"**)

## Modules WITH code: Data

Write the specification directly into the .hs or .lhs file,
above the data definition. See, for example, [tests/pos/Map.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Map.hs):

```haskell
{-@
data Map k a <l :: k -> k -> Bool, r :: k -> k -> Bool>
  = Tip
  | Bin (sz    :: Size)
        (key   :: k)
        (value :: a)
        (left  :: Map <l, r> (k <l key>) a)
        (right :: Map <l, r> (k <r key>) a)
@-}
data Map k a = Tip
             | Bin Size k a (Map k a) (Map k a)
```

You can also write invariants for data type definitions
together with the types. For example, see [tests/pos/record0.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Record0.hs):

```haskell
{-@ 
data LL a = BXYZ { size  :: {v: Int | v > 0 }
                 , elems :: {v: [a] | (len v) = size }
                 }
@-}
```

You can also specify a decreasing size for each data. 
For example, see [tests/pos/FancyMutualTerm.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/8e74281a9e1c6809f07d3ba7be08d93395247a13/tests/pos/FancyMutualTerm.hs):

```haskell
{-@ measure tsize :: Tree a -> Nat @-}
{-@ data size (Tree a) tsize @-}

{-@ data Tree a where 
      Leaf :: a -> {t:Tree a  | tsize t == 0 } 
      Node :: f:(Int -> Tree a) -> Tree a  @-}
```

The annotation `data size (Tree a) tsize`
ensures that each `Tree a` in the fields of `Tree`
has `tsize` less than the result `Tree`. 
The `data size` annotation can be used for mutually defined types 
as  `data size (M1 a, M2 a) msize`.


Finally you can specify the variance of type variables for data types.
For example, see [tests/pos/Variance.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Variance.hs), where data type `Foo` has four
type variables `a`, `b`, `c`, `d`, specified as invariant, bivariant,
covariant and contravariant, respectively.

```
{-@ data variance Foo invariant bivariant covariant contravariant @-}
data Foo a b c d
```

## Modules WITH code: Functions

Write the specification directly into the .hs or .lhs file,
above the function definition. [For example](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Spec0.hs):

```haskell
{-@ incr :: x:{v: Int | v > 0} -> {v: Int | v > x} @-}
incr   :: Int -> Int
incr x = x + 1
```

## Modules WITH code: Type Classes

LiquidHaskell's typeclass support can be enabled in modules that use class methods in specifications with:

```haskell
{-@ LIQUID "--typeclass" @-}
```

Write class and instance declarations in the Haskell source file as usual.
LiquidHaskell derives the default type of every class method from its Haskell
signature, so a LiquidHaskell signature for a method is optional. You can add a
LiquidHaskell signature as usual when the method needs a stronger refinement or
states a law.

For example, `eq` has no LiquidHaskell signature, but it can still be used in the
refinement for `lawRefl'`:

```haskell
-- Basic.hs
{-@ LIQUID "--typeclass" @-}
module Basic where

import Prelude (Bool (True), (==))

class MyEq a where
  eq :: a -> a -> Bool
```

It can nevertheless be used in a refinement in `BasicImport.hs`:

```haskell
-- BasicImport.hs
{-@ LIQUID "--typeclass" @-}
module BasicImport where

import Basic

class MyEq a => MyVEq a where
  {-@ lawRefl :: v:a -> {eq v v == True} @-}
  lawRefl :: a -> ()
```

The annotation on `lawRefl` states a refinement law about `eq`; it is not needed
merely to make `eq` available to the refinement logic. See [`Basic.hs`](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/typeclasses/pos/Basic.hs)
and [`BasicImport.hs`](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/typeclasses/pos/BasicImport.hs)
for the complete examples.

Ordinary instances need no additional LiquidHaskell annotations:

```haskell
data PNat = Z | S PNat

instance Semigroup PNat where
  mappend Z     n = n
  mappend (S m) n = S (mappend m n)
  sconcat (NonEmpty h t) = foldlList mappend h t

instance VSemigroup PNat where
  lawAssociative Z     _ _ = ()
  lawAssociative (S p) m n = lawAssociative p m n
```

The example above inlines the proofs directly into the instance definition.
This requires the `--aux-inline` flag. See [`PNat.hs`](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/typeclasses/pos/PNat.hs)
for a complete example.

## Modules WITH code: Type Classes (Legacy)

Write the specification directly into the .hs or .lhs file,
above the type class definition. [For example](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Class.hs):

```haskell
{-@ class Sized s where
      size :: forall a. x:s a -> {v:Int | v = (size x)}
@-}
class Sized s where
  size :: s a -> Int
```

Any measures used in the refined class definition will need to be
*generic* (see [Specifying Measures](#specifying-measures)).

As an alternative, you can refine class instances.
[For example](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/classes/pos/Inst00.hs):

```haskell
instance Compare Int where

{-@ instance Compare Int where
    cmax :: Odd -> Odd -> Odd
  @-}

cmax y x = if x >= y then x else y
```

When `cmax` method is used on `Int`, `liquidHaskell` will give it the refined type `Odd -> Odd -> Odd`.

_Note that currently `liquidHaskell` does not allow refining instances of refined classes_.

## Modules WITH code: QuasiQuotation

Instead of writing both a Haskell type signature *and* a
LiquidHaskell specification for a function, the `lq`
quasiquoter in the `LiquidHaskell` module can be used
to generate both from just the LiquidHaskell specification.

```haskell
module Nats (nats) where

{-@ nats :: [{v:Int | 0 <= v}] @-}
nats :: [Int]
nats = [1,2,3]
```

can be written as

```haskell
{-# LANGUAGE QuasiQuotes #-}
module Nats (nats) where

import LiquidHaskell

[lq| nats :: [{v:Int | 0 <= v}] |]
nats = [1,2,3]
```

and the `lq` quasiquoter will generate the plain `nats :: [Int]` when GHC
compiles the module.

Refined type aliases (see the next section) can also be written inside `lq`; for
example:

```haskell
{-# LANGUAGE QuasiQuoters #-}
module Nats (Nat, nats) where

[lq| type Nat = {v:Int | 0 <= v} |]

[lq| nats :: [Nat] |]
nats = [1,2,3]
```

Here, the `lq` quasiquoter will generate a plain Haskell
type synonym for `Nat` as well as the refined one.

Note that this is still an experimental feature, and
currently requires that one depend on LiquidHaskell
as a build dependency for your project; the quasiquoter
will be split out eventually into an independent,
dependency-light package. Also, at this time, writing
a type inside `lq` which refers to a refined type alias
for which there is not a plain Haskell type synonym of the
same name will result in a "not in scope" error from GHC.

## Specifications for dependencies

Suppose you have a dependency without specifications like

```haskell
module Lib (foo) where

foo a = a
```

Instead of adding specifications to this file, we could add them to a
module with a name suffixed with `_LHAssumptions`. For instance,

```haskell
module Lib_LHAssumptions where

import Lib

-- Don't forget to qualify the name!

{-@ Lib.foo :: {v:a | false} -> a @-}
```

Whenever LiquidHaskell sees an import of `M`, it will look for a module `M_LHAssumptions`
in the dependency packages. If it finds it, it will use the specifications from that module. In
this way, you can add specifications to dependencies without modifying their source code.

Here's an example usage

```haskell
module Client where

import Lib  -- When LH finds this import it will look for specifications in Lib_LHAssumptions

bar = foo 1  -- The specification should cause this call to be rejected by LH
```

If `Lib_LHAssumptions` cannot be found, then no extra specifications are loaded, and verification
of `Client.hs` should succeed. At the moment `Lib_LHAssumptions` is only looked for in external
packages, that is, not in the package being currently compiled.
See [this blog post](https://www.tweag.io/blog/2023-06-22-lh-assumption-imports/)
for additional context on this feature.


## Inductive Predicates

**Status:** `very_experimental`

LH recently added support for *Inductive Predicates*
in the style of Isabelle, Coq etc. These are encoded
simply as plain Haskell GADTs but suitably refined.

Apologies for the minimal documentation; see the
following examples for details:

* [Palindrome](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/ple/pos/IndPalindrome.hs)
* [Permutations](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/ple/pos/IndPerm.hs)
* [Transitive Closure](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/ple/pos/IndStar.hs)
* [RegExp Derivatives](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/ple/pos/RegexpDerivative.hs)
* [Type Safety of STLC](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/ple/pos/STLC2.hs)

## Refinement Type Aliases

### Predicate Aliases

Often, the propositions in the refinements can get rather long and
verbose. You can write predicate aliases like so:

```haskell
{-@ predicate Lt X Y = X < Y        @-}
{-@ predicate Ge X Y = not (Lt X Y) @-}
```

and then use the aliases inside refinements, [for example](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Pred.hs)

```haskell
{-@ incr :: x:{v:Int | (Pos v)} -> { v:Int | ((Pos v) && (Ge v x))} @-}
incr :: Int -> Int
incr x = x + 1
```

See [Data.Map](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/benchmarks/esop2013-submission/Base.hs) for a more substantial
and compelling example.

**Syntax:** The key requirements for type aliases are:

1. It's name can start with either an upper or lower case letter.
2. Value parameters are specified in **upper**case: `X`, `Y`, `Z` etc.

### Type Aliases

Similarly, it is often quite tedious to keep writing

    {v: Int | v > 0}

Thus, LiquidHaskell supports refinement-type aliases of the form:

    {-@ type Gt      N = {v: Int | N <  v} @-}
    {-@ type GeNum a N = {v: a   | N <= v} @-}

or

    {-@ type SortedList a = [a]<{\fld v -> (v >= fld)}> @-}

or

    {-@ type OMap k a = Map <{\root v -> v < root}, {\root v -> v > root}> k a @-}

or

    {-@ type MinSPair a = (a, OSplay a) <\fld -> {v : Splay {v:a|v>fld} | 0=0}> @-}

and then use the above in signatures like:

    {-@ incr: x: Int -> GeNum Int x @-}

or

    {-@ incr: x: Int -> Gt x @-}

and:

    {-@ assert insert :: (Ord a) => a -> SortedList a -> SortedList a @-}

see [tests/pos/ListSort.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/ListSort.hs)

and:

    {-@ assert insert :: (Ord k) => k -> a -> OMap k a -> OMap k a @-}

see [tests/pos/Map.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Map.hs)

**Syntax:** The key requirements for type aliases are:

1. It's name must follow the convention of regular Haskell types. Note they can override existing
   Haskell type names within annotations.
2. Type parameters go first and are specified in **lower**case: `a`, `b`, `c` etc.
3. Value parameters are specified in **upper**case: `X`, `Y`, `Z` etc.

### Import/Export of aliases

Type and predicate aliases are exported and imported according to the following:

1. When importing a module, all aliases from its transitive dependencies are brought into scope.
2. If a module is imported qualified, its type aliases must also be referenced with a qualifier.
3. Locally defined aliases can shadow those from dependencies that share the same unqualified name.
   In this case, only the local alias is stored in the resulting specification.
   This makes possible to effectively _update_ an alias definition.
4. When imports contain aliases with identical names, resolution triggers an error upon ambiguous usage.
   Resolve this by qualifying either the usage, the import, or both.
5. When aliases with the same name are imported from multiple modules _and_ there is no local definition,
   the one from the lexicographically last module is exported (i.e. included in the resulting specification).

See [tests/names/pos/ImportedTypeAlias.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/names/pos/ImportedTypeAlias.hs)
and [tests/names/pos/QualifiedPredAliases.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/names/pos/QualifiedPredAliases.hs)
for examples.

## Infix Operators

You can define infix types and logical operators in logic [Haskell's infix notation](https://www.haskell.org/onlinereport/decls.html#fixity).
For example, if `(+++)` is defined as a measure or reflected function, you can use it infix by declaring

    {-@ infixl 9 +++ @-}

Note: infix operators cannot contain the dot character `.`.

If `(==>)` is a Haskell infix type ([see](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/T1567.hs))

    infixr 1 ==> 

then to use it as infix in the refinements types you need to add the refinement infix notation. 

    {-@ infixr 1 ==> @-}
    {-@ test :: g:(f ==> g) -> f x -> f y -> ()  @-} 

## Holes

A signature can leave parts out with a hole `_`. There are two kinds.

A **type hole** stands for a Haskell type, which LiquidHaskell takes from the
Haskell signature:

```haskell
{-@ plus1 :: x:_ -> {v:_ | v > x} @-}
plus1 :: Int -> Int
plus1 x = x + 1
```

A **refinement hole** stands for a predicate:

```haskell
{-@ five :: {v:Int | _} @-}
five :: Int
five = 5
```

A type hole also leaves the refinements of that type out, so `_` and
`{v:_ | _}` mean the same. Even `{v:_ | true}` has holes inside it: for a
list, it is `{v:[{x:_ | _}] | true}`, with a hole in the refinement of the
elements.

What happens to a hole depends on whether the module exports the name.

### Names that are not exported

The predicates for the holes are inferred from the code of the module, as for
the types of local bindings. For example, this module verifies:

```haskell
module M (g) where

{-@ five :: {v:Int | _} @-}
five :: Int
five = 5

{-@ g :: {v:Int | v == 5} @-}
g :: Int
g = five
```

Inference only looks at how the name is used in the module. If a function is
never called, a hole in its argument is solved as `false`, and its body is
checked only for arguments that can't happen. For example, this verifies too:

```haskell
{-@ pos :: {v:Int | _} -> {v:Int | v > 0} @-}
pos :: Int -> Int
pos x = x
```

### Exported names

Holes in the signatures of exported names are replaced with `true` before
verification. The signature is checked as it is exported, and other modules see
the same signature. If `five` were exported in the module above, `g` would be
rejected, because `five` would only have the type `Int`.

The inferred predicates are not exported because they depend on the code of
the module. For an argument, they would also be wrong: the inferred predicate
would only cover the arguments used in the module, while other modules could
pass any argument.

The same applies to `assume` signatures of names from other modules, as in
`{-@ assume M.k :: {v:Int | _} @-}`. There is no code to infer the predicates
from, so the holes are replaced with `true`.

See [tests/neg/ExportedHolesLib.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/neg/ExportedHolesLib.hs)
and the tests that import it for examples.

## Failing Specifications

The `fail b` declaration checks that the definition of `b` is unsafe. E.g., the following is SAFE.

```haskell
{-@ fail unsafe @-}
{-@ unsafe :: () -> { 0 == 1 } @-}
unsafe :: () -> ()
unsafe _ = ()
```

An error is created if `fail` definitions are safe or binders defined as `fail` are used by (failing or not) definitions.

## Specifying Measures

They can be placed in a .hs/.lhs file wrapped around `{-@ @-}`.

Value measures: [GHC/Base_LHAssumptions.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/src/GHC/Base_LHAssumptions.hs)

    measure len :: forall a. [a] -> GHC.Types.Int
    len ([])     = 0
    len (y:ys)   = 1 + len(ys)

Propositional measures: [tests/pos/LambdaEval.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/LambdaEval.hs)

```haskell
{-@
measure isValue      :: Expr -> Bool
isValue (Const i)    = true
isValue (Lam x e)    = true
isValue (Var x)      = false
isValue (App e1 e2)  = false
isValue (Plus e1 e2) = false
isValue (Fst e)      = false
isValue (Snd e)      = false
isValue (Pair e1 e2) = ((? (isValue(e1))) && (? (isValue(e2))))
@-}
```

Raw measures: [tests/pos/meas8.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Meas8.hs)

```haskell
{-@ measure rlen :: [a] -> Int
rlen ([])   = {v | v = 0}
rlen (y:ys) = {v | v = (1 + rlen(ys))}
@-}
```

Generic measures: [tests/pos/Class.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Class.hs)

```haskell
{-@ class measure size :: a -> Int @-}
{-@ instance measure size :: [a] -> Int
    size ([])   = 0
    size (x:xs) = 1 + (size xs)
@-}
{-@ instance measure size :: Tree a -> Int
    size (Leaf)       = 0
    size (Node x l r) = 1 + (size l) + (size r)
@-}
```

**Note:** Measure names **do not** have to be the same as
field name, e.g. we could call the measure `sz` in the above
as shown in [tests/pos/Class2.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Class2.hs).

Haskell Functions as Measures (beta): [tests/pos/HaskellMeasure.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/HaskellMeasure.hs)

Inductive Haskell Functions from Data Types to some type can be lifted to logic

```haskell
-- Note that in this case the type signature must be omitted in the measure
-- directive
{-@ measure llen @-}
llen        :: [a] -> Int
llen []     = 0
llen (x:xs) = 1 + llen xs
```

The above definition:

* refines list's data constructors types with the llen information, and
* specifies a singleton type for the haskell function `llen :: xs:[a] -> {v:Int | v == llen xs}`.
  If the user specifies another type for `llen`, say `llen :: xs:[a] -> {v:Int | llen xs >= 0}`,
  then the auto generated singleton type is overwritten.

## Inlines 

The `inline` lets you use a Haskell function in a type specification. 

```haskell
{-@ inline max @-}
{-@ max :: Int -> Int -> Int @-}
max :: Int -> Int -> Int
max x y = if x > y then x else y
```

For example, if you write the above you can then write a function:

```haskell 
{-@ floor :: x:Int -> {v:Int | max 0 x} @-}
floor :: Int -> Int
floor x 
  | x <= 0    = 0
  | otherwise = x
``` 

That is, you can use the haskell `max` in the refinement type and 
it will automatically get “expanded” out to the full definition. 
This makes it useful e.g. to reuse plain Haskell code to compose 
specifications, and to share definitions common to refinements and code.

However, as they are *expanded* at compile time, `inline` functions 
**cannot be recursive**. The can call _other_ (non-recursive) inline functions.

If you want to talk about arbitrary (recursive) functions inside your types, 
then you need to use `reflect` described [in the blog](tags.md#tag:reflection).

## Self-Invariants

Sometimes, we require specifications that allow *inner* components of a
type to refer to the *outer* components, typically, to measure-based
properties of outer components. For example, the following invariant
about `Maybe` values

    {-@ type IMaybe a = {v0 : Maybe {v : a | ((isJust v0) && v = (fromJust v0))} | 0 = 0 } @-}

states that the *inner* `a` enjoys the property that the *outer* container
is definitely a `Just` and furthermore, the inner value is exactly the same
as the `fromJust` property of the outer container.

As another example, suppose we have a [measure](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/src/Data/Set_LHAssumptions.hs):

    measure listElts :: [a] -> (Set a)
    listElts([])   = {v | (? Set_emp(v))}
    listElts(x:xs) = {v | v = Set_cup(Set_sng(x), listElts(xs)) }

Now, all lists enjoy the property

    {-@ type IList a = {v0 : List  {v : a | (Set_mem v (listElts v0)) } | true } @-}

which simply states that each *inner* element is indeed, a member of the
set of the elements belonging to the entire list.

One often needs these *circular* or *self* invariants to connect different
levels (or rather, to *reify* the connections between the two levels.) See
[this test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Maybe4.hs) for a simple example and `hedgeUnion` and
[Data.Map.Base](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/benchmarks/esop2013-submission/Base.hs) for a complex one.


## Abstract and Bounded Refinements

This is probably the best example of the abstract refinement syntax:

+ [Abstract Refinements](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Map.hs)
+ [Bounded Refinements](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/benchmarks/icfp15/pos/Overview.lhs)

Unfortunately, the best documentation for these two advanced features
is the relevant papers at:

+ [ESOP 2013](https://ranjitjhala.github.io/static/abstract_refinement_types.pdf)
+ [ICFP 2015](https://arxiv.org/abs/1507.00385)

The bounds correspond to Horn implications between abstract refinements,
which, as in the classical setting, correspond to subtyping constraints
that must be satisfied by the concrete refinements used at any call-site.

## Dependent Pairs

Dependent Pairs are expressed by binding the initial tuples of the pair. For example
`incrPair` defines an increasing pair.

    {-@ incrPair :: Int -> (x::Int, {v:Int | x <= v}) @-}
    incrPair i = (i, i+1)

Internally dependent pairs are implemented using abstract refinement types.
That is `(x::a, {v:b | p x})` desugars to `(a,b)<\x -> {v:b | p x}>`.

## Invariants

LH lets you locally associate invariants with specific data types.

For example, in [tests/measure/pos/Using00.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/measure/pos/Using00.hs) every
list is treated as a `Stream`. To establish this local invariant one can use the
`using` declaration

    {-@ using ([a]) as  {v:[a] | (len v > 0)} @-}

denoting that each list is not empty.

Then, LiquidHaskell will prove that this invariant holds, by proving that *all
calls* to List's constructors (ie., `:` and `[]`) satisfy it, and
will assume that each list element that is created satisfies
this invariant.

With this, at the [above](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/measure/neg/Using00.hs) test LiquidHaskell
proves that taking the `head` of a list is safe.
But, at [tests/measure/neg/Using00.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/measure/neg/Using00.hs) the usage of
`[]` falsifies this local invariant resulting in an "Invariant Check" error.

**WARNING:** There is an older _global_ invariant mechanism that
attaches a refinement to a datatype globally.
Do not use this mechanism -- it is *unsound* and about to
deprecated in favor of something that is [actually sound](https://github.com/ucsd-progsys/liquidhaskell/issues/126)

For example,  the length of a list cannot be negative

    {-@ invariant {v:[a] | (len v >= 0)} @-}

LiquidHaskell can prove that this invariant holds, by proving that all List's
constructors (ie., `:` and `[]`) satisfy it.(TODO!) Then, LiquidHaskell
assumes that each list element that is created satisfies
this invariant.

## Rewriting

**Status:** `experimental`

You use the `rewriteWith` annotation to indicate equalities that PLE will apply automatically. For example, suppose that you have proven associativity
of `++` for lists.

``` haskell
{-@ assoc :: xs:[a] -> ys:[a] -> zs:[a] 
          -> { xs ++ (ys ++ zs) == (xs ++ ys) ++ zs } @-}
```

Using the `rewriteWith` annotation, PLE will automatically apply the equality for associativity whenever it encounters an expression of the form `xs ++ (ys ++ zs)` or `(xs ++ ys) ++ zs`. For example, you can prove `assoc2` for free.

``` haskell
{-@ rewriteWith assoc2 [assoc] @-} 
{-@ assoc2 :: xs:[a] -> ys:[a] -> zs:[a] -> ws:[a]
          -> { xs ++ (ys ++ (zs ++ ws)) == ((xs ++ ys) ++ zs) ++ ws } @-}
assoc2 :: [a] -> [a] -> [a] -> [a] -> ()
assoc2 xs ys zs ws = () 
```

You can also annotate a function as being a global rewrite rule by using the
`rewrite` annotation, in which case PLE will apply it across the entire module.

``` haskell
{-@ rewrite assoc @-}
{-@ assoc :: xs:[a] -> ys:[a] -> zs:[a] 
          -> { xs ++ (ys ++ zs) == (xs ++ ys) ++ zs } @-}
```

### Lemmas with side conditions

A rewrite rule can have hypotheses and a conclusion that is not an equality.

``` haskell
{-@ rewrite memberSub @-}
{-@ memberSub :: x:Int -> m0:[Int] -> m1:[Int]
      -> { member x m0 => subsetOf m0 m1 => member x m1 } @-}

{-@ proof :: x:Int -> m0:[Int] -> m1:[Int]
      -> {v:() | member x m0 && subsetOf m0 m1} -> {member x m1} @-}
proof _ _ _ _ = ()
```

([full test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/ReWriteSide1.hs))

The result refinement of a rewrite has the shape

    bexp := bexp => bexp | e <=> e | bexp && bexp | e == e | e

where each `e` is a *component*: an expression that is not itself a `==`, `<=>`,
`=>` or `&&`. For example, `a || b` and `not (p x)` are components, and the
sides of an equality may contain different variables (`f x == g y`)
([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/ReWrite11.hs)).

Conjunctions in hypotheses and conclusions are split, so the lemma
`p x && q x => q x && r x` proves `r x` from `p x && q x`
([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/ReWriteSide7.hs)).

The variables of a lemma are instantiated by matching its components against
*candidate* expressions found in the goal, in the hypotheses and in the
equalities PLE discovers. Several components can be matched by different
candidates.

In `p x => q x y => r y => s x y`, the hypotheses `p x`, `q x y` and `r y` are
three separate assumptions, and the goal `s x y` is proved
([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/ReWriteSide8.hs)).
A lemma can also be completed with candidates from several constraints that
share them
([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/ReWriteSide5.hs)),
and the conclusion of an instantiated lemma is itself a candidate. With
`memberSub` above, `member x m0`, `subsetOf m0 m1` and `subsetOf m1 m2` prove
`member x m2` by using the lemma twice
([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/ReWriteSide2.hs)).

Candidates are matched according to their *polarity*. The hypotheses of a lemma
match assumptions and its conclusion matches goals. The lemma is used backwards
on a goal, where its hypotheses become new candidates that must be proved, and
forwards on an assumption, where its conclusion becomes a new candidate. The
sides of an equality match in either direction. Using the lemma in the wrong
direction does not prove anything: with `p x => q x`, the assumption `q x` does
not prove the goal `p x`
([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/neg/ReWriteSide4.hs)),
and the lemma is not used if the hypothesis does not hold
([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/neg/ReWriteSide5.hs),
[test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/neg/ReWriteSide3.hs)).

An instantiated equality rewrites an expression only once its hypotheses are
valid, and PLE retries the rewrite when new facts become available. In

``` haskell
{-@ rewrite mkLemma @-}
{-@ assume mkLemma :: x:Int -> m:[Int] -> { x > 0 => mk x m == cons' x m } @-}

{-@ proof :: a:{Int | a > 0} -> m:[Int] -> {hd (mk (inc a) m) == inc a} @-}
```

the hypothesis `inc a > 0` is valid only after PLE unfolds `inc`
([full test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/ReWriteSide6.hs)).
An equality lemma with side conditions is shown in
[this test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/ReWriteSide3.hs).

Malformed lemmas are reported as errors:

* an equality side that contains a top-level `==`, `<=>`, `=>` or `&&`, such as
  `{ (f x == f y) == z }`
  ([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/errors/ReWrite9.hs)),
  `{ (p x && q y) = f y }`
  ([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/errors/ReWrite11.hs)) or
  `{ (p x => q x) <=> f y }`
  ([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/errors/ReWrite12.hs));
* a variable that occurs in no component, such as `y` in `{ f x = g x }`
  ([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/errors/ReWrite7.hs)) or in
  `{ p x => q x }`
  ([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/errors/ReWrite13.hs));
* a variable that only occurs as a component by itself, such as in
  `xs` in `{ xs = ys ++ [] }`
  ([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/errors/ReWrite8.hs)) or
  `{ x = y }`
  ([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/errors/ReWrite14.hs)),
  since a bare variable would match every candidate.

## Limitations

Rewriting does not work if the lemma has parameters that contain inner
refinements, since the refinement of the elements cannot be checked as a
hypothesis. In the following, `xs` is a list of integers greater than 5
([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/errors/ReWrite5.hs)):

``` haskell
{-@ rw :: xs : [{ v: Int | v > 5 }] -> { filter lt5 xs = [] } @-}
```

On the other hand, this is fine:

``` haskell
{-@ rw2 :: {xs:[Int] | len xs == 5} -> { filter lt5 xs <= 5 } @-}
```

Rewriting works by pattern-matching candidate expressions against the
components of a lemma. Every quantified variable must occur in a component that
is not just a variable, otherwise the lemma could never be instantiated and an
error is reported.
Only candidates that PLE finds are matched, so a lemma whose variables are
determined only by an expression that never shows up in the constraint is not
used.

Lemma application chains are kept from diverging by checking the existence of
ordering constraints for every path that is explored
(as in [REST](https://github.com/zgrannan/rest]). For example,
`{ f x = g (S (S x)) }` does not loop ([test](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/ReWrite10.hs)).


## Formal Grammar of Refinement Predicates

### (C)onstants

    c := 0, 1, 2, ...

### (V)ariables

    v := x, y, z, ...

### (E)xpressions

    e := v                      -- variable
       | c                      -- constant
       | (e + e)                -- addition
       | (e - e)                -- subtraction
       | (c * e)                -- multiplication by constant
       | (v e1 e2 ... en)       -- uninterpreted function application
       | (if p then e else e)   -- if-then-else

### (R)elations

    r := ==               -- equality
       | /=               -- disequality
       | >=               -- greater than or equal
       | <=               -- less than or equal
       | >                -- greater than
       | <                -- less than

### (P)redicates

    p := (e r e)          -- binary relation
       | (v e1 e2 ... en) -- predicate (or alias) application
       | (p && p)         -- and
       | (p || p)         -- or
       | (p => p)         -- implies
       | (not p)          -- negation
       | true
       | false

## Specifying Qualifiers

There are several ways to specify qualifiers.

### By Separate `.hquals` Files

You can write qualifier files e.g. [Prelude.hquals](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/include/Prelude.hquals)..

If a module is called or imports

    Foo.Bar.Baz

Then the system automatically searches for

    include/Foo/Bar/Baz.hquals

### By Including `.hquals` Files

Additional qualifiers may be used by adding lines of the form:

    {-@ include <path/to/file.hquals> @-}

to the Haskell source. See, [this](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Meas5.hs) for example.


### In Haskell Source or Spec Files

Finally, you can specify qualifiers directly inside source (.hs or .lhs)
files by writing them as shown [here](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/QualTest.hs)

    {-@ qualif Foo(v:Int, a: Int) { v = a + 100 }  @-}


**Note** In addition to these, LiquidHaskell scrapes qualifiers from all
the specifications you write i.e.

1. all imported type signatures,
2. measure bodies and,
3. data constructor definitions.


## Termination Metrics

In recursive functions the *first* algebraic or integer argument should be decreasing.

The default decreasing measure for lists is length and Integers its value.

### Default Termination Metrics

The user can specify the *size* of a data-type in the data definition

```haskell
{-@ data L [llen] a = Nil | Cons { x::a, xs:: L a} @-}
```

In the above, the measure `llen`, which needs to be defined by the user
(see below), is defined as the *default metric* for the type `L a`. LH
will use this default metric to _automatically_ prove that the following
terminates:

```haskell
append :: L a -> L a -> L a  
append N           ys = ys
append (Cons x xs) ys = Cons x (append xs ys)
```

as, by default the *first* (non-function) argument with an
associated size metric is checked to be strictly terminating
and non-negative at each recursive call.

A default termination metric is a Haskell function that is proved terminating 
using structural induction. To deactivate structional induction check on the 
termination metric, use the `--trust-sizes` flag. 

### Explicit Termination Metrics

However, consider the function `reverse`:

```haskell
reverseAcc :: L a -> L a -> L a  
reverseAcc acc N           = acc
reverseAcc acc (Cons x xs) = reverseAcc (Cons x acc) xs
```

Here, the first argument does not decrease, instead
the second does. We can tell LH to use the second
argument using the *explicit termination metric*

```haskell
reverseAcc :: L a -> xs:L a -> L a / [llen xs]  
```  

which tells LH that the `llen` of the second argument `xs`
is what decreases at each recursive call.

Decreasing expressions can be arbitrary refinement expressions, e.g.,

```haskell
{-@ merge :: Ord a => xs:L a -> ys:L a -> L a / [llen xs + llen ys] @-}
```

states that at each recursive call of `merge` the _sum of the lengths_
of its arguments will decrease.

Consider that you might need to [use a _lemma_ to manually inject additional
post-conditions](#lemmas-for-termination-checks) into the constraint environment
for the termination check to succeed.

### Lexicographic Termination Metrics

Some functions do not decrease on a single argument, but rather a
combination of arguments, e.g. the Ackermann function.

```haskell
{-@ ack :: m:Int -> n:Int -> Nat / [m, n] @-}
ack m n
  | m == 0          = n + 1
  | m > 0 && n == 0 = ack (m-1) 1
  | m > 0 && n >  0 = ack (m-1) (ack m (n-1))
```

In all but one recursive call `m` decreases, in the final call `m`
does not decrease but `n` does. We can capture this notion of `m`
normally decreases, but if it does not, `n` will decrease with a
*lexicographic* termination metric `[m, n]`.

An alternative way to express this specification is by annotating
the function's type with the appropriate *numeric* decreasing expressions.
As an example, you can give `ack` a type

    {-@ ack :: m:Nat -> n:Nat -> Nat / [m,n] @-}

stating that the *numeric* expressions `[m, n]` are lexicographically decreasing.

### Mutually Recursive Functions

When dealing with mutually recursive functions you may run into a
situation where the decreasing parameter must be measured *across* a
series of invocations, e.g.

```haskell
even :: Int -> Bool
even 0 = True
even n = odd (n-1)

odd :: Int -> Bool
odd  n = not (even n)
```

In this case, you can introduce a ghost parameter that *orders the functions*

```haskell
{-@ isEven :: n:Nat -> Bool / [n, 0] @-}
isEven :: Int -> Bool
isEven 0 = True
isEven n = isOdd (n-1)

{-@ isOdd :: n:Nat -> Bool / [n, 1] @-}
isOdd :: Int -> Bool
isOdd  n = not $ isEven n
```

thus recovering a decreasing measure for the pair of functions, the
pair of arguments. This can be encoded with the lexicographic
termination annotation as shown above.
See [tests/pos/mutrec.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/develop/tests/pos/Mutrec.hs)
for the full example.

### Automatic Termination Metrics

Apart from specifying a specific decreasing measure for
an Algebraic Data Type, the user can specify that the ADT
follows the expected decreasing measure by

```haskell
{-@ autosize L @-}
```

Then, LH will define an instance of the function `autosize`
for `L` that decreases by 1 at each recursive call and use
`autosize` at functions that recurse on `L`.

For example, `autosize L` will refine the data constructors
of `L a` with the `autosize :: a -> Int` information, such
that

```haskell
Nil  :: {v:L a | autosize v = 0}
Cons :: x:a -> xs:L a -> {v:L a | autosize v = 1 + autosize xs}
```

Also, an invariant that `autosize` is non negative will be generated

```haskell
invariant  {v:L a| autosize v >= 0 }
```

This information is all LiquidHaskell needs to prove termination
on functions that recurse on `L a` (on ADTs in general.)

A field whose own type is autosized counts towards the size, so the size grows
along the edges between mutually recursive types

```haskell
{-@ autosize Tree @-}
{-@ autosize Forest @-}
data Tree   = Leaf Int | Node Forest
data Forest = Nil | Cons Tree Forest
```

refines the constructors of both types with

```haskell
Node :: f:Forest -> {v:Tree | autosize v = 1 + autosize f}
Cons :: t:Tree -> f:Forest -> {v:Forest | autosize v = 1 + autosize t + autosize f}
```

A field of a type that is not autosized itself, `[Tree]` for instance,
contributes nothing.

A group of mutually recursive functions gets one size function for the whole
group, so the parameter it decreases on must have the same type in every
function of the group. A group that recurses on, say, both an `L a` and a
`[a]` is rejected with

```
The decreasing parameters should be of same type
```

and needs an explicit termination expression instead.

### Disabling Termination Checking

To *disable* termination checking for `foo` that is,
to *assume* that it is terminating you can write

```haskell
{-@ lazy foo @-}
```

Be mindful that static checks become unsound in functions that do not terminate.
For instance,

```haskell
module Test where

{-@ lazy foo @-}
{-@ foo :: Int -> { false } @-}
foo :: Int -> Int
foo i = 1 + foo i

{-@ lazy false @-}
{-@ false :: { false } @-}
false :: ()
false = false

{-@ terminates :: { false } @-}
terminates :: ()
terminates = ()
```

The top-level proof of `false` in the above module effectively makes all checks
in the rest of the module to pass. Without such a proof, Liquid Haskell would
reject the definition of `terminates`.

### Common Termination Issues

Sometimes, you may encounter errors with the termination checker even for functions that seem obviously terminating. Consider this example with nested data structures:

```haskell
-- | Measure for a list
{-@ measure myLen @-}
myLen :: [a] -> Int
myLen ([]) = 0
myLen ((_x:xs)) = 1 + myLen xs

-- | Data structure hiding a list internally
data Foo a = Foo [a] deriving Show

-- | Measure for Foo which delegates to the measure for a list
{-@ measure fooLen @-}
fooLen :: Foo a -> Int
fooLen (Foo xs) = myLen xs

-- | Size annotation for Foo
{-@ data Foo [fooLen] a @-}

-- | This function will cause a termination error
fooLen2 :: Foo a -> Int
fooLen2 (Foo []) = 0
fooLen2 (Foo (_x:xs)) = 1 + fooLen2 (Foo xs)
```

LiquidHaskell will reject `fooLen2` with an error like:

```
Liquid Type Mismatch

The inferred type
  VV : {v : Foo a | fooLen v == myLen xs && v == Foo xs}

is not a subtype of the required type
  VV : {VV : Foo a | fooLen VV < fooLen ?a && fooLen VV >= 0}
```

The error occurs because the termination checker adds two constraints:

1. `fooLen VV < fooLen ?a` - The size of the recursive argument must decrease
2. `fooLen VV >= 0` - The measure must have a lower bound

While the first constraint is satisfied (we're processing a smaller list), LiquidHaskell cannot automatically determine that `fooLen` always returns a non-negative value.

The solution is to specify that `myLen` returns a natural number:

```haskell
{-@ myLen :: [a] -> Nat @-}
myLen :: [a] -> Int
myLen ([]) = 0
myLen ((_x:xs)) = 1 + myLen xs
```

Where `Nat` is a predefined alias for `{v:Int | v >= 0}`. With this addition, LiquidHaskell knows that `myLen` (and by extension `fooLen`) never returns a negative value, and the termination check passes.

This example illustrates an important point: when defining measures for use in termination checking, you often need to explicitly specify that they return non-negative values.

## Relational Types

**Status:** `experimental`

LH supports relational specifications that automatically compare two expressions. The implementation is based on an algorithmic subsystem of [Relational Higher-Order Logic](https://dl.acm.org/doi/10.1145/3110265).

### Example: Proving Monotonicity of Increment

In this example, we are going to prove monotonicity of an increment function. First, we define a function:

```haskell
incr :: Int -> Int 
incr = (+ 1)
```

Monotonicity states that for any `x1, x2 :: Int` such that `x1 < x2`, inequality `incr x1 < incr x2` holds. This can be expressed as a comparison property on `incr`.

```haskell
{-@ relational incr ~ incr :: { x1:Int -> Int 
                              ~ x2:Int -> Int 
                              | x1 < x2 :=> r1 x1 < r2 x2 } @-}
```

Relational signature starts with the keyword `relational`. Next, it contains two functions being compared `incr ~ incr`. To prove monotonicity, we compare `incr` to itself. In the general case, it is possible to compare two different functions.

Related expressions are followed by their type signatures `x1:Int -> Int` and `x2:Int -> Int` separated with a tilde. The last component of the signature is a predicate `x1 < x2 :=> r1 x1 < r2 x2`. 

Binders `x1` and `x2` refer to the functions' arguments. Keywords `r1` and `r2` are aliases for lhs `incr` and rhs `incr` respectively. The predicate is logically equivalent to `x1 < x2 => r1 x1 < r2 x2`. Implication symbol `:=>` separates the precondition on the arguments from the postcondition on the return values.

### Relational Predicate Syntax

A relational predicate is a sequence of clauses separated by top-level implication connectives `:=>` (logically equivalent to `=>`):

```
x1 < x2 :=> y1 < y2 :=> r1 x1 y1 < r2 x2 y2
^^^^^^^     ^^^^^^^     ^^^^^^^^^^^^^^^^^^^
  1st         2nd            3rd clause               
```

* Number of Clauses

    The number of clauses must match the number of arguments of each of the compared expressions. Hence, a relational signature can only be assigned to two expressions with the same number of arguments. 

    ```haskell
    plus :: Int -> Int -> Int 
    plus = (+)

    -- clauses == arguments + 1
     
    {-@ relational plus ~ plus :: { x1:Int   -> y1:Int   -> Int 
                                  ~ x2:Int   -> y2:Int   -> Int
                                  | x1 < x2 :=> y1 < y2 :=> r1 x1 y1 < r2 x2 y2 } @-}
                                    ^^^^^^^     ^^^^^^^     ^^^^^^^^^^^^^^^^^^^    
    ```
    
    For example, function `incr` has 1 argument. Its relational predicate has 1 implication that separates the precondition from the postcondition: `x1 < x2 :=> r1 x1 < r2 x2`. 
    
    Nested, non-top-level implications are allowed, e.g. `(true => x1 < x2) :=> (r1 x1 < r2 x2)`.

* Argument Scopes

    Similar to the number of clauses, the order of the argument introduction must match that of the compared functions. A binder that appears in _ith_ clause of the predicate must appear on _ith_ position in the function argument list or earlier.

    These relational signatures are syntactically invalid:
    ```haskell
    -- ERROR: clauses < arguments + 1 

    {-@ relational plus ~ plus :: { x1:Int -> y1:Int -> Int 
                                  ~ x2:Int -> y2:Int -> Int
                                  | x1 < x2 && y1 < y2 :=> r1 x1 y1 < r2 x2 y2 } @-}


    -- ERROR: y1 and y2 used before their introduction

    {-@ relational plus ~ plus :: { x1:Int -> y1:Int -> Int 
                                  ~ x2:Int -> y2:Int -> Int
                                  | y1 < y2 :=> x1 < x2 :=> r1 x1 y1 < r2 x2 y2 } @-}

    ```
    

    Correct versions could look like this:
    ```haskell
    {-@ relational plus ~ plus :: { x1:Int   -> y1:Int   -> Int 
                                  ~ x2:Int   -> y2:Int   -> Int
                                  | x1 < x2 :=> y1 < y2 :=> r1 x1 y1 < r2 x2 y2 } @-}

    {-@ relational plus ~ plus :: { x1:Int -> y1:Int -> Int 
                                  ~ x2:Int -> y2:Int -> Int
                                  | true :=> x1 < x2 && y1 < y2 :=> r1 x1 y1 < r2 x2 y2 } @-}

    {-@ relational plus ~ plus :: { x1:Int -> y1:Int -> Int 
                                  ~ x2:Int -> y2:Int -> Int
                                  | true :=> true :=> x1 < x2 => y1 < y2 => r1 x1 y1 < r2 x2 y2 } @-} 
    ```

### Provided Guarantees

For all possible inputs of the two compared functions, it is guaranteed that the relational predicate holds. 

### Running Relational Checks

Enable reflection. 

In the command line:

    liquid --reflection path/to/File.hs

Or in a Haskell source file: 

    {-@ LIQUID --reflection @-}

### Current limitations

- No support for abstract refinements. All abstract refinements are erased before relational typechecking. Notably, this happens for the standard list `[a]` and tuple `(a, b)` types!

- Limited support for higher-order relational signatures. Use `!=>` instead of `:=>` after the function arguments to enable higher-order checking.

## Lazy Variables

A variable can be specified as `lazyvar` to defer its checking until it is used. This is useful in cases where a variable is defined in a `where` clause and should only be checked in the context where it is used.

For example, consider the following code:

```haskell
{-@ safeDiv :: Int -> {v:Int | v /= 0} -> Int @-}
safeDiv :: Int -> Int -> Int
safeDiv x y
  | y == 0 = help
  | otherwise = x `div` y
  where
    {-@ lazyvar help @-}
    help = error "lol"
```

In this example, the `lazyvar` annotation on `help` ensures that the check for `help` is deferred until it is used. Without this annotation, LiquidHaskell would incorrectly report an error like `Error: Liquid Type Mismatch`.

The refinement types of lazy variables are ignored: a signature like `{-@ help :: {v:Int | v > 0} @-}` is not checked against the definition of `help`, nor assumed where `help` is used, and LiquidHaskell warns about it. Instead of using `lazyvar`, the scope of the binding can be reduced to where it is needed, so that it is checked with the conditions that guard its use, and its signature is used:

```haskell
{-@ percent :: Nat -> Nat -> Nat @-}
percent :: Int -> Int -> Int
percent done total
  | total == 0 = 0
  | otherwise =
      let {-@ p :: Nat @-}
          p = (100 * done) `div` total
       in p
```

Here the definition of `p` is checked knowing that `total` is not zero, and the signature of `p` is checked too. If `p` were defined in a `where` clause, the division would be rejected without `lazyvar`, and the signature would be ignored with it.

## Stratified Types

Liquid Haskell disallows arbitrary user-defined data types, since some
can be used to derive inconsistencies in the refinement logic.

```haskell
data Evil a = Very (Evil a -> a)

{-@ type Bot = {v:() | false} @-}

{-@ bad :: Evil Bot -> Bot @-}
bad :: Evil () -> ()
bad (Very f) = f (Very f)

{-@ worse :: Bot @-}
worse :: ()
worse = bad (Very bad)
```

This definition is rejected by Liquid Haskell’s [positivity
checker](https://ucsd-progsys.github.io/liquidhaskell/options/#positivity-check),
which enforces that recursive occurrences of a data type only appear
in **positive** positions (to the right of function arrows).
Positivity is a *sufficient* condition for logical consistency but not
a *necessary* one. Some definitions that fail the positivity check are
still well-founded and consistent. A class of those are **stratified
types**.

### Definition

A **stratified type** is a data type indexed with `Ix` from
`Language.Haskell.Liquid.ProofCombinators`, where all recursive
occurrences of the type:
- appear under `Ix`, and
- are indexed by **strictly smaller** values than the index of the
  constructor itself.

This controlled form of non positive types preserves consistency while
allowing more expressive data definitions.

### Example

The following defines values of the simply typed lambda calculus as a
stratified type:

```haskell
data Ty = TInt | TFun Ty Ty

{-@ stratified Val @-}
data Val where
  {-@ VInt :: Int -> Ix Val TInt @-}
  VInt :: Int -> Val

  {-@ VFun :: t1:Ty -> t2:Ty
           -> (Ix Val t1 -> Ix Val t2)
           -> Ix Val (TFun t1 t2) @-}
  VFun :: Ty -> Ty -> (Val -> Val) -> Val
```

## Using Lemmas

Sometimes additional context information is needed to verify a specification.
To accomplish this, we can use [lemmas](https://en.wikipedia.org/wiki/Lemma_(mathematics)).

The `Language.Haskell.Liquid.ProofCombinators` module provides the `?` combinator,
which is an infix variant of `const` optimized to pass the post-condition of its
second argument to the constraint environment of its first argument.
For instance, `e ? lemma` makes the post-condition of `lemma`
available when checking expression `e`.

Schematically, `?` allows to use the `q x` to check that `e` satisfies `p x e`
in the following function.

```haskell
f :: x:t0 -> {v:t1 | p x v}
f x = e ? lemma x

lemma :: y:t0 -> { q y }
lemma = ...
```

Bindings inside a `where` clause or `let` expression can be used
to accomplish this as well:

```haskell
f :: x:t0 -> {v:t1 | p x v}
f x = e
  where
    -- the lemma0 binding is unused by e, but it is still available
    -- for Liquid Haskell to use it
    lemma0 = lemma x

-- alternatively

f :: x:t0 -> {v:t1 | p x v}
f x =
  let -- the lemma0 binding is unused by e, but it is still available
      -- for Liquid Haskell to use it
      lemma0 = lemma x
   in e
```

Note that there are some differences between the two approaches:

- Scope: `?` inserts the lemma's post-condition into the constraint environment
  of the expression's value (`e` in the examples above) only,
  for example:
  `(f e) ? lemma` passes `lemma`'s post-condition to `f e` constraint environment,
  but if a subtyping constraint at `e` needs the `lemma` too, you would need to write
  `(f (e ? lemma)) ? lemma`.
  In comparison, the binding approach is less precise about where the lemma is inserted:
  it makes its post-condition available in all the constraint environments generated
  at locations having the binder in scope,
  so `let lemma0 = lemma in f e` applies the `lemma` to both `e` and `f e`.
- The binding approach has the advantage that the lemmas appear
  with their given names in the environments that show up in error messages.

### Lemmas for termination checks

Sometimes proving termination with [termination metrics](#termination-metrics)
needs to introduce lemmas too. This might be because the metrics use non-linear
arithmetic, or because the proof obligations require facts not available by
default.

Consider the following example, where termination of function `f` fails.

```haskell
{-@ LIQUID "--ple" @-}

{-@ reflect ms @-}
{-@ ms :: [[Int]] -> Nat @-}
ms :: [[Int]] -> Int
ms [] = 0
ms (x:xs) = 1 + m x + ms xs

{-@ reflect m @-}
{-@ m :: xs:[Int] -> {v:Nat | len xs = v}  @-}
m :: [Int] -> Int
m [] = 0
m (_:xs) = 1 + m xs

{-@ f :: xs:[[Int]] -> Int / [ms xs] @-}
f :: [[Int]] -> Int
f [] = 0
f ([]:xs) = 1 + f xs
f ((_:y):xs) = 1 + f (y:xs)
```

The termination checks require firstly that the metric is non-negative
on the argument of every recursive call to `f`.

```haskell
ms xs >= 0 -- (1)

ms (y:xs) >= 0 -- (2)
```

And then termination checks also require that the metrics decrease.

```haskell
ms ([]:xs) > ms xs -- (3)

ms ((_:y):xs) > ms (y:xs) -- (4)
```

Now let's go over the reasoning that LH needs to prove each inequality.

* (1) and (2) are true because `ms` produces a `Nat` value, where `Nat` stands for `{v:Int | v >= 0}`.

* (3) is true because of the following proof.
```haskell
ms ([]:xs)
==  -- unfolding ms (via ple)
1 + m [] + ms xs
>   -- 1 > 0
m [] + ms xs
==  -- unfolding m (via ple)
ms xs
```

* And (4) is true because of the following proof.
```haskell
ms ((_:y):xs)
==  -- unfolding ms (via ple)
1 + m (_:y) + ms xs
>   -- 1 > 0
m (_:y) + ms xs
==  -- unfolding of m (via ple)
1 + m y + ms xs
==  -- unfolding of ms (via ple)
ms (y:xs)
```

Liquid Haskell can check conditions (3) and (4) without further lemmas.
In the case of conditions (1) and (2), Liquid Haskell needs
to be given the facts that `ms xs` and `ms (y:xs)` produce a `Nat` respectively.
Adding these facts as lemmas allows Liquid Haskell to check all of
the conditions.

```Haskell
{-@ f :: xs:[[Int]] -> Int / [ms xs] @-}
f :: [[Int]] -> Int
f [] = 0
f ([]:xs) = 1 + f xs
  where
    _lemma0 = ms xs
f ((_:y):xs) = 1 + f (y:xs)
  where
    _lemma1 = ms (y:xs)
```

Where, in general, `ms xs` constitutes a proof of `{v:Int | v == ms xs && v >= 0}`.

We can insert the lemmas with the `?` operator as well. In that case
we need to insert the lemmas at the arguments of the recursive calls.

```haskell
import Language.Haskell.Liquid.ProofCombinators ((?))
...

f ([]:xs) = 1 + f (xs ? ms xs)
f ((_:y):xs) = 1 + f ((y:xs) ? ms (y:xs))
```

Alternatively, replacing `reflect` by `measure` makes the lemmas unnecessary,
since measures do make the required facts available when checking the conditions.
Though this is not a general solution for every case where termination checks
require additional facts.
