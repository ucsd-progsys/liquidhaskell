-- | Nested newtypes are wrapped and unwrapped with a single cast whose
-- coercion joins the axioms of each newtype with @;@. They keep the same
-- refinements as the single-level case (#2819).
module T2819 where

newtype Box a = Box a
newtype Outer a = Outer (Box a)

{-@ unwrapArg :: Outer {v:Int | 0 < v} -> {v:Int | 0 < v} @-}
unwrapArg :: Outer Int -> Int
unwrapArg (Outer (Box x)) = x

newtype Pos = Pos Int
{-@ newtype Pos = Pos {getPos :: {v:Int | 0 < v}} @-}
newtype W = W Pos
newtype V = V W

{-@ unwrapSpec :: W -> {v:Int | 0 < v} @-}
unwrapSpec :: W -> Int
unwrapSpec (W (Pos x)) = x

{-@ unwrapThree :: V -> {v:Int | 0 < v} @-}
unwrapThree :: V -> Int
unwrapThree (V (W (Pos x))) = x

wrapSpec :: W
wrapSpec = W (Pos 1)

wrapThree :: V
wrapThree = V (W (Pos 5))

-- An eta-reduced newtype inside another newtype
newtype Many a = Many [a]
newtype Bag a = Bag (Many a)

{-@ bagElems :: Bag {v:Int | 0 < v} -> [{v:Int | 0 < v}] @-}
bagElems :: Bag Int -> [Int]
bagElems (Bag (Many xs)) = xs

newtype NonEmpty a = NonEmpty [a]
{-@ newtype NonEmpty a = NonEmpty {elems :: {v:[a] | len v > 0}} @-}
newtype Wrapped a = Wrapped (NonEmpty a)

singleton :: a -> Wrapped a
singleton x = Wrapped (NonEmpty [x])

-- A polymorphic value wrapped in nested newtypes all at once
emptyLists :: Wrapped [a]
emptyLists = Wrapped (NonEmpty [[]])

{-@ size :: Wrapped a -> {v:Int | v > 0} @-}
size :: Wrapped a -> Int
size (Wrapped (NonEmpty xs)) = length xs
