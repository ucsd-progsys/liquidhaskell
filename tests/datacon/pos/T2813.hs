-- | Values that satisfy the spec of a newtype with a type parameter are
-- accepted, however GHC casts them (#2813).
module T2813 where

newtype NonEmpty a = NonEmpty [a]
{-@ newtype NonEmpty a = NonEmpty {elems :: {v:[a] | len v > 0}} @-}

singleton :: a -> NonEmpty a
singleton x = NonEmpty [x]

two :: NonEmpty Int
two = NonEmpty [1, 2]

-- a polymorphic value, wrapped all at once
emptyLists :: NonEmpty [a]
emptyLists = NonEmpty [[]]
