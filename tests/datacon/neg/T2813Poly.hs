{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | The spec of a newtype is checked when a polymorphic value is wrapped all
-- at once (#2813).
module T2813Poly where

newtype NonEmpty a = NonEmpty [a]
{-@ newtype NonEmpty a = NonEmpty {elems :: {v:[a] | len v > 0}} @-}

empty :: NonEmpty a
empty = NonEmpty []
