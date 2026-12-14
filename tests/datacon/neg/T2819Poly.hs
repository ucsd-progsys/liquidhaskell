{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | The spec of a newtype is checked when a polymorphic value is wrapped in
-- nested newtypes all at once (#2819).
module T2819Poly where

newtype NonEmpty a = NonEmpty [a]
{-@ newtype NonEmpty a = NonEmpty {elems :: {v:[a] | len v > 0}} @-}
newtype Wrapped a = Wrapped (NonEmpty a)

empty :: Wrapped a
empty = Wrapped (NonEmpty [])
