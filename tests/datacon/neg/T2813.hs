{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | The spec of a newtype with a type parameter is checked when a value of
-- the newtype is constructed, also when GHC eta-reduces its axiom (#2813).
module T2813 where

newtype NonEmpty a = NonEmpty [a]
{-@ newtype NonEmpty a = NonEmpty {elems :: {v:[a] | len v > 0}} @-}

emptyInt :: NonEmpty Int
emptyInt = NonEmpty []
