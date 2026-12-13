-- | Refinements on the type arguments of a newtype are kept when the newtype
-- is unwrapped, as they are for data types (#2808).
module T2808 where

newtype Approved a = Approved a

{-@ approve :: Int -> Maybe (Approved {v:Int | 0 < v}) @-}
approve :: Int -> Maybe (Approved Int)
approve n
  | n > 0     = Just (Approved n)
  | otherwise = Nothing

{-@ use :: Approved {v:Int | 0 < v} -> {v:Int | 0 < v} @-}
use :: Approved Int -> Int
use (Approved n) = n

-- The same with a newtype spec, which used to crash.
newtype Checked a = Checked a
{-@ newtype Checked a = Checked a @-}

{-@ check :: Int -> Maybe (Checked {v:Int | 0 < v}) @-}
check :: Int -> Maybe (Checked Int)
check n
  | n > 0     = Just (Checked n)
  | otherwise = Nothing

{-@ useChecked :: Checked {v:Int | 0 < v} -> {v:Int | 0 < v} @-}
useChecked :: Checked Int -> Int
useChecked (Checked n) = n

-- GHC eta-reduces the axiom of this newtype, so it is unwrapped with an
-- application of the axiom to the type argument.
newtype Many a = Many [a]

{-@ useMany :: Many {v:Int | 0 < v} -> [{v:Int | 0 < v}] @-}
useMany :: Many Int -> [Int]
useMany (Many xs) = xs

-- A newtype spec that refines a field mentioning a type parameter.
newtype NonEmpty a = NonEmpty [a]
{-@ newtype NonEmpty a = NonEmpty {elems :: {v:[a] | len v > 0}} @-}

{-@ size :: NonEmpty a -> {v:Int | v > 0} @-}
size :: NonEmpty a -> Int
size (NonEmpty xs) = length xs
