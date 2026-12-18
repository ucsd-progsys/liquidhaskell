{-@ LIQUID "--expect-error-containing=is not a subtype of the required type" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | The equations of a lifted local definition don't prove false claims (#2480).
module T2480 where

import Prelude hiding (foldr)
import Language.Haskell.Liquid.ProofCombinators

{-@ reflect foldr @-}
foldr :: (a -> b -> b) -> b -> [a] -> b
foldr f z = go
  where
    go [] = z
    go (x:xs) = f x (go xs)

{-@ reflect plus @-}
plus :: Int -> Int -> Int
plus x y = x + y

{-@ reflect oneTwo @-}
oneTwo :: [Int]
oneTwo = 1 : 2 : []

{-@ sumOneTwo :: { foldr plus 0 oneTwo == 4 } @-}
sumOneTwo :: Proof
sumOneTwo = trivial
