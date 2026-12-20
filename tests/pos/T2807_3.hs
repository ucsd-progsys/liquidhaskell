-- | Integer literals in a real division are read as reals, so specs can
--   write `1 / 2` instead of `1.0 / 2.0` (#2807).
module T2807_3 where

import Data.Ratio

{-@ embed Ratio * as real @-}

{-@ half :: {v:Rational | v == 1 / 2} @-}
half :: Rational
half = 1 / 2

{-@ third :: x:Rational -> {v:Rational | v == x / 3} @-}
third :: Rational -> Rational
third x = x / 3

{-@ negHalf :: {v:Rational | v == (-1) / 2} @-}
negHalf :: Rational
negHalf = (-1) / 2
