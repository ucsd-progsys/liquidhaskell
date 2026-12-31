-- Well-sorted qualifiers are accepted, including polymorphic ones, whose sort
-- variables are instantiated by Liquid Fixpoint (#2851).
module WellSortedQualifiers where

data B = B Int

{-@ measure bLen @-}
bLen :: B -> Int
bLen (B n) = n

{-@ qualif Good(v:Int, x:Int) { v > x } @-}
{-@ qualif GoodLen(v:B, n:int) { bLen v > n } @-}
{-@ qualif Poly(v:a) { v < 0 } @-}
{-@ qualif PolyLen(v:[a], n:int) { len v = n } @-}

f :: Int -> Int
f x = x + 1
