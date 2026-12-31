{-@ LIQUID "--expect-error-containing=Illegal qualifier specification for `BLenGt`" @-}
-- A measure applied to an argument of the wrong sort, as in the qualifier
-- removed in #2850 (#2851).
module IllSortedQualifierMeasure where

data B = B Int

{-@ measure bLen @-}
bLen :: B -> Int
bLen (B n) = n

{-@ qualif BLenGt(v:[B], n:int) { bLen v > n } @-}

f :: Int -> Int
f x = x + 1
