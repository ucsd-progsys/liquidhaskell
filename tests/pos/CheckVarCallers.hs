{-@ LIQUID "--check-var=half" @-}
-- | Checking a function that has a signature leaves its callers out: this module
-- would be refused if `misuse` was checked too.
module CheckVarCallers where

{-@ half :: n:Nat -> {m:Nat | m <= n} @-}
half :: Int -> Int
half n = n `div` 2

misuse :: Int
misuse = half (-1)
