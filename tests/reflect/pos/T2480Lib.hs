{-@ LIQUID "--reflection" @-}

module T2480Lib where

-- GHC generalizes go to @forall a. [a] -> Int@, since it does not use the
-- type variable of lenPlus.
{-@ reflect lenPlus @-}
lenPlus :: Int -> [a] -> Int
lenPlus k = go
  where
    go [] = k
    go (_:xs) = 1 + go xs
