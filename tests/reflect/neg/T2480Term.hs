{-@ LIQUID "--expect-error-containing=is not a subtype of the required type" @-}
{-@ LIQUID "--reflection" @-}

-- | Lifted local definitions still need to terminate (#2480).
module T2480Term where

{-@ reflect sumBad @-}
sumBad :: [Int] -> Int
sumBad = go
  where
    go [] = 0
    go (x:xs) = x + go (x:xs)
