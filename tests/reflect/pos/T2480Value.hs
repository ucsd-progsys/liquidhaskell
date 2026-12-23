{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--no-termination" @-}

-- | With the termination check disabled, local recursive values can be
-- reflected, as top-level ones can (#2480).
module T2480Value where

{-@ reflect firstOnes @-}
firstOnes :: Int -> Int
firstOnes n = case ones of
                (x:_) -> x + n
                [] -> n
  where
    ones = 1 : ones

{-@ firstOnesZero :: { firstOnes 0 == 1 } @-}
firstOnesZero :: ()
firstOnesZero = ()
