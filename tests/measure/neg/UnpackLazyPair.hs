{-# OPTIONS_GHC -O1 #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

-- | GHC unpacks the first field with -O1, but not the pair. Splitting the pair
-- would give the refinement of the third field to the fourth one.
module UnpackLazyPair where

data Row = Row !Int (Int, Int) [Int] [Int]

{-@ data Row = Row { idx :: Int, pair :: (Int, Int), three :: {v:[Int] | len v == 3}, rest :: [Int] } @-}

{-@ getRest :: Row -> {v:[Int] | len v == 3} @-}
getRest :: Row -> [Int]
getRest (Row _ _ _ r) = r
