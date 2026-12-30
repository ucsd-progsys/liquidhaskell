{-# OPTIONS_GHC -O1 #-}

-- | This module tests that the fields that GHC unpacks with -O1 are told apart,
-- also when they have different types, or when some fields are not unpacked.
module UnpackFields where

data Point = Point { px :: !Int, py :: !Int }

{-@ measure px @-}
{-@ measure py @-}

{-@ next :: p:Point -> {q:Point | px q == px p + 1 && py q == py p + 1} @-}
next :: Point -> Point
next (Point a b) = Point (a + 1) (b + 1)

data Mixed = Mixed !Char !Double

-- The refinement of the lazy field mentions the unpacked one.
data Span = Span !Int Int

{-@ data Span = Span { from :: Int, to :: {v:Int | from <= v} } @-}

{-@ width :: Span -> {v:Int | 0 <= v} @-}
width :: Span -> Int
width (Span a b) = b - a

data Row = Row !Int (Int, Int) [Int] [Int]

{-@ data Row = Row { idx :: Int, pair :: (Int, Int), three :: {v:[Int] | len v == 3}, rest :: [Int] } @-}

{-@ getThree :: Row -> {v:[Int] | len v == 3} @-}
getThree :: Row -> [Int]
getThree (Row _ _ t _) = t
