-- The rewrite of an instantiated equality lemma exposes a constructor, which
-- PLE can then unfold. The equality alone is not enough for the solver.
module ReWriteSide4 where

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ opaque-reflect isCons @-}
isCons :: Int -> [Int] -> [Int] -> Bool
isCons _ _ _ = True

{-@ reflect cons' @-}
cons' :: Int -> [Int] -> [Int]
cons' x xs = x : xs

{-@ reflect hd @-}
hd :: [Int] -> Int
hd (y:_) = y
hd []    = 0

{-@ rewrite consLemma @-}
{-@ assume consLemma :: x:Int -> m0:[Int] -> m1:[Int]
      -> { isCons x m0 m1 => m1 == cons' x m0 } @-}
consLemma :: Int -> [Int] -> [Int] -> ()
consLemma _ _ _ = ()

{-@ proof :: x:Int -> m0:[Int] -> m1:[Int]
      -> {v:() | isCons x m0 m1} -> {hd m1 == x} @-}
proof :: Int -> [Int] -> [Int] -> () -> ()
proof _ _ _ _ = ()
