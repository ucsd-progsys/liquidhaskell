-- The hypothesis of the lemma only becomes valid after PLE unfolds `inc`, so
-- the rewrite has to be retried in a later iteration.
module ReWriteSide6 where

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ reflect inc @-}
inc :: Int -> Int
inc x = x + 1

{-@ opaque-reflect mk @-}
mk :: Int -> [Int] -> [Int]
mk _ xs = xs

{-@ reflect cons' @-}
cons' :: Int -> [Int] -> [Int]
cons' x xs = x : xs

{-@ reflect hd @-}
hd :: [Int] -> Int
hd (y:_) = y
hd []    = 0

{-@ rewrite mkLemma @-}
{-@ assume mkLemma :: x:Int -> m:[Int] -> { x > 0 => mk x m == cons' x m } @-}
mkLemma :: Int -> [Int] -> ()
mkLemma _ _ = ()

{-@ proof :: a:{Int | a > 0} -> m:[Int] -> {hd (mk (inc a) m) == inc a} @-}
proof :: Int -> [Int] -> ()
proof _ _ = ()
