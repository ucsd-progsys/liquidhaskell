{-@ LIQUID "--typeclass" @-}

-- | The class measure @len@ can be used in specifications with --typeclass
-- (#2863).
module T2863 where

{-@ g :: xs:[a] -> { v:Int | v == len xs } @-}
g :: [a] -> Int
g = length

{-@ append :: xs:[a] -> ys:[a] -> { v:[a] | len v == len xs + len ys } @-}
append :: [a] -> [a] -> [a]
append [] ys = ys
append (x:xs) ys = x : append xs ys
