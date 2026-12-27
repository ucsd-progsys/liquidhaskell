{-@ LIQUID "--expect-error-containing=T2863.hs:10:1" @-}
{-@ LIQUID "--typeclass" @-}

-- | The class measure @len@ can be used in specifications with --typeclass
-- (#2863).
module T2863 where

{-@ g :: xs:[a] -> { v:Int | v == len xs + 1 } @-}
g :: [a] -> Int
g = length
