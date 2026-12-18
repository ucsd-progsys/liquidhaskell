{-@ LIQUID "--expect-error-containing=T2832Qual.hs:14:1" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A wrong claim about a class method that is in scope only with a qualifier
-- is rejected (#2832).
module T2832Qual where

import qualified T2832LibB as LibB

{-@ test :: LibB.HasInt a => x:a -> {v:Int | v == LibB.int x + 1} @-}
test :: LibB.HasInt a => a -> Int
test x = LibB.int x

