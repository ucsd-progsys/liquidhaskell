{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Like T2832, but the module that reexports the names is imported with a
-- qualifier, so the class is in scope only as @LibB.HasInt@ (#2832).
module T2832Qual where

import qualified T2832LibB as LibB

{-@ two :: {v:Int | v == LibB.incr 1} @-}
two :: Int
two = 2

{-@ test :: LibB.HasInt a => x:a -> {v:Int | v == LibB.int x} @-}
test :: LibB.HasInt a => a -> Int
test x = LibB.int x
