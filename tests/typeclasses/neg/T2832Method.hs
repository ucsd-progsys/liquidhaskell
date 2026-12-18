{-@ LIQUID "--expect-error-containing=T2832Method.hs:14:1" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A wrong claim about a class method that is imported without its class is
-- rejected (#2832).
module T2832Method where

import T2832LibB (int)

{-@ test :: x:Bool -> {v:Int | v == int x + 1} @-}
test :: Bool -> Int
test x = int x
