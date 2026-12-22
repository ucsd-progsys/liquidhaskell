{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A class method can be used in specifications when it is imported without
-- its class (#2832).
module T2832Method where

import T2832LibB (int)

{-@ test :: x:Bool -> {v:Int | v == int x} @-}
test :: Bool -> Int
test x = int x
