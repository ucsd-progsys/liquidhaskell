{-@ LIQUID "--expect-error-containing=T2832.hs:14:1" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A wrong claim about a reflected function that is in scope through a module
-- that reexports it is rejected (#2832).
module T2832 where

import T2832LibB

{-@ three :: {v:Int | v == incr 1} @-}
three :: Int
three = 3
