{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A reflected function and a class method can be used in specifications when
-- they are in scope through a module that reexports them, and not through the
-- module that defines them (#2832).
module T2832 where

import T2832LibB

{-@ two :: {v:Int | v == incr 1} @-}
two :: Int
two = 2

{-@ test :: HasInt a => x:a -> {v:Int | v == int x} @-}
test :: HasInt a => a -> Int
test x = int x
