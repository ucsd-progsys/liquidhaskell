{-@ LIQUID "--expect-error-containing=Maybe you meant one of: LibB.int" @-}
{-@ LIQUID "--expect-error-containing=Maybe you meant one of: LibB.incr" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}

-- | Unknown names in specifications get suggestions for class methods and
-- reflected functions in scope, with the qualifier they are in scope with
-- (#2836).
module T2836 where

import qualified T2832LibB as LibB

{-@ test :: LibB.HasInt a => x:a -> {v:Int | v == LibB.it x} @-}
test :: LibB.HasInt a => a -> Int
test x = LibB.int x

{-@ two :: {v:Int | v == LibB.incrr 1} @-}
two :: Int
two = 2
