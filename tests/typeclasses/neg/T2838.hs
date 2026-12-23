{-@ LIQUID "--expect-error-containing=T2838.hs:11:1" @-}

-- | A wrong claim in a module that is not checked with @--typeclass@ and
-- imports a module where a class is lifted is rejected (#2838).
module T2838 where

import T2838Lib

{-@ two :: {v:Int | v == 2} @-}
two :: Int
two = 3
