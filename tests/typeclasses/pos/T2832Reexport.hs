{-@ LIQUID "--typeclass" @-}

-- | A class lifted in several imported modules, directly or through a
-- reexport, is the same class in the importing module (#2832).
module T2832Reexport where

import T2832ReexportB
import T2832ReexportC

{-@ fromA :: Show a => x:a -> {v:String | v == show x} @-}
fromA :: Show a => a -> String
fromA x = descA x

{-@ fromB :: Show a => x:a -> {v:String | v == show x} @-}
fromB :: Show a => a -> String
fromB x = descB x

{-@ fromC :: Show a => x:a -> {v:String | v == show x} @-}
fromC :: Show a => a -> String
fromC x = descC x
