{-@ LIQUID "--expect-error-containing=T2832Reexport.hs:13:1" @-}
{-@ LIQUID "--typeclass" @-}

-- | A wrong claim about a class lifted in several imported modules is
-- rejected (#2832).
module T2832Reexport where

import T2832ReexportB
import T2832ReexportC

{-@ fromC :: Show a => x:a -> {v:String | v /= show x} @-}
fromC :: Show a => a -> String
fromC x = descC x
