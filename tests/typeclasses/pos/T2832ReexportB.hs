{-@ LIQUID "--typeclass" @-}

-- | Reexports T2832ReexportA, which lifted the class Show already (#2832).
module T2832ReexportB (module T2832ReexportA, descB) where

import T2832ReexportA

{-@ descB :: Show a => x:a -> {v:String | v == show x} @-}
descB :: Show a => a -> String
descB x = show x
