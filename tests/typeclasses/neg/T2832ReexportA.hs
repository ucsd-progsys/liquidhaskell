{-@ LIQUID "--typeclass" @-}

-- | Lifts the class Show, used in T2832Reexport (#2832).
module T2832ReexportA where

{-@ descA :: Show a => x:a -> {v:String | v == show x} @-}
descA :: Show a => a -> String
descA x = show x
