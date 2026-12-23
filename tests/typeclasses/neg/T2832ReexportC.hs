{-@ LIQUID "--typeclass" @-}

-- | Lifts the class Show independently of T2832ReexportA (#2832).
module T2832ReexportC where

{-@ descC :: Show a => x:a -> {v:String | v == show x} @-}
descC :: Show a => a -> String
descC x = show x
