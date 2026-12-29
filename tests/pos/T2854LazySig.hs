-- | The signatures of lazy variables are ignored: they are not checked
-- against the definitions, nor assumed where the variables are used. LH warns
-- about them (#2854).
module T2854LazySig where

{-@ foo :: Int -> Int @-}
foo :: Int -> Int
foo x = if x > 0 then z else x
  where
    {-@ lazyvar z @-}
    {-@ z :: {v:Int | false} @-}
    z = 42
