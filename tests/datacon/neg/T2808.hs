{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | Unwrapping a newtype keeps the refinements on its type arguments
-- (#2808), but nothing stronger.
module T2808 where

newtype Approved a = Approved a

{-@ use :: Approved {v:Int | 0 < v} -> {v:Int | 1 < v} @-}
use :: Approved Int -> Int
use (Approved n) = n
