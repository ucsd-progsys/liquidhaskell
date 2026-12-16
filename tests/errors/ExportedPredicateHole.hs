{-@ LIQUID "--expect-error-containing=The signature of `ExportedPredicateHole.g` is exported but has a refinement hole" @-}
-- A refinement hole in an exported signature is inferred from the uses in
-- this module only. Here there are none, so it would be solved as False,
-- and modules importing g could prove anything.
module ExportedPredicateHole (g) where

{-@ g :: x:Int -> {v:Int | _} @-}
g :: Int -> Int
g x = x
