{-@ LIQUID "--expect-error-containing=The signature of `ExportedPredicateHoleAlias.g` is exported but has a refinement hole" @-}
-- Like ExportedPredicateHole, but the refinement hole comes from a type alias.
module ExportedPredicateHoleAlias (g) where

{-@ type T = {v:Int | _} @-}

{-@ g :: x:Int -> T @-}
g :: Int -> Int
g x = x
