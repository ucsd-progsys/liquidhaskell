-- Type holes are allowed in exported signatures: they get the Haskell type,
-- and no refinement is inferred for them. Only refinement holes are rejected,
-- as in errors/ExportedPredicateHole.
module ExportedTypeHoles (g1, g2, g3) where

{-@ g1 :: x:_ -> {v:_ | true} @-}
g1 :: Int -> Int
g1 x = x

{-@ g2 :: _ -> _ @-}
g2 :: Int -> Int
g2 x = x

{-@ g3 :: _ @-}
g3 :: Int -> Int
g3 x = x
