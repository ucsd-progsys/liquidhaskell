-- Holes are allowed in exported signatures. Importing modules see True in
-- their place, as tested in neg/ExportedHolesImported (#2410).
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
