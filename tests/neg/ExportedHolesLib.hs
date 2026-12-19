-- Helper for ExportedHolesUnrelated, ExportedHolesImported and
-- ExportedHolesAssume (#2410). This module itself must verify.
--
-- The refinement holes of exported names are replaced with True before
-- verification, so importers see the same signatures that are checked here.
module ExportedHolesLib (f1, f2, f3, f4, g, k) where

{-@ f1 :: _ @-}
f1 :: Int
f1 = 5

{-@ f2 :: {v:_ | _} @-}
f2 :: Int
f2 = 5

{-@ f3 :: {v:Int | _} @-}
f3 :: Int
f3 = 5

-- The element type has a hidden refinement hole.
{-@ f4 :: {v:_ | true} @-}
f4 :: [Int]
f4 = [5]

-- The holes of names that are not exported are still inferred.
{-@ f :: {v:_ | true} @-}
f :: [Int]
f = [5]

{-@ g :: [{v:Int | v == 5}] @-}
g :: [Int]
g = f

-- No specification, used by ExportedHolesAssume.
k :: Int
k = 5
