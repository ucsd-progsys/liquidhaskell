{-@ LIQUID "--expect-error-containing=ExportedHolesImported.hs:10:1" @-}
-- f3 has a refinement hole in ExportedHolesLib, which is replaced with True
-- because f3 is exported. Here f3 only has the type Int (#2410).
module ExportedHolesImported where

import ExportedHolesLib (f3)

{-@ c3 :: {v:Int | v == 5} @-}
c3 :: Int
c3 = f3
