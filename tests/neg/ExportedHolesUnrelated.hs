{-@ LIQUID "--expect-error-containing=ExportedHolesUnrelated.hs:11:1" @-}
-- A refinement hole exported by ExportedHolesLib used to be solved as False
-- in this module, and then every check here passed, even the one below that
-- doesn't use anything from ExportedHolesLib (#2410).
module ExportedHolesUnrelated where

import ExportedHolesLib ()

{-@ a :: {v:Int | v == 6} @-}
a :: Int
a = 5
