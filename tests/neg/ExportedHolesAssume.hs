{-@ LIQUID "--expect-error-containing=ExportedHolesAssume.hs:14:1" @-}
-- k is defined in another module, so there is no implementation here to infer
-- the hole in its assumed signature from. If the hole were kept, it would be
-- solved as False and the check below would pass (#2410).
module ExportedHolesAssume where

import ExportedHolesLib (k)

{-@ assume ExportedHolesLib.k :: {v:Int | _} @-}

-- a doesn't use k on purpose.
{-@ a :: {v:Int | v == 6} @-}
a :: Int
a = 5
