{-@ LIQUID "--expect-error-containing=ExportedHolesArg.hs:12:1" @-}
-- g is exported, so the hole in its argument is replaced with True before
-- verification, and the body has to be correct for any argument.
--
-- If the hole were inferred, it would be solved as False because g has no
-- callers here, and the body would only be checked for impossible arguments.
-- Importers, though, could pass any argument (#2410).
module ExportedHolesArg (g) where

{-@ g :: {v:Int | _} -> {v:Int | v > 0} @-}
g :: Int -> Int
g x = x
