{-@ LIQUID "--expect-error-containing=Bad embedding of `Ratio`" @-}
{-@ LIQUID "--expect-error-containing=T2807EmbedInt.hs:9:11" @-}
-- | `Ratio` can only be embedded as `real`. With `int`, the refinement of
--   `1 / 2` is ill-sorted, since `/` is real division (#2807).
module T2807EmbedInt where

import Data.Ratio

{-@ embed Ratio * as int @-}

{-@ half :: {v:Rational | v == 0} @-}
half :: Rational
half = 1 / 2
