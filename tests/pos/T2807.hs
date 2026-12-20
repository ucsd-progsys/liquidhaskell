-- | With `Ratio` embedded as `real`, `/` on `Rational` is real division, so
--   specs can state exact rational values (#2807).
module T2807 where

import Data.Ratio

{-@ embed Ratio * as real @-}

{-@ half :: {v:Rational | v == 1.0 / 2.0} @-}
half :: Rational
half = 1 / 2
