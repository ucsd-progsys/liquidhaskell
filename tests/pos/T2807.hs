-- | `Ratio` is embedded as `real` by default, so `/` on `Rational` is real
--   division and specs can state exact rational values (#2807).
module T2807 where

import Data.Ratio

{-@ half :: {v:Rational | v == 1.0 / 2.0} @-}
half :: Rational
half = 1 / 2
