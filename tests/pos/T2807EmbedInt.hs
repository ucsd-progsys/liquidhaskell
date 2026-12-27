-- | `Ratio` can still be embedded as `int`, as long as the refinements
--   don't use `/` on it (#2807).
module T2807EmbedInt where

import Data.Ratio

{-@ embed Ratio * as int @-}

{-@ add :: x:Rational -> y:Rational -> {v:Rational | v == x + y} @-}
add :: Rational -> Rational -> Rational
add x y = x + y
