-- | Embedding `Ratio` as `real` explicitly is still accepted, and `/` on
--   `Rational` is real division (#2807).
module T2807EmbedReal where

import Data.Ratio

{-@ embed Ratio * as real @-}

{-@ half :: {v:Rational | v == 1.0 / 2.0} @-}
half :: Rational
half = 1 / 2
