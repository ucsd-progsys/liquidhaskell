{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | `1 / 2 :: Rational` is not 0. This used to be SAFE with the
--   `embed Ratio * as int` workaround, which truncated the division (#2807).
module T2807 where

import Data.Ratio

{-@ embed Ratio * as real @-}

{-@ half :: {v:Rational | v == 0.0} @-}
half :: Rational
half = 1 / 2
