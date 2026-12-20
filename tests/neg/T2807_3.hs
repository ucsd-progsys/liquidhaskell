{-@ LIQUID "--expect-any-error" @-}
-- | `1 / 2` in a spec is real division, not integer division (#2807).
module T2807_3 where

import Data.Ratio

{-@ embed Ratio * as real @-}

{-@ half :: {v:Rational | v == 1 / 3} @-}
half :: Rational
half = 1 / 2
