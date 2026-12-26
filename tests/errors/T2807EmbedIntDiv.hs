{-@ LIQUID "--expect-error-containing=Cannot check the refinements generated for this code" @-}
{-@ LIQUID "--expect-error-containing=Operands have non-real type int and int" @-}
{-@ LIQUID "--expect-error-containing=T2807EmbedIntDiv.hs:15:1" @-}
-- | With `Ratio` embedded as `int`, the refinement of `1 / 2` is ill-sorted,
--   since `/` is real division in the logic (#2807). LH reports an error at
--   the binding instead of crashing.
module T2807EmbedIntDiv where

import Data.Ratio

{-@ embed Ratio * as int @-}

{-@ half :: {v:Rational | v == 0} @-}
half :: Rational
half = 1 / 2
