{-# LANGUAGE NoImplicitPrelude #-}
-- | The default `real` embedding of `Ratio` is in effect even when the
--   Prelude is not imported (#2807).
module T2807NoPrelude where

import Data.Ratio (Rational)

{-@ g :: {v:Rational | v > 0.0} -> Rational @-}
g :: Rational -> Rational
g x = x
