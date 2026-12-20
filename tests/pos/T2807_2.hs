-- | `Ratio` is embedded as `real` by default, so `Rational` code verifies
--   without an `embed` annotation (#2807).
module T2807_2 where

{-@ mean :: {xs:[Rational] | len xs > 0} -> Rational @-}
mean :: [Rational] -> Rational
mean xs = sum xs / fromIntegral (length xs)

{-@ half :: {v:Rational | v == 1.0 / 2.0} @-}
half :: Rational
half = 1 / 2
