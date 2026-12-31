{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | Without the `len xs > 0` precondition, `mean` may divide by zero (#2807).
module T2807_2 where

mean :: [Rational] -> Rational
mean xs = sum xs / fromIntegral (length xs)
