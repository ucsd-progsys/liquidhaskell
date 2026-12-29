{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

module UnboxedVector where

import qualified Data.Vector.Unboxed as U

first :: U.Vector Int -> Int
first v = v U.! 0
