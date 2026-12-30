{-# OPTIONS_GHC -fplugin=LiquidHaskellBoot #-}
{-# OPTIONS_GHC -Wno-unused-top-binds #-}
module GHC.Enum_LHAssumptions () where

import GHC.Types_LHAssumptions()

-- LH only finds the instances that GHC has loaded, and this loads the one below.
intIsEnum :: Int -> Int
intIsEnum = succ

-- The bounds are wrong for other instances: [0.5 .. 1.2] :: [Double] is [0.5, 1.5].
{-@
instance Enum Int where
  assume enumFromTo :: lo:Int -> hi:Int -> {v:[{i:Int | lo <= i && i <= hi}] | len v == (if lo <= hi then hi - lo + 1 else 0)}
@-}
