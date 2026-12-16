{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A class without any specification, used in the specifications of
-- T2744. It should still be lifted to the logic (#2744).
module T2744Lib where

class HasInt a where
  int :: a -> Int

instance HasInt Bool where
  int _ = 0
