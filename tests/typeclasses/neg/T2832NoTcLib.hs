-- | A class defined in a module that is not checked with @--typeclass@, used
-- in T2832Imported (#2832).
module T2832NoTcLib where

class HasSize a where
  size :: a -> Int

instance HasSize Bool where
  size _ = 1
