{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-# LANGUAGE PolyKinds, ScopedTypeVariables #-}

-- | The example of #2443, where @C@ is poly-kinded. With @--typeclass@ the
-- dictionaries are kept, so calls at the same type are equal, and calls at
-- different types are not.
module T2443 where

import Data.Proxy

class C a where
  classConst :: Proxy a -> Int

instance C Int  where classConst _ = 0
instance C Bool where classConst _ = 1

{-@ reflect classConstR @-}
classConstR :: forall a. C a => a -> Int
classConstR _ = classConst (Proxy :: Proxy a)

{-@ sameType :: a -> a -> { v : Bool | v } @-}
sameType :: C a => a -> a -> Bool
sameType x y = classConstR x == classConstR y

{-@ trueEqualsFalse :: { v : Bool | v } @-}
trueEqualsFalse :: Bool
trueEqualsFalse = classConstR True == classConstR False

{-@ differentType :: { v : Bool | not v } @-}
differentType :: Bool
differentType = classConstR True == classConstR (0 :: Int)
