{-@ LIQUID "--expect-error-containing=T2443.hs:26:1" @-}
{-@ LIQUID "--expect-error-containing=T2443.hs:30:1" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-# LANGUAGE PolyKinds, ScopedTypeVariables #-}

-- | The example of #2443, where @C@ is poly-kinded. The two calls use
-- different dictionaries, so they cannot be proved equal.
module T2443 where

import Data.Proxy

class C a where
  classConst :: Proxy a -> Int

instance C Int  where classConst _ = 0
instance C Bool where classConst _ = 1

{-@ reflect classConstR @-}
classConstR :: forall a. C a => a -> Int
classConstR _ = classConst (Proxy :: Proxy a)

{-@ cEq :: a -> b -> { v : Bool | v } @-}
cEq :: forall a b. (C a, C b) => a -> b -> Bool
cEq a b = classConstR a == classConstR b

{-@ differentType :: { v : Bool | v } @-}
differentType :: Bool
differentType = classConstR True == classConstR (0 :: Int)
