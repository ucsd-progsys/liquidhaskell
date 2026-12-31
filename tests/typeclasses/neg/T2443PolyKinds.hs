{-@ LIQUID "--expect-error-containing=T2443PolyKinds.hs:27:1" @-}
{-@ LIQUID "--expect-error-containing=T2443PolyKinds.hs:41:1" @-}
{-@ LIQUID "--expect-error-containing=T2443PolyKinds.hs:56:1" @-}
{-@ LIQUID "--typeclass" @-}
{-# LANGUAGE PolyKinds, DataKinds, StandaloneKindSignatures, RequiredTypeArguments #-}
{-# LANGUAGE ExplicitForAll, MultiParamTypeClasses, FlexibleInstances, FlexibleContexts #-}

-- | Signatures with poly-kinded type constructors (#2443). Calls with
-- different instances cannot be proved equal.
module T2443PolyKinds where

import Data.Kind (Type, Constraint)
import Data.Proxy

class C2 a b where
  c2 :: Proxy a -> Proxy b -> Int

instance C2 Int 'True    where c2 _ _ = 0
instance C2 Maybe 'False where c2 _ _ = 1

{-@ reflect r2 @-}
r2 :: C2 a b => Proxy a -> Proxy b -> Int
r2 p q = c2 p q

{-@ diff2 :: Proxy a -> Proxy b -> Proxy c -> Proxy d -> { v : Bool | v } @-}
diff2 :: (C2 a b, C2 c d) => Proxy a -> Proxy b -> Proxy c -> Proxy d -> Bool
diff2 p q s t = r2 p q == r2 s t

class H f where
  h :: Proxy (f a) -> Int

instance H Maybe where h _ = 0
instance H Proxy where h _ = 1

{-@ reflect rh @-}
rh :: H f => Proxy (f a) -> Int
rh p = h p

{-@ diffH :: Proxy (f a) -> Proxy (g b) -> { v : Bool | v } @-}
diffH :: (H f, H g) => Proxy (f a) -> Proxy (g b) -> Bool
diffH p q = rh p == rh q

type V :: forall k -> k -> Constraint
class V k a where
  v :: Proxy a -> Int

instance V Type Int  where v _ = 0
instance V Type Bool where v _ = 1

{-@ reflect rv @-}
rv :: forall a. V Type a => Proxy a -> Int
rv p = v p

{-@ diffV :: Proxy a -> Proxy b -> { b : Bool | b } @-}
diffV :: (V Type a, V Type b) => Proxy a -> Proxy b -> Bool
diffV p q = rv p == rv q
