{-@ LIQUID "--typeclass" @-}
{-# LANGUAGE PolyKinds, DataKinds, StandaloneKindSignatures, RequiredTypeArguments #-}
{-# LANGUAGE ExplicitForAll, MultiParamTypeClasses, FlexibleInstances, FlexibleContexts #-}

-- | Signatures with poly-kinded type constructors, whose kind arguments are
-- invisible (#2443).
module T2443PolyKinds where

import Data.Kind (Type, Constraint)
import Data.Proxy

-- Two kind variables: C2 :: forall k1 k2. k1 -> k2 -> Constraint
class C2 a b where
  c2 :: Proxy a -> Proxy b -> Int

instance C2 Int 'True    where c2 _ _ = 0
instance C2 Maybe 'False where c2 _ _ = 1

{-@ reflect r2 @-}
r2 :: C2 a b => Proxy a -> Proxy b -> Int
r2 p q = c2 p q

{-@ same2 :: Proxy a -> Proxy b -> { v : Bool | v } @-}
same2 :: C2 a b => Proxy a -> Proxy b -> Bool
same2 p q = r2 p q == r2 p q

-- A higher-kinded parameter: H :: forall k. (k -> Type) -> Constraint
class H f where
  h :: Proxy (f a) -> Int

instance H Maybe where h _ = 0
instance H Proxy where h _ = 1

{-@ reflect rh @-}
rh :: H f => Proxy (f a) -> Int
rh p = h p

{-@ sameH :: Proxy (f a) -> { v : Bool | v } @-}
sameH :: H f => Proxy (f a) -> Bool
sameH p = rh p == rh p

-- A visible kind argument, which must be kept: V :: forall k -> k -> Constraint
type V :: forall k -> k -> Constraint
class V k a where
  v :: Proxy a -> Int

instance V Type Int  where v _ = 0
instance V Type Bool where v _ = 1

{-@ reflect rv @-}
rv :: forall a. V Type a => Proxy a -> Int
rv p = v p

{-@ sameV :: Proxy a -> { b : Bool | b } @-}
sameV :: V Type a => Proxy a -> Bool
sameV p = rv p == rv p

-- A poly-kinded data type, without classes.
data T a = T Int

{-@ measure unT @-}
unT :: T a -> Int
unT (T n) = n

{-@ mkT :: n:Int -> { t : T a | unT t == n } @-}
mkT :: Int -> T a
mkT n = T n
