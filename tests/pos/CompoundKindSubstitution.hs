{-# LANGUAGE PolyKinds, ScopedTypeVariables, TypeApplications #-}
module CompoundKindSubstitution where

import Data.Kind (Type)

data Proxy k = Proxy

box :: forall j (f :: Type -> j). Proxy (f ())
box = Proxy

{-@ measure good @-}
{-@ good :: _ -> {b:Bool | b} @-}
good :: forall k (f :: Type -> k -> Type). Proxy (f ()) -> Bool
good _ = True

-- Instantiating j with k -> Type must also give f the kind
-- Type -> (k -> Type) for the refinement from good to apply.
{-@ check :: {v:_ | good v} @-}
check :: forall k (f :: Type -> k -> Type). Proxy (f ())
check = box @(k -> Type)
