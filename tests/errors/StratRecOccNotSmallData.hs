{-# LANGUAGE GADTs #-}
{-@ LIQUID "--expect-error-containing=The constructor StratRecOccNotSmallData.VArr of the type StratRecOccNotSmallData.Val was declared stratified but it has a recursive occurence whose index" @-}
-- Like StratRecOccNotSmall, but the constructors are refined in a data declaration
module StratRecOccNotSmallData where

import Language.Haskell.Liquid.ProofCombinators

data Ty = TInt | TArr Ty Ty

{-@ stratified Val @-}
{-@
data Val where
    VInt :: Int -> Prop (Val TInt)
    VArr :: t1:Ty -> t2:Ty -> (Prop (Val (TArr t1 t2)) -> Prop (Val t2)) -> Prop (Val (TArr t1 t2))
@-}
data Val where
  VInt :: Int -> Val
  VArr :: Ty -> Ty -> (Val -> Val) -> Val
data VAL = Val Ty
