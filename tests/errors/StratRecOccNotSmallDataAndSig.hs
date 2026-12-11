{-# LANGUAGE GADTs #-}
{-@ LIQUID "--expect-error-containing=The constructor StratRecOccNotSmallDataAndSig.VArr of the type StratRecOccNotSmallDataAndSig.Val was declared stratified but it has a recursive occurence whose index" @-}
-- Like StratRecOccNotSmallData, but the constructors also have signatures that
-- follow the stratification rule. The refinements in the data declaration
-- still apply, so they must be checked too.
module StratRecOccNotSmallDataAndSig where

import Language.Haskell.Liquid.ProofCombinators

data Ty = TInt | TArr Ty Ty

{-@ stratified Val @-}
{-@
data Val where
    VInt :: Int -> Prop (Val TInt)
    VArr :: t1:Ty -> t2:Ty -> (Prop (Val (TArr t1 t2)) -> Prop (Val t2)) -> Prop (Val (TArr t1 t2))
@-}
{-@ VInt :: Int -> Prop (Val TInt) @-}
{-@ VArr :: t1:Ty -> t2:Ty -> (Prop (Val t1) -> Prop (Val t2)) -> Prop (Val (TArr t1 t2)) @-}
data Val where
  VInt :: Int -> Val
  VArr :: Ty -> Ty -> (Val -> Val) -> Val
data VAL = Val Ty
