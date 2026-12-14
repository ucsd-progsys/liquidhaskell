{-# LANGUAGE GADTs #-}
{-@ LIQUID "--expect-error-containing=Multiple specifications for `StratCtorDataAndSig.VInt`" @-}
-- A stratified constructor can't be refined both in a data declaration and
-- with a signature. It would get both types, and here they would prove
-- Val TInt == Val (TArr TInt TInt).
module StratCtorDataAndSig where

import Language.Haskell.Liquid.ProofCombinators

data Ty = TInt | TArr Ty Ty

{-@ stratified Val @-}
{-@
data Val where
    VInt :: Int -> Prop (Val TInt)
@-}
{-@ VInt :: Int -> Prop (Val (TArr TInt TInt)) @-}
data Val where
  VInt :: Int -> Val
data VAL = Val Ty
