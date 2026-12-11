{-# LANGUAGE GADTs #-}

-- Like StratVal, but the constructors are refined in a data declaration
module StratValData where

import Language.Haskell.Liquid.ProofCombinators

data Ty = TInt | TArr Ty Ty

{-@ stratified Val @-}
{-@
data Val where
    VInt :: Int -> Prop (Val TInt)
    VArr :: t1:Ty -> t2:Ty -> (Prop (Val t1) -> Prop (Val t2)) -> Prop (Val (TArr t1 t2))
@-}
data Val where
  VInt :: Int -> Val
  VArr :: Ty -> Ty -> (Val -> Val) -> Val
data VAL = Val Ty
