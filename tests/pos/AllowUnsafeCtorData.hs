{-# LANGUAGE GADTs #-}

-- | Like AllowUnsafeCtor.hs, but the refinement on the return type of the
-- data constructor is given in a @data ... where@ declaration.
module AllowUnsafeCtorData where

import Language.Haskell.Liquid.ProofCombinators

{-@ type K X Y = { _:F | X = Y } @-}

{-@ LIQUID "--allow-unsafe-constructors" @-}
data F where
    MkF :: Int -> Int -> F

{-@ data F where
      MkF :: x:Int -> y:Int -> K x y @-}

{-@ falseProof :: { false } @-}
falseProof = () ? MkF 0 2
