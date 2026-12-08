{-# LANGUAGE GADTs #-}

-- | Like RefCtor.hs, but the refinement on the return type of the data
-- constructor is given in a @data ... where@ declaration instead of in a
-- separate signature. It should be rejected all the same.
module RefCtorData where

import Language.Haskell.Liquid.ProofCombinators

{-@ type K X Y = { _:F | X = Y } @-}

{-@ LIQUID "--expect-error-containing=Refinement of the data constructor RefCtorData.MkF doesn't admit an arbitrary refinements on the return type" @-}
data F where
    MkF :: Int -> Int -> F

{-@ data F where
      MkF :: x:Int -> y:Int -> K x y @-}

{-@ falseProof :: { false } @-}
falseProof = () ? MkF 0 2
