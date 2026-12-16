{-@ LIQUID "--expect-error-containing=Multiple specifications for `CtorDataAndAssume.A`" @-}
-- Like CtorDataAndSig, but the signature is assumed (#2821).
module CtorDataAndAssume where

data T = A Int

{-@ data T = A { x :: {v:Int | v > 0} } @-}
{-@ assume A :: {v:Int | v < 0} -> T @-}

{-@ bad :: T -> {v:Bool | false} @-}
bad :: T -> Bool
bad (A n) = n > 0 && n < 0
