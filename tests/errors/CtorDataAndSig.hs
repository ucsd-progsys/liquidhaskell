{-@ LIQUID "--expect-error-containing=Multiple specifications for `CtorDataAndSig.A`" @-}
-- A data constructor can't be refined both in a data declaration and with a
-- signature. It would get both types, and here they would prove false (#2821).
module CtorDataAndSig where

data T = A Int

{-@ data T = A { x :: {v:Int | v > 0} } @-}
{-@ A :: {v:Int | v < 0} -> T @-}

{-@ bad :: T -> {v:Bool | false} @-}
bad :: T -> Bool
bad (A n) = n > 0 && n < 0
