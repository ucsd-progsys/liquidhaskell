{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | The spec of a newtype is checked when it is wrapped inside another
-- newtype (#2819).
module T2819 where

newtype Pos = Pos Int
{-@ newtype Pos = Pos {getPos :: {v:Int | 0 < v}} @-}
newtype W = W Pos

bad :: W
bad = W (Pos 0)
