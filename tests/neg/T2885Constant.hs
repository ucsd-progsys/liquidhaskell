{-@ LIQUID "--expect-error-containing=T2885Constant.hs:13:1" @-}

-- | Using an ignored constant gives a type error, and not a crash, even without
-- @--higherorder@ (#2885).
module T2885Constant where

{-@ ignore constant @-}
constant :: Int
constant = 0

{-@ value :: {v:Int | v > 0} @-}
value :: Int
value = constant
