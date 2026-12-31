{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-# LANGUAGE TypeFamilies #-}
-- | Refinements on data families are checked (#1519).
module T1519 where

data family Foo record
data instance Foo Int = Bar

{-@ absurd :: {v:Foo Int | false} @-}
absurd :: Foo Int
absurd = Bar
