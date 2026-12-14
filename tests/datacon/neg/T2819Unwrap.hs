{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | Unwrapping nested newtypes gives what the type argument promises and
-- nothing more (#2819).
module T2819Unwrap where

newtype Box a = Box a
newtype Outer a = Outer (Box a)

{-@ unwrapArg :: Outer {v:Int | 0 < v} -> {v:Int | 1 < v} @-}
unwrapArg :: Outer Int -> Int
unwrapArg (Outer (Box x)) = x
