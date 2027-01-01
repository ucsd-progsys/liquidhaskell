module CoData00 where

{-@ codata Stream a @-}
data Stream a = SCons a (Stream a)

-- Inductive datatype containing a codata field.
-- Exercises codata-before-data SMT declaration ordering.
data Box a = MkBox (Stream a)

{-@ unbox :: Box a -> Stream a @-}
unbox :: Box a -> Stream a
unbox (MkBox s) = s

{-@ shd :: Stream a -> a @-}
shd :: Stream a -> a
shd (SCons x _) = x

{-@ stl :: Stream a -> Stream a @-}
stl :: Stream a -> Stream a
stl (SCons _ xs) = xs
