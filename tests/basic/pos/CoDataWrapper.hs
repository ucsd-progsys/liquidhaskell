module CoDataWrapper where

-- Positive recursive occurrence under an ordinary inductive wrapper (Maybe).
{-@ codata Stream a @-}
data Stream a = SCons a (Maybe (Stream a))

{-@ shd :: Stream a -> a @-}
shd :: Stream a -> a
shd (SCons x _) = x

{-@ stl :: Stream a -> Maybe (Stream a) @-}
stl :: Stream a -> Maybe (Stream a)
stl (SCons _ xs) = xs
