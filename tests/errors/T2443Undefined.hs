{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443Undefined.hs:11:13" @-}
{-@ LIQUID "--reflection" @-}

-- | Without @--typeclass@, functions that call 'undefined' cannot be reflected,
-- since it takes a call stack. Unlike 'error', reachable calls to 'undefined'
-- are accepted, and the code that catches the exception could tell apart calls
-- that are equal in the logic (#2443).
module T2443Undefined where

{-@ reflect hd @-}
hd :: [a] -> a
hd (x:_) = x
hd []    = undefined
