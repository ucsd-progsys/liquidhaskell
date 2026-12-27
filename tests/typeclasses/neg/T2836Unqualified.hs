{-@ LIQUID "--expect-error-containing=Maybe you meant one of: LibB.incr" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}

-- | A name that is only in scope with a qualifier gets the qualified name as
-- a suggestion when the qualifier is missing (#2836).
module T2836Unqualified where

import qualified T2832LibB as LibB

{-@ two :: {v:Int | v == incr 1} @-}
two :: Int
two = 2
