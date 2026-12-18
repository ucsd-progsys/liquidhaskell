{-@ LIQUID "--expect-error-containing=Unable to use ReWrite6.bad as a rewrite. It does not state a lemma" @-}
module ReWrite6 where

-- Reject signatures that state nothing
{-@ rewrite bad @-}
{-@ bad :: {true} @-}
bad :: ()
bad = ()
