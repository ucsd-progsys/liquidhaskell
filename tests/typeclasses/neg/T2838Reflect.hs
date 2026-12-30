{-@ LIQUID "--expect-error-containing=T2838Reflect.hs:14:1" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | In a module that is not checked with @--typeclass@, @g@ is imported
-- without its definition, since it uses the dictionary of a lifted class, so
-- this claim cannot be proved (#2838, #2443).
module T2838Reflect where

import T2838ReflectLib

{-@ gOne :: { g True == 1 } @-}
gOne :: ()
gOne = ()
