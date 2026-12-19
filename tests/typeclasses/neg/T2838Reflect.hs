{-@ LIQUID "--expect-error-containing=T2838Reflect.hs:13:1" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | The methods of a lifted class are opaque in a module that is not checked
-- with @--typeclass@, so this claim cannot be proved (#2838).
module T2838Reflect where

import T2838ReflectLib

{-@ gOne :: { g True == 1 } @-}
gOne :: ()
gOne = ()
