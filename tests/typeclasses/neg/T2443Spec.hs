{-@ LIQUID "--expect-error-containing=It takes class dictionaries, which cannot be used in the logic" @-}
{-@ LIQUID "--expect-error-containing=T2443Spec.hs:11:11" @-}
{-@ LIQUID "--reflection" @-}

-- | A module that is not checked with @--typeclass@ cannot use reflected
-- functions that take dictionaries in its specifications (#2443).
module T2443Spec where

import T2838ReflectLib

{-@ fg :: { f True == g True } @-}
fg :: ()
fg = ()
