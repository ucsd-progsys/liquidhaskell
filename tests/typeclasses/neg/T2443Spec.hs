{-@ LIQUID "--expect-error-containing=It takes class dictionaries, which the logic drops" @-}
{-@ LIQUID "--expect-error-containing=T2443Spec.hs:12:11" @-}
{-@ LIQUID "--reflection" @-}

-- | A module that is not checked with @--typeclass@ cannot use reflected
-- functions that take dictionaries in its specifications, since the logic
-- drops the dictionaries (#2443).
module T2443Spec where

import T2838ReflectLib

{-@ fg :: { f True == g True } @-}
fg :: ()
fg = ()
