{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A module that is not checked with @--typeclass@ can use the reflected
-- functions of a module where a class is lifted. The methods are opaque
-- (#2838).
module T2838Reflect where

import T2838ReflectLib

intOf :: Bool -> Int
intOf b = int b

{-@ reflect h @-}
h :: HasInt a => a -> Int
h x = f x + 2

{-@ fg :: { f True == g True } @-}
fg :: ()
fg = ()

{-@ hg :: { h True == g True + 2 } @-}
hg :: ()
hg = ()
