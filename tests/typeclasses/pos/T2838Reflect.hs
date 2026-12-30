{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A module that is not checked with @--typeclass@ can use the reflected
-- functions of a module where a class is lifted (#2838), if they don't take
-- dictionaries. Those that use dictionaries, like @g@, are imported without
-- their definitions (#2443).
module T2838Reflect where

import T2838ReflectLib

intOf :: Bool -> Int
intOf b = int b

{-@ reflect h @-}
h :: Bool -> Int
h b = g b + 2

{-@ hg :: { h True == g True + 2 } @-}
hg :: ()
hg = ()
