{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | The inlined dictionaries make the equations of the reflected functions
-- of T2849 usable from other modules (#2849).
module T2849Import where

import T2849

{-@ kTrue' :: { k True == 1 } @-}
kTrue' :: ()
kTrue' = ()

{-@ k2True' :: { k2 True == 2 } @-}
k2True' :: ()
k2True' = ()

{-@ k3True' :: { k3 True == 1 } @-}
k3True' :: ()
k3True' = ()
