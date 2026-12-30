{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443Measure.hs:13:13" @-}
{-# LANGUAGE TypeApplications #-}

-- | Without @--typeclass@, measures cannot use dictionaries, like reflected
-- functions. The equations of @m@ only differ in the dictionaries, so @claim@
-- would be accepted without them, even though it is @False@ at runtime
-- (#2443).
module T2443Measure where

import T2443MeasureLib

{-@ measure m @-}
m :: Bool -> Int
m True  = f @Int 0
m False = f @Bool 0

{-@ claim :: { v:Bool | v } @-}
claim :: Bool
claim = m True == m False
