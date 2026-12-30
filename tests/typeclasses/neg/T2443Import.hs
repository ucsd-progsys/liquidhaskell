{-@ LIQUID "--expect-error-containing=T2443Import.hs:14:1" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Without @--typeclass@, @g1@ and @g2@ are imported without their
-- definitions, which only differ in the dictionaries they use. @claim@ cannot
-- be proved, and it is @False@ at runtime (#2443).
module T2443Import where

import T2443ImportLib

{-@ claim :: { g1 == g2 } @-}
claim :: ()
claim = ()
