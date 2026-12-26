{-@ LIQUID "--expect-error-containing=T2443Import.hs:14:1" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Without @--typeclass@, the logic would drop the dictionaries in the
-- definitions of @g1@ and @g2@, and @claim@ would be proved even though it
-- is @False@ at runtime. They are imported without their definitions (#2443).
module T2443Import where

import T2443ImportLib

{-@ claim :: { g1 == g2 } @-}
claim :: ()
claim = ()
