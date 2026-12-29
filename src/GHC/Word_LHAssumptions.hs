{-# OPTIONS_GHC -fplugin=LiquidHaskellBoot #-}
{-# LANGUAGE MagicHash #-}
{-# OPTIONS_GHC -Wno-missing-signatures #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
module GHC.Word_LHAssumptions where

import GHC.Exts
import GHC.Types_LHAssumptions()
import GHC.Word

-- This definition is needed to make the listed data constructors
-- visible to LH
_f = (W8#, W16#, W32#, W64#)

{-@
embed Word   as int
embed Word8  as int
embed Word16 as int
embed Word32 as int
embed Word64 as int

assume GHC.Word.W8#  :: x:Word8#  -> {v:Word8  | v = (x :: int) }
assume GHC.Word.W16# :: x:Word16# -> {v:Word16 | v = (x :: int) }
assume GHC.Word.W32# :: x:Word32# -> {v:Word32 | v = (x :: int) }
assume GHC.Word.W64# :: x:Word64# -> {v:Word64 | v = (x :: int) }

invariant {v : Word32 | 0 <= v }
invariant {v : Word16 | 0 <= v }
@-}
