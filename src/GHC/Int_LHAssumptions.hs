{-# OPTIONS_GHC -fplugin=LiquidHaskellBoot #-}
{-# LANGUAGE MagicHash #-}
{-# OPTIONS_GHC -Wno-missing-signatures #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
module GHC.Int_LHAssumptions where

import GHC.Exts
import GHC.Int
import GHC.Types_LHAssumptions()

-- This definition is needed to make the listed data constructors
-- visible to LH
_f = (I8#, I16#, I32#, I64#)

{-@
embed Int8  as int
embed Int16 as int
embed Int32 as int
embed Int64 as int

assume GHC.Int.I8#  :: x:Int8#  -> {v:Int8  | v = (x :: int) }
assume GHC.Int.I16# :: x:Int16# -> {v:Int16 | v = (x :: int) }
assume GHC.Int.I32# :: x:Int32# -> {v:Int32 | v = (x :: int) }
assume GHC.Int.I64# :: x:Int64# -> {v:Int64 | v = (x :: int) }

type Nat64 = {v:Int64 | v >= 0}
@-}
