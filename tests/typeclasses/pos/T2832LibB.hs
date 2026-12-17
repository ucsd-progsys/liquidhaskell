{-@ LIQUID "--typeclass" @-}

-- | Reexports T2832LibA, so T2832 can use its definitions without importing
-- it (#2832).
module T2832LibB (module T2832LibA) where

import T2832LibA
