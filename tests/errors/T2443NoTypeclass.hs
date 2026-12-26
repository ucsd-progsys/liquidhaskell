{-@ LIQUID "--expect-error-containing=which the logic drops without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443NoTypeclass.hs:17:13" @-}
{-@ LIQUID "--reflection" @-}

-- | Without @--typeclass@, the logic drops the dictionaries, so both
-- branches of @r@ would get the same definition, and @claim@ would be
-- accepted even though it is @False@ at runtime. Reflecting functions that
-- pass dictionaries is rejected instead (#2443).
module T2443NoTypeclass where

class C a where
  k :: Maybe a -> Int

instance C Int  where k _ = 0
instance C Bool where k _ = 1

{-@ reflect r @-}
r :: Bool -> Int
r b = if b then k (Nothing :: Maybe Int) else k (Nothing :: Maybe Bool)

{-@ claim :: { v : Bool | v } @-}
claim :: Bool
claim = r True == r False
