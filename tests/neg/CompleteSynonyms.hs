{-@ LIQUID "--expect-error-containing=totalityError" @-}
{-# LANGUAGE PatternSynonyms #-}
-- | LH doesn't know about COMPLETE pragmas, so it takes this match for a partial
-- one. It used to panic on the empty case that GHC puts after the match.
module CompleteSynonyms where

data Shape = Shape Int

pattern Sized :: Int -> Shape
pattern Sized n <- Shape n
{-# COMPLETE Sized #-}

size :: Shape -> Int
size (Sized n) = n
