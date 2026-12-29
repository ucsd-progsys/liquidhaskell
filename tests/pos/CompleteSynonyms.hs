{-@ LIQUID "--no-totality" @-}
{-# LANGUAGE PatternSynonyms #-}
-- | A match on pattern synonyms can be used without the totality check. It used
-- to panic on the empty case that GHC puts after the match.
module CompleteSynonyms where

data Shape = Shape Int

pattern Sized :: Int -> Shape
pattern Sized n <- Shape n
{-# COMPLETE Sized #-}

size :: Shape -> Int
size (Sized n) = n
