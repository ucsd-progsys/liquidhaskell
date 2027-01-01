{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | The same as tests/terminate/pos/PartialSigs1Of2Let.hs without
-- termination metrics. The default metric is the first argument, which
-- increases. The termination check must report that as a type mismatch on the
-- calls that pass @off + 1@. It used to panic with
-- "Prelude.!!: index too large".
module PartialSigs1Of2Let (count) where

count :: [Int] -> Bool
count =
  let go off xs = case xs of
        [] -> True
        (c : xs')
          | c <= 0x7F -> go (off + 1) xs'
          | otherwise -> more off xs'

      more :: Int -> [Int] -> Bool
      more off xs = go (off + 1) xs
   in go 0
