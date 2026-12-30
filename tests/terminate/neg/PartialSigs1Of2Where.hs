{-@ LIQUID "--expect-any-error" @-}
-- | The same as tests/terminate/pos/PartialSigs1Of2Where.hs without
-- termination metrics. The default metric is the first argument, which
-- increases, so this must be reported as a termination error. It used to panic
-- with "Prelude.!!: index too large".
module PartialSigs1Of2Where (count) where

count :: [Int] -> Bool
count = go 0
  where
    go off xs = case xs of
      [] -> True
      (c : xs')
        | c <= 0x7F -> go (off + 1) xs'
        | otherwise -> more off xs'

    more :: Int -> [Int] -> Bool
    more off xs = go (off + 1) xs
