{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | The same as tests/terminate/pos/FunArgWhere.hs without termination
-- metrics. The first argument is a function, so the default metric is the
-- next one, @off@, which increases. The termination check must report that as
-- a type mismatch on the calls that pass @off + 1@. It used to panic with
-- "Prelude.!!: index too large".
module FunArgWhere (count) where

count :: [Int] -> Bool
count = go (<= 0x7F) 0
  where
    go p off xs = case xs of
      [] -> True
      (c : xs')
        | p c -> go p (off + 1) xs'
        | otherwise -> more p off xs'

    more :: (Int -> Bool) -> Int -> [Int] -> Bool
    more p off xs = go p (off + 1) xs
