-- | Two functions in a where clause call each other. 'more' has a type
-- signature and 'go' has none. The type of 'go' takes two arguments, and its
-- definition binds the first alone. One of its branches returns a lambda for
-- the second
--
-- > go = letrec go0 = \xs -> case xs of { [] -> \off -> ...; ... } in go0
--
-- where @go0@ stands for the function that the source defines. The metric is
-- on @xs@, the parameter that the definition binds.
--
-- This used to panic with "makeTermEnvs: no terminating expression for go".
module FunResultWhere (count) where

count :: [Int] -> Bool
count ys = go ys 0
  where
    {-@ go :: xs:[Int] -> Int -> Bool / [len xs, 0] @-}
    go xs = case xs of
      [] -> \off -> off >= 0
      (c : xs')
        | c <= 0x7F -> go xs'
        | otherwise -> more xs'

    {-@ more :: xs:[Int] -> Int -> Bool / [len xs, 1] @-}
    more :: [Int] -> Int -> Bool
    more xs off = go xs (off + 1)
