-- | A parameterised data type whose fields recurse through a synonym of a
-- synonym, used at an argument.  The variance analysis of the type looped
-- for ever on it: the walk over the fields followed each synonym to its
-- right-hand side and back to the type without ever recognising the cycle,
-- see Note [Synonyms in field types] in Language.Haskell.Liquid.Types.Variance.
module SynonymOfSynonymParam (F (..), Fs, Ts, f) where

type Fs a = [F a]

type Ts a = Fs a

data F a = Node a (Ts a) | Leaf a

{-@ f :: F Int -> {v:Int | v == 0} @-}
f :: F Int -> Int
f _ = 0
