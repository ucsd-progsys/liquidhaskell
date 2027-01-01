module InductiveStructTerm where

-- Ordinary inductive datatype continues to satisfy default structural
-- termination checking without any explicit termination metric.
data MyList a = MNil | MCons a (MyList a)

{-@ sumMyList :: MyList Int -> Int @-}
sumMyList :: MyList Int -> Int
sumMyList MNil         = 0
sumMyList (MCons x xs) = x + sumMyList xs
