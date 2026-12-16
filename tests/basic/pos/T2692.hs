module T2692 where

data T f a = Cons a (f a)

removeEach :: T [] a -> T [] (a, [a])
removeEach = undefined

test :: T [] (T [] Int) -> T [] (T [] Int, [T [] Int])
test = removeEach

-- Instantiating a polymorphic function at the nested type used to crash even
-- with the mkRTProp normalization.
test2 :: T [] (T [] Int) -> T [] (T [] Int, [T [] Int])
test2 x = id (removeEach x)

test3 :: T [] (T [] Int) -> T [] Int
test3 = fst . maxHead . removeEach
  where maxHead :: T [] (a, [a]) -> (a, [a])
        maxHead = undefined
