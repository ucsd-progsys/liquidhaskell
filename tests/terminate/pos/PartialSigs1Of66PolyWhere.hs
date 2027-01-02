-- | A where clause with 66 functions. Each of @f0@ to @f63@ calls the next
-- one and @f64@ calls @f0@. These 65 have no GHC type signature and are
-- polymorphic in their first parameter, which they pass along and never use.
-- The other function, 'more', has a GHC type signature. It calls @f0@ and
-- @f0@ calls it.
--
-- GHC desugars the 65 to a tuple of functions. It has no tuple with more
-- than 64 components, so it nests tuples. This used to panic with
-- "Termination expressions must be provided for all mutually recursive
-- binders".
module PartialSigs1Of66PolyWhere (count) where

count :: [Int] -> Int
count = f0 ()
  where
    {-@ f0 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f0 u xs = case xs of
      [] -> 0
      (c : xs')
        | c <= 0 -> f1 u xs'
        | otherwise -> more xs'

    {-@ f1 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f1 u xs = case xs of { [] -> 1; (_ : xs') -> f2 u xs' }
    {-@ f2 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f2 u xs = case xs of { [] -> 2; (_ : xs') -> f3 u xs' }
    {-@ f3 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f3 u xs = case xs of { [] -> 3; (_ : xs') -> f4 u xs' }
    {-@ f4 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f4 u xs = case xs of { [] -> 4; (_ : xs') -> f5 u xs' }
    {-@ f5 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f5 u xs = case xs of { [] -> 5; (_ : xs') -> f6 u xs' }
    {-@ f6 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f6 u xs = case xs of { [] -> 6; (_ : xs') -> f7 u xs' }
    {-@ f7 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f7 u xs = case xs of { [] -> 7; (_ : xs') -> f8 u xs' }
    {-@ f8 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f8 u xs = case xs of { [] -> 8; (_ : xs') -> f9 u xs' }
    {-@ f9 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f9 u xs = case xs of { [] -> 9; (_ : xs') -> f10 u xs' }
    {-@ f10 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f10 u xs = case xs of { [] -> 10; (_ : xs') -> f11 u xs' }
    {-@ f11 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f11 u xs = case xs of { [] -> 11; (_ : xs') -> f12 u xs' }
    {-@ f12 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f12 u xs = case xs of { [] -> 12; (_ : xs') -> f13 u xs' }
    {-@ f13 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f13 u xs = case xs of { [] -> 13; (_ : xs') -> f14 u xs' }
    {-@ f14 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f14 u xs = case xs of { [] -> 14; (_ : xs') -> f15 u xs' }
    {-@ f15 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f15 u xs = case xs of { [] -> 15; (_ : xs') -> f16 u xs' }
    {-@ f16 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f16 u xs = case xs of { [] -> 16; (_ : xs') -> f17 u xs' }
    {-@ f17 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f17 u xs = case xs of { [] -> 17; (_ : xs') -> f18 u xs' }
    {-@ f18 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f18 u xs = case xs of { [] -> 18; (_ : xs') -> f19 u xs' }
    {-@ f19 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f19 u xs = case xs of { [] -> 19; (_ : xs') -> f20 u xs' }
    {-@ f20 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f20 u xs = case xs of { [] -> 20; (_ : xs') -> f21 u xs' }
    {-@ f21 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f21 u xs = case xs of { [] -> 21; (_ : xs') -> f22 u xs' }
    {-@ f22 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f22 u xs = case xs of { [] -> 22; (_ : xs') -> f23 u xs' }
    {-@ f23 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f23 u xs = case xs of { [] -> 23; (_ : xs') -> f24 u xs' }
    {-@ f24 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f24 u xs = case xs of { [] -> 24; (_ : xs') -> f25 u xs' }
    {-@ f25 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f25 u xs = case xs of { [] -> 25; (_ : xs') -> f26 u xs' }
    {-@ f26 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f26 u xs = case xs of { [] -> 26; (_ : xs') -> f27 u xs' }
    {-@ f27 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f27 u xs = case xs of { [] -> 27; (_ : xs') -> f28 u xs' }
    {-@ f28 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f28 u xs = case xs of { [] -> 28; (_ : xs') -> f29 u xs' }
    {-@ f29 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f29 u xs = case xs of { [] -> 29; (_ : xs') -> f30 u xs' }
    {-@ f30 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f30 u xs = case xs of { [] -> 30; (_ : xs') -> f31 u xs' }
    {-@ f31 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f31 u xs = case xs of { [] -> 31; (_ : xs') -> f32 u xs' }
    {-@ f32 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f32 u xs = case xs of { [] -> 32; (_ : xs') -> f33 u xs' }
    {-@ f33 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f33 u xs = case xs of { [] -> 33; (_ : xs') -> f34 u xs' }
    {-@ f34 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f34 u xs = case xs of { [] -> 34; (_ : xs') -> f35 u xs' }
    {-@ f35 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f35 u xs = case xs of { [] -> 35; (_ : xs') -> f36 u xs' }
    {-@ f36 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f36 u xs = case xs of { [] -> 36; (_ : xs') -> f37 u xs' }
    {-@ f37 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f37 u xs = case xs of { [] -> 37; (_ : xs') -> f38 u xs' }
    {-@ f38 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f38 u xs = case xs of { [] -> 38; (_ : xs') -> f39 u xs' }
    {-@ f39 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f39 u xs = case xs of { [] -> 39; (_ : xs') -> f40 u xs' }
    {-@ f40 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f40 u xs = case xs of { [] -> 40; (_ : xs') -> f41 u xs' }
    {-@ f41 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f41 u xs = case xs of { [] -> 41; (_ : xs') -> f42 u xs' }
    {-@ f42 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f42 u xs = case xs of { [] -> 42; (_ : xs') -> f43 u xs' }
    {-@ f43 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f43 u xs = case xs of { [] -> 43; (_ : xs') -> f44 u xs' }
    {-@ f44 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f44 u xs = case xs of { [] -> 44; (_ : xs') -> f45 u xs' }
    {-@ f45 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f45 u xs = case xs of { [] -> 45; (_ : xs') -> f46 u xs' }
    {-@ f46 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f46 u xs = case xs of { [] -> 46; (_ : xs') -> f47 u xs' }
    {-@ f47 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f47 u xs = case xs of { [] -> 47; (_ : xs') -> f48 u xs' }
    {-@ f48 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f48 u xs = case xs of { [] -> 48; (_ : xs') -> f49 u xs' }
    {-@ f49 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f49 u xs = case xs of { [] -> 49; (_ : xs') -> f50 u xs' }
    {-@ f50 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f50 u xs = case xs of { [] -> 50; (_ : xs') -> f51 u xs' }
    {-@ f51 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f51 u xs = case xs of { [] -> 51; (_ : xs') -> f52 u xs' }
    {-@ f52 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f52 u xs = case xs of { [] -> 52; (_ : xs') -> f53 u xs' }
    {-@ f53 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f53 u xs = case xs of { [] -> 53; (_ : xs') -> f54 u xs' }
    {-@ f54 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f54 u xs = case xs of { [] -> 54; (_ : xs') -> f55 u xs' }
    {-@ f55 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f55 u xs = case xs of { [] -> 55; (_ : xs') -> f56 u xs' }
    {-@ f56 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f56 u xs = case xs of { [] -> 56; (_ : xs') -> f57 u xs' }
    {-@ f57 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f57 u xs = case xs of { [] -> 57; (_ : xs') -> f58 u xs' }
    {-@ f58 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f58 u xs = case xs of { [] -> 58; (_ : xs') -> f59 u xs' }
    {-@ f59 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f59 u xs = case xs of { [] -> 59; (_ : xs') -> f60 u xs' }
    {-@ f60 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f60 u xs = case xs of { [] -> 60; (_ : xs') -> f61 u xs' }
    {-@ f61 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f61 u xs = case xs of { [] -> 61; (_ : xs') -> f62 u xs' }
    {-@ f62 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f62 u xs = case xs of { [] -> 62; (_ : xs') -> f63 u xs' }
    {-@ f63 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f63 u xs = case xs of { [] -> 63; (_ : xs') -> f64 u xs' }
    {-@ f64 :: u -> xs:[Int] -> Int / [len xs, 0] @-}
    f64 u xs = case xs of { [] -> 64; (_ : xs') -> f0 u xs' }

    {-@ more :: xs:[Int] -> Int / [len xs, 1] @-}
    more :: [Int] -> Int
    more xs = f0 () xs
