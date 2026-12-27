{-@ LIQUID "--expect-error-containing=Maybe you meant one of: Just" @-}

-- | Unknown names in specifications get suggestions for data constructors in
-- scope (#2836).
module T2836DataCon where

{-@ f :: {v:Maybe Int | v == Jsut 1} @-}
f :: Maybe Int
f = Just 1
