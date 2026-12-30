{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--expect-error-containing=T2885.hs:34:1" @-}
{-@ LIQUID "--expect-error-containing=T2885.hs:38:1" @-}
{-@ LIQUID "--expect-error-containing=T2885.hs:42:1" @-}
{-@ LIQUID "--expect-error-containing=T2885.hs:46:1" @-}
{-@ LIQUID "--expect-error-containing=T2885.hs:50:1" @-}
{-@ LIQUID "--expect-error-containing=T2885.hs:54:1" @-}

-- | Nothing is known about the results of ignored binders (#2885). All of the
-- claims below have to be rejected.
module T2885 where

{-@ ignore step @-}
step :: Int -> Int
step m = m

-- The signature is wrong, and it isn't checked.
{-@ ignore positive @-}
{-@ positive :: Int -> {v:Int | v > 0} @-}
positive :: Int -> Int
positive x = x

{-@ ignore apply @-}
apply :: (Int -> Int) -> Int -> Int
apply f x = f x

{-@ ignore constant @-}
constant :: Int
constant = 0

-- The implementation isn't known.
{-@ unfolds :: x:Int -> {v:Int | v == x} @-}
unfolds :: Int -> Int
unfolds x = step x

{-@ otherArgument :: Int -> {v:Bool | v} @-}
otherArgument :: Int -> Bool
otherArgument x = step x == step (x + 1)

{-@ signature :: Int -> {v:Int | v > 0} @-}
signature :: Int -> Int
signature x = positive x

{-@ higherOrder :: Int -> {v:Int | v > 0} @-}
higherOrder :: Int -> Int
higherOrder x = apply step (apply positive x)

{-@ asArgument :: [Int] -> [{v:Int | v > 0}] @-}
asArgument :: [Int] -> [Int]
asArgument xs = map positive xs

{-@ value :: {v:Int | v >= 0} @-}
value :: Int
value = constant
