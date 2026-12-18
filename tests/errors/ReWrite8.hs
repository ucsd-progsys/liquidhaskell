{-@ LIQUID "--expect-error-containing=The variable xs cannot be instantiated: it only occurs as a component by itself" @-}
module ReWrite8 where

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ infix ++ @-}

import Prelude hiding ((++), length, head)

{-@ measure length @-}
length :: [a] -> Int
length (_:xs) = 1 + length xs
length     [] = 0

-- Reject variables that occur only as bare-variable components
{-@ rewrite singleProof @-}
{-@ assume singleProof ::
          { xs : [a] | True }
      ->  { ys : [a] | True }
      ->  { xs = ys ++ [] } @-}
singleProof :: [a] -> [a] -> ()
singleProof _ _ = ()

{-@ reflect ++ @-}
(++)::[a] -> [a] -> [a]
[]     ++ ys = ys
(x:xs) ++ ys = x:(xs ++ys)
