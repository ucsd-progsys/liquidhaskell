{-# OPTIONS_GHC -O1 #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

-- | GHC unpacks both fields with -O1. They must not be equal in the logic.
module UnpackTwoFields where

data Point = Point { px :: !Int, py :: !Int }

{-@ measure px @-}
{-@ measure py @-}

{-@ diagonal :: p:Point -> {v:() | px p == py p} @-}
diagonal :: Point -> ()
diagonal (Point _ _) = ()
