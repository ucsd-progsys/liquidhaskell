{-# LANGUAGE MagicHash #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | A program may have its own constructor I#. The logic must not take it for
-- the one of Int, which it does not distinguish from its contents.
module UserBox where

data Nest = I# Nest | Empty

{-@ reflect nest @-}
nest :: Nest -> Nest
nest x = I# x

{-@ same :: x:Nest -> {nest x == x} @-}
same :: Nest -> ()
same _ = ()
