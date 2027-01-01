{-@ LIQUID "--expect-error-containing=Unsupported higher-order field in codata declaration" @-}
module CoDataHO where

{-@ codata Sink a @-}
data Sink a = MkSink (a -> Int)
