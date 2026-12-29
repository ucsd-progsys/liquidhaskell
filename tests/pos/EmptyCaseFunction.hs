{-# LANGUAGE EmptyCase #-}
-- | LH used to panic on a case without alternatives.
module EmptyCaseFunction where

data Void

absurd :: Void -> Int
absurd v = case v of {}
