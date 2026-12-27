-- | This file tests that LH correctly localizes the elaboration error
--   to the '10 / x' term (where we get a sort-error as the 'Centi'
--   is compared against '0' which appears in the refinement for '/'.)
--   ('Ratio' is embedded as real by default, so it no longer shows this.)

{-@ LIQUID "--expect-error-containing=Cannot check the refinements generated for this code" @-}
{-@ LIQUID "--expect-error-containing=ElabLocation.hs:16:14" @-}

module ElabLocation where

import Data.Fixed (Centi)

foo :: Centi -> Bool
foo x = y == y
  where
    y = 10 / x
