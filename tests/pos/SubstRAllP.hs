-- Tests a use of RAllP in lookupSubst
{-@ LIQUID "--ple" @-}
module SubstRAllP where

import Data.Set (Set)
import qualified Data.Set as Set

data Subst t = Subst [(Int,t)]

{-@
// Lookups should yield terms satisfying the predicate p as long as the
// variable i is in the domain of the substitution.
assume lookupSubst
  :: forall <p :: Term -> Bool>.
     s:Subst Term<p> -> {i:Int | Set.member i (domain s)} -> Term<p>
@-}
lookupSubst :: Subst Term -> Int -> Term
lookupSubst (Subst s) i = case lookup i s of
    Nothing -> V i
    Just e -> e

{-@ opaque-reflect domain @-}
{-@ ignore domain @-}
domain :: Subst e -> Set Int
domain (Subst xs) = Set.fromList $ map fst xs

data Term = V Int
