{-# LANGUAGE LambdaCase #-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--short-names" @-}
{-@ LIQUID "--prune-unsorted" @-}
{-@ LIQUID "--no-pattern-inline" @-}
module Subst where

import Data.List qualified as List
import Data.IntMap (IntMap)
import Data.IntSet (IntSet)
import qualified Data.IntMap as IntMap
import Data.Set (Set)
import Data.Set qualified as Set
import Debug.Trace qualified
-- BUG: this import is to avoid a bug in name resolution in Liquid Haskell
import qualified Data.Maybe as GHC.Internal.Maybe

-- from liquid-prelude:
import Language.Haskell.Liquid.ProofCombinators

-- from a sibling source file:
import State

-- BUG: The verification time seems to be superlinear on the size of the
-- module at the moment. Unfortunately, name resolution issues prevented a
-- convenient split at the submission time. So we kept here a list of functions
-- whose checking we can disable to reduce the verification time.
{-@
// ignore lemmaConsistentSuperset
// ignore lemmaConsistentSupersetTerm
// ignore lemmaConsistentSupersetSubst
@-}


{-@

embed IntSet as (Set_Set int)

opaque-reflect IntMap.empty
opaque-reflect IntMap.insert
opaque-reflect IntMap.lookup
opaque-reflect IntMap.delete

opaque-reflect IntMap.union
opaque-reflect IntMap.difference
opaque-reflect IntMap.restrictKeys
opaque-reflect IntMap.isSubmapOf
opaque-reflect IntMap.keysSet

@-}

{-@
assume lemmaEmptyUnion :: m:IntMap a -> {IntMap.union IntMap.empty m == m}
@-}
lemmaEmptyUnion :: IntMap a -> ()
lemmaEmptyUnion _ = ()

{-@
assume lemmaEmptyDifference :: m:IntMap a -> {IntMap.difference IntMap.empty m == IntMap.empty}
@-}
lemmaEmptyDifference :: IntMap a -> ()
lemmaEmptyDifference _ = ()

{-@
assume lemmaLookupIsSubmapOf
  :: i:Int
  -> v:a
  -> {m0:IntMap a | IntMap.lookup i m0 == Just v}
  -> {m1:IntMap a | IntMap.isSubmapOf m0 m1}
  -> {IntMap.lookup i m1 == Just v}
@-}
lemmaLookupIsSubmapOf :: Int -> a -> IntMap a -> IntMap a -> ()
lemmaLookupIsSubmapOf _ _ _ _ = ()

{-@
assume lemmaUnionEmpty
  :: m:IntMap a
  -> {IntMap.union m IntMap.empty == m}
@-}
lemmaUnionEmpty :: IntMap a -> ()
lemmaUnionEmpty _ = ()

{-@
assume lemmaUnionCommutes
  :: m0:IntMap a
  -> m1:IntMap a
  -> {IntMap.union m0 m1 == IntMap.union m1 m0}
@-}
lemmaUnionCommutes :: IntMap a -> IntMap a -> ()
lemmaUnionCommutes _ _ = ()

{-@
assume lemmaUnionIsSubmapOf1
  :: m0:IntMap (Set Int)
  -> m1:IntMap (Set Int)
  -> {m2:IntMap (Set Int) | IntMap.union m0 m1 == m2}
  -> {IntMap.isSubmapOf m0 m2}
@-}
lemmaUnionIsSubmapOf1 :: IntMap (Set Int) -> IntMap (Set Int) -> IntMap (Set Int) -> ()
lemmaUnionIsSubmapOf1 _ _ _ = ()

{-@
lemmaIsSubmapOfRefl :: m:IntMap (Set Int) -> {IntMap.isSubmapOf m m}
@-}
lemmaIsSubmapOfRefl :: IntMap (Set Int) -> ()
lemmaIsSubmapOfRefl m =
  lemmaUnionEmpty m &&& lemmaUnionIsSubmapOf1 m IntMap.empty m

{-@
assume lemmaUnionIsSubmapOf2
  :: m0:IntMap (Set Int)
  -> {m1:IntMap (Set Int) | IntMap.restrictKeys m1 (IntMap.keysSet m0) == IntMap.empty}
  -> {m2:IntMap (Set Int) | IntMap.union m0 m1 == m2}
  -> {IntMap.isSubmapOf m1 m2}
@-}
lemmaUnionIsSubmapOf2 :: IntMap (Set Int) -> IntMap (Set Int) -> IntMap (Set Int) -> ()
lemmaUnionIsSubmapOf2 _ _ _ = ()

{-@
assume lemmaIsSubsetOfIsSubmapOf
  :: s:Set Int
  -> {m0:IntMap (Set Int) | s == IntMap.keysSet m0}
  -> {m1:IntMap (Set Int) | IntMap.isSubmapOf m0 m1}
  -> {Set.isSubsetOf s (IntMap.keysSet m1)}
@-}
lemmaIsSubsetOfIsSubmapOf :: Set Int -> IntMap (Set Int) -> IntMap (Set Int) -> ()
lemmaIsSubsetOfIsSubmapOf _ _ _ = ()

{-@
assume lemmaIsSubmapOfTrans
  :: m0:IntMap a
  -> {m1:IntMap a | IntMap.isSubmapOf m0 m1}
  -> {m2:IntMap a | IntMap.isSubmapOf m1 m2}
  -> {IntMap.isSubmapOf m0 m2}
 @-}
lemmaIsSubmapOfTrans :: IntMap a -> IntMap a -> IntMap a -> ()
lemmaIsSubmapOfTrans _ _ _ = ()

-- | We have plain variables
type Var = Int
-- | And we have applications of skolem functions for existential variables that
-- might have a pending substitution.
--
-- The applications are only allowed to be instantiated by unification
-- with terms whose free variables are in the domain of the substitution.
--
-- All occurrences of a skolem function must have pending substitutions
-- with exactly the same domain since the domain of the substitution gives
-- the arity of the skolem function.
type SkolemApp = (Var, Subst Term)

--------------------------------------
-- Substitutions and their operations
--------------------------------------

data Subst t = Subst [(Var,t)]
  deriving (Eq, Ord, Show)

{-@
// Lookups should yield terms satisfying the predicate p as long as the
// variable i is in the domain of the substitution.
assume lookupSubst
  :: forall <p :: Term -> Bool>.
     s:Subst Term<p> -> {i:Int | Set.member i (domain s)} -> Term<p>
@-}
lookupSubst :: Subst Term -> Var -> Term
lookupSubst (Subst s) i = case lookup i s of
    Nothing -> V i
    Just e -> e

{-@
// Extending a substitution should guarantee that the new domain includes the
// new variable.
assume extendSubst
  :: s:Set Int
  -> m:IntMap (Set Int)
  -> ss:ConsistentScopedSubst s m
  -> i:_
  -> t:ConsistentScopedTerm s m
  -> {v:ConsistentScopedSubst s m |
       Set.union (domain ss) (Set.singleton i) = domain v
     }
@-}
extendSubst
  :: Set Int -> IntMap (Set Int) -> Subst Term -> Var -> Term -> Subst Term
extendSubst _ _ (Subst s) i e = Subst ((i, e) : s)

{-@
type ScopedVar S = {v:Var | Set.member v S}

// Creates a substitution whose domain includes all variables. Variables
// that are not in the input list are mapped to themselves.
// 
// When writing this signature one of the concerns is ensuring that
// whatever property is in the postcondition, it holds in the case when
// @lookupSubst i ss@ returns @V i@.
assume fromListSubst
  :: s:Set Int
  -> m:IntMap (Set Int)
  -> [(ScopedVar s, ConsistentScopedTerm s m)]
  -> {v:Subst Term |
          consistentScopesSubst m v
       && Set.isSubsetOf (freeVarsSubst v) s
       && s = domain v
     }
@-}
fromListSubst :: Set Int -> IntMap (Set Int) -> [(Var, Term)] -> Subst Term
fromListSubst _ _ = Subst

{-@
// Creates a substitution that maps each variable in the set to itself.
assume fromSetIdSubst ::
    s:Set Int -> {v:_ | s = domain v && s = freeVarsSubst v}
@-}
fromSetIdSubst :: Set Int -> Subst Term
fromSetIdSubst s = Subst [(i, V i) | i <- Set.toList s]

-- BUG: Moving this definition to another module causes LH to complain that the
-- symbol domain is undefined.
{-@ opaque-reflect domain @-}
{-@ ignore domain @-}
domain :: Subst e -> Set Int
domain (Subst xs) = Set.fromList $ map fst xs

{-@ measure existsCount @-}
{-@ existsCount :: Formula -> Nat @-}
existsCount :: Formula -> Int
existsCount (Forall _ f) = existsCount f
existsCount (Exists _ f) = 1 + existsCount f
existsCount (Conj f1 f2) = existsCount f1 + existsCount f2
existsCount (Then _ f2) = existsCount f2
existsCount Eq{} = 0

-- BUG: isVar should work regardles of whether it is inline or reflect'ed
-- but for some reason it is only unfolded in proofs if declared as inline.
{-@ inline isVar @-}
isVar :: Term -> Bool
isVar V{} = True
isVar _ = False

-----------------------
-- The logic language
-----------------------

-- | A language of terms with variables, functions, and constants.
data Term
  = V Var
  | SA SkolemApp
  -- Data constructors of the language (i.e. they are injective)
  | U
  | L Term
  | P Term Term
  deriving (Eq, Ord, Show)

-- | A language of first order formulas with equality, conjunction, implication
-- and quantifiers.
data Formula
  = Eq Term Term
  | Conj Formula Formula
    -- | The implication form is constrained to allow only one
    -- equality in the antecedent.
  | Then (Term, Term) Formula
  | Exists Var Formula
  | Forall Var Formula
  deriving Show

infixr 7 `Then`
infixr 8 `Conj`

{-@ measure freeVars @-}
freeVars :: Term -> Set Int
freeVars = \case
    V i -> Set.singleton i
    SA (_, s) -> freeVarsSubst s
    U -> Set.empty
    L t -> freeVars t
    P t0 t1 -> Set.union (freeVars t0) (freeVars t1)

{-@ measure freeVarsFormula @-}
freeVarsFormula :: Formula -> Set Int
freeVarsFormula = \case
    Forall v f -> Set.difference (freeVarsFormula f) (Set.singleton v)
    Exists v f -> Set.difference (freeVarsFormula f) (Set.singleton v)
    Conj f1 f2 -> Set.union (freeVarsFormula f1) (freeVarsFormula f2)
    Then (t0, t1) f2 ->
      Set.union (Set.union (freeVars t0) (freeVars t1)) (freeVarsFormula f2)
    Eq t0 t1 -> Set.union (freeVars t0) (freeVars t1)

-- BUG: Moving this definition to another module causes LH to complain that the
-- symbol skolemSet is undefined.
{-@ opaque-reflect skolemSet @-}
skolemSet :: Term -> Set Var
skolemSet = \case
    V _ -> Set.empty
    SA (i, s) -> Set.insert i (skolemAppsSubst s)
    U -> Set.empty
    L t -> skolemSet t
    P t0 t1 -> Set.union (skolemSet t0) (skolemSet t1)

{-@ opaque-reflect freeVarsSubst @-}
{-@ ignore freeVarsSubst @-}
freeVarsSubst :: Subst Term -> Set Int
freeVarsSubst (Subst s) = Set.unions $ map (freeVars . snd) s

{-@ ignore skolemAppsSubst @-}
skolemAppsSubst :: Subst Term -> Set Int
skolemAppsSubst (Subst s) = Set.unions $ map (skolemSet . snd) s

{-@ assume freshVar :: s:Set Int -> {v:Int | not (Set.member v s)} @-}
freshVar :: Set Int -> Int
freshVar s = case Set.lookupMax s of
    Nothing -> 0
    Just i -> i + 1

{-@
type ScopedTerm S = {t:Term | Set.isSubsetOf (freeVars t) S}
type ScopedFormula S = {f:Formula | Set.isSubsetOf (freeVarsFormula f) S}
type ConsistentScopedFormula S M =
     {f:Formula |
          Set.isSubsetOf (freeVarsFormula f) S
       && consistentScopes M f
     }
type ConsistentScopedTerm S M =
     {t:Term | Set.isSubsetOf (freeVars t) S && consistentScopesTerm M t}
type ConsistentScopedSubst S M =
     {ss:Subst Term |
           Set.isSubsetOf (freeVarsSubst ss) S
        && consistentScopesSubst M ss
     }
@-}


-- | The size of a formula is the number of its subformulas.
{-@ measure formulaSize @-}
{-@ formulaSize :: Formula -> Nat @-}
formulaSize :: Formula -> Int
formulaSize (Forall _ f) = 1 + formulaSize f
formulaSize (Exists _ f) = 1 + formulaSize f
formulaSize (Conj f1 f2) = 1 + formulaSize f1 + formulaSize f2
formulaSize (Then _ f2) = 1 + formulaSize f2
formulaSize (Eq t0 t1) = 1

-- BUG: assumed specs are ignored when the function is reflected
{-@
substitute
  :: s:Set Int
  -> m:IntMap (Set Int)
  -> ss:ConsistentScopedSubst s m
  -> ConsistentScopedTerm (domain ss) m
  -> ConsistentScopedTerm s m
@-}
substitute :: Set Int -> IntMap (Set Int) -> Subst Term -> Term -> Term
substitute s m ss t = case t of
    V v -> lookupSubst (castConsistentScopesSubst s m ss) v
    SA (v, s1) ->
      let s1' = castConsistentScopesSubst (domain ss) m s1
          ss' = composeSubst s m ss s1'
       in SA (v, ss')
    U -> U
    L t1 -> L (substitute s m ss t1)
    P t1 t2 -> P (substitute s m ss t1) (substitute s m ss t2)

{-@
// Since composeSubst applies s0 to the range of s1, we require that
// the free variables of s1 are in the domain of s0.
// 
// The domain of s1 should be unchanged in the result.
ignore composeSubst
assume composeSubst
  :: s:Set Int
  -> m:IntMap (Set Int)
  -> s0:ConsistentScopedSubst s m
  -> s1:ConsistentScopedSubst (domain s0) m
  -> {v:ConsistentScopedSubst s m | domain v = domain s1}
@-}
composeSubst
  :: Set Int -> IntMap (Set Int) -> Subst Term -> Subst Term -> Subst Term
composeSubst s m s0 (Subst xs) =
  Subst (map (fmap (substitute s m s0)) xs)

{-@
substituteFormula
  :: s:Set Int
  -> m:IntMap (Set Int)
  -> ss:ConsistentScopedSubst s m
  -> {f:ScopedFormula (domain ss) | consistentScopes m f}
  -> {v:ScopedFormula s |
          formulaSize f == formulaSize v
       && consistentScopes m v
       && existsCount v = existsCount f
     } / [formulaSize f]
@-}
substituteFormula
  :: Set Int -> IntMap (Set Int) -> Subst Term -> Formula -> Formula
substituteFormula s m ss = \case
    Forall v f
      | Set.member v s ->
        let u = freshVar s
            s' = Set.insert u s
            ss' = extendSubst s' m ss v (V u)
            f' = substituteFormula s' m ss' f
         in
            Forall u f'
      | otherwise ->
        let s' = Set.insert v s
            ss' = extendSubst s' m ss v (V v)
            f' = substituteFormula s' m ss' f
         in
            Forall v f'
    Exists v f
      | Set.member v s ->
        let u = freshVar s
            s' = Set.insert u s
            ss' = extendSubst s' m ss v (V u)
            f' = substituteFormula s' m ss' f
         in
            Exists u f'
      | otherwise ->
        let s' = Set.insert v s
            ss' = extendSubst s' m ss v (V v)
            f' = substituteFormula s' m ss' f
         in
            Exists v f'
    Conj f1 f2 ->
      Conj (substituteFormula s m ss f1) (substituteFormula s m ss f2)
    Then (t0, t1) f2 ->
      Then (substitute s m ss t0, substitute s m ss t1)
           (substituteFormula s m ss f2)
    Eq t0 t1 -> Eq (substitute s m ss t0) (substitute s m ss t1)

{-@ reflect consistentScopes @-}
consistentScopes :: IntMap (Set Int) ->  Formula -> Bool
consistentScopes m (Forall _ f) = consistentScopes m f
consistentScopes m (Exists _ f) = consistentScopes m f
consistentScopes m (Conj f1 f2) =
      consistentScopes m f1 && consistentScopes m f2
consistentScopes m (Then (t0, t1) f2) =
     consistentScopes m f2
  && consistentScopesTerm m t0
  && consistentScopesTerm m t1
consistentScopes m (Eq t0 t1) =
     consistentScopesTerm m t0
  && consistentScopesTerm m t1

{-@ reflect consistentScopesTerm @-}
consistentScopesTerm :: IntMap (Set Int) -> Term -> Bool
consistentScopesTerm m (V _) = True
consistentScopesTerm m (SA (i, s)) =
       IntMap.lookup i m == Just (domain s)
    && consistentScopesSubst m s
consistentScopesTerm m U = True
consistentScopesTerm m (L t) = consistentScopesTerm m t
consistentScopesTerm m (P t0 t1) =
    consistentScopesTerm m t0 && consistentScopesTerm m t1

{-@ opaque-reflect consistentScopesSubst @-}
{-@ ignore consistentScopesSubst @-}
consistentScopesSubst :: IntMap (Set Int) -> Subst Term -> Bool
consistentScopesSubst m (Subst xs) =
    all (\(i, t) -> consistentScopesTerm m t) xs

{-@
// Another property we assume of sustitutions.
assume castConsistentScopesSubst
  :: s:Set Int
  -> m:IntMap (Set Int)
  -> ss:ConsistentScopedSubst s m
  -> {v:Subst (ConsistentScopedTerm s m) | v = ss}
@-}
castConsistentScopesSubst
  :: Set Int -> IntMap (Set Int) -> Subst Term -> Subst Term
castConsistentScopesSubst _ _ ss = ss

{-@
// Reciprocal of castConsistentScopesSubst, which is used to prove that
// a substitution has consistent scopes if it range does.
assume lemmaConsistentScopesSubst
  :: m:IntMap (Set Int)
  -> ss:Subst {t:Term | consistentScopesTerm m t}
  -> { consistentScopesSubst m ss}
@-}
lemmaConsistentScopesSubst
  :: IntMap (Set Int) -> Subst Term -> ()
lemmaConsistentScopesSubst _ _ = ()
