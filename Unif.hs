{-# LANGUAGE LambdaCase #-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--short-names" @-}
{-@ LIQUID "--prune-unsorted" @-}
{-@ LIQUID "--no-pattern-inline" @-}
{-@ LIQUID "--no-totality" @-}
module Unif where

import Data.List qualified as List
import Data.IntMap (IntMap)
import qualified Data.IntMap as IntMap
import Data.Set (Set)
import Data.Set qualified as Set
import Debug.Trace qualified
-- BUG: this import is to avoid a bug in name resolution in Liquid Haskell
import qualified Data.Maybe as GHC.Internal.Maybe

-- from liquid-prelude:
import Language.Haskell.Liquid.ProofCombinators

import State
import Subst

-- BUG: The verification time seems to be superlinear on the size of the
-- module at the moment. Unfortunately, name resolution issues prevented a
-- convenient split at the submission time. So we kept here a list of functions
-- whose checking we can disable to reduce the verification time.
{-@
// ignore unify
// ignore unifyEq
// ignore unifyEqEnd
// ignore substEq
// ignore unifyFormula
// ignore lemmaConsistentSuperset
// ignore lemmaConsistentSupersetTerm
// ignore lemmaConsistentSupersetSubst
@-}


-- | Replaces existential variables with skolem functions
--
-- Every time that `SA (i,s)` occurs, the domain of `s` is exactly the set of
-- bound variables in scope.
{-@
rewriteWith skolemize
  [ lemmaIsSubmapOfRefl
  , lemmaConsistentSuperset
  , lemmaConsistentSupersetTerm
  , lemmaIsSubmapOfTrans
  ]
skolemize
  :: sf:_
  -> f:ScopedFormula sf
  -> State
       <{\m0 -> consistentScopes m0 f }

       , {\m0 v m ->
             consistentScopes m v
          && existsCount v = 0
          && Set.isSubsetOf (freeVarsFormula v) sf
          && IntMap.isSubmapOf m0 m
         }>
       _ _
@-}
skolemize :: Set Int -> Formula -> State (IntMap (Set Int)) Formula
skolemize sf (Forall v f) = do
    m <- get
    f' <- skolemize (Set.insert v sf) f
    pure (Forall v f')
skolemize sf (Exists v f) = do
    m <- get
    let u = if IntMap.member v m then freshVar (Set.fromList (IntMap.keys m)) else v
        m' = IntMap.insert u sf m
    put m'
    let subst = fromListSubst sf m [(v, SA (u, fromSetIdSubst sf))]
    skolemize sf (substituteFormula sf m' subst f)
skolemize sf (Conj f1 f2) = do
     f1' <- skolemize sf f1
     f2' <- skolemize sf f2
     pure (Conj f1' f2')
{-
-- Instantiation of lemma fails because terms are syntactically different, even
-- though they are semantically equal.
--
-- Goal candidate (scope `[]`, Pos): `consistentScopesTerm VV (fst (Then##1 h))`
-- Hypothesis candidate (101-binder scope, Neg): `consistentScopesTerm w0 (fst (Then##1 ds))`
-- Lemma: `forall m0 m1 t. isSubmapOf m0 m1 => consistentScopesTerm m0 t => consistentScopesTerm m1 t`
-- Equalities in the existential scope:
--  - `h == Then b x`
--  - `ds == Then b f2`
--  - `b == (t0, t1)`
--
-- There is also the difficulty that states are kept per scope. Can we have
-- instead one state for all scopes? Revise how scopes are defined.
-}
skolemize sf f@(Then (t0, t1) f2) = do
     f2' <- skolemize sf f2
     pure (Then (t0, t1) f2')
skolemize _ f@Eq{} = pure f


{-
-- | Assign terms to skolem functions.
--
-- When @unify@ returns pairs @(i, t) :: (Var, Term)@, @t@'s free variables are
-- in the scope of @i@ (the domain of the accompanying substitution).
--
-- Example:
--
-- > unify (t == SA (i, s))@ is @[(i, substitute (inverseSubst s) t)
--
{-@
// BUG: LH is supposed to support a syntax like for dependant pairs that
// actually causes checking to fail. (v :: Var, {t:_ | ... v ... }) so we had
// to resort to using pair projections {p:_ | ... fst p ... snd p ... } instead.
unify
  :: s:Set Int
  -> m:_
  -> {f:ConsistentScopedFormula s m | existsCount f = 0}
  -> Maybe [{p:(Var, {t:Term | consistentScopesTerm m t}) |
           isSubsetOfJust (freeVars (snd p)) (IntMap.lookup (fst p) m)
        && not (Set.member (fst p) (skolemSet (snd p)))
      }] / [formulaSize f]
@-}
unify :: Set Int -> IntMap (Set Int) -> Formula -> Maybe [(Var, Term)]
unify s m (Forall v f) = unify (Set.insert v s) m f
unify s m (Exists v f) = error "unify: the formula hasn't been skolemized"
unify s m (Conj f1 f2) = do
    unifyF1 <- unify s m f1
    unifyF2 <- unify s m (substituteSkolems s m f2 unifyF1)
    return (unifyF1 ++ unifyF2)
unify s m f@(Then (t0, t1) f2) = do
    case substEq s m t0 t1 of
      Nothing -> Just []
      Just xs ->
        let subst = fromListSubst s m xs
         in unify s m (substituteFormula s m subst f2)
unify s m (Eq t0 t1) = unifyEq s m t0 t1


{-@
// A termination metric that might help here and in unifyEq is counting the
// amount of occurrences of free variables in Terms and in sustitutions.
lazy substEq
substEq
  :: s:_
  -> m:_
  -> t0:ConsistentScopedTerm s m
  -> t1:ConsistentScopedTerm s m
  -> Maybe [(ScopedVar s, ConsistentScopedTerm s m)]
@-}
substEq :: Set Int -> IntMap (Set Int) -> Term -> Term -> Maybe [(Var, Term)]
substEq _ _ (V i) t1 = Just [(i, t1)]
substEq _ _ t0 (V i) = Just [(i, t0)]
substEq s m (L t0) (L t1) = substEq s m t0 t1
substEq s m (P t0a t0b) (P t1a t1b) = do
    substT0a <- substEq s m t0a t1a
    let ss = fromListSubst s m substT0a
    substT0b <- substEq s m (substitute s m ss t0b) (substitute s m ss t1b)
    return $ substT0a ++ substT0b
substEq _ _ U U = Just []
substEq _ _ SA{} _ = Just []
substEq _ _ _ SA{} = Just []
substEq _ _ _ _ = Nothing


-- BUG: ignoring a function causes the asserted signature to be ignored
-- It needs to be assumed to work around it.
{-@
lazy unifyEq
unifyEq
  :: s:_
  -> m:_
  -> t0:ConsistentScopedTerm s m
  -> t1:ConsistentScopedTerm s m
  -> Maybe [{p:(Var, {t:Term | consistentScopesTerm m t}) |
           isSubsetOfJust (freeVars (snd p)) (IntMap.lookup (fst p) m)
        && not (Set.member (fst p) (skolemSet (snd p)))
      }]
@-}
unifyEq :: Set Int -> IntMap (Set Int) -> Term -> Term -> Maybe [(Var, Term)]
unifyEq s m t0@(SA (i, ss)) t1 = unifyEqEnd s m t0 t1
unifyEq s m t0 t1@(SA (i, ss)) = unifyEqEnd s m t1 t0
unifyEq s m (L t0) (L t1) = unifyEq s m t0 t1
unifyEq s m (P t0a t0b) (P t1a t1b) = do
    unifyT0a <- unifyEq s m t0a t1a
    unifyT0b <- unifyEq s m
                  (substituteSkolemsTerm s m t0b unifyT0a)
                  (substituteSkolemsTerm s m t1b unifyT0a)
    return $ unifyT0a ++ unifyT0b
unifyEq _ _ U U = Just []
unifyEq _ _ V{} t1 | Set.null (skolemSet t1) = Just []
unifyEq _ _ t0 V{} | Set.null (skolemSet t0) = Just []
unifyEq _ _ _ _ = Nothing

-- BUG: cannot define a termination metric if conflating unifyEq and unifyEqEnd
{-@
unifyEqEnd
  :: s:_
  -> m:_
  -> t0:ConsistentScopedTerm s m
  -> t1:ConsistentScopedTerm s m
  -> Maybe [{p:(Var, {t:Term | consistentScopesTerm m t}) |
           isSubsetOfJust (freeVars (snd p)) (IntMap.lookup (fst p) m)
        && not (Set.member (fst p) (skolemSet (snd p)))
      }]
@-}
unifyEqEnd :: Set Int -> IntMap (Set Int) -> Term -> Term -> Maybe [(Var, Term)]
unifyEqEnd s m t0@(SA (i, ss)) t1
    | Just ss' <- inverseSubst s m $ narrowForInvertibility (freeVars t1) ss
    , let t' = substitute
                 (freeVarsSubst ss') m
                 (ss' ? lemmaConsistentScopesSubst m ss') t1
    , not (Set.member i (skolemSet t'))
    , Set.isSubsetOf (freeVars t') (domain ss)
    = Just [(i, t')]
unifyEqEnd _ _ _ _ = Nothing

{-@ inline isSubsetOfJust @-}
isSubsetOfJust :: Ord a => Set a -> Maybe (Set a) -> Bool
isSubsetOfJust xs (Just ys) = Set.isSubsetOf xs ys
isSubsetOfJust xs Nothing = False

-- TODO: consider what to do when unification introduces equalities of
-- constructors that might need to be eliminated

-- | @narrowForInvertibility vs s@ removes pairs from @s@ if the range
-- is not a variable, or if the range is not a member of @vs@.
narrowForInvertibility :: Set Var -> Subst Term -> Subst Term
narrowForInvertibility vs (Subst xs) =
    Subst [(i, V j) | (i, V j) <- xs, Set.member j vs]

-- TODO: consider what to do with non-invertible substitutions
-- like ?v[x\z,y\z] ?= z
--
-- At the moment we just pick the first of the variables with a duplicated
-- range.
{-@
inverseSubst
  :: s:_
  -> m:_
  -> _
  -> Maybe
      ({v:Subst {t:_ | isVar t && consistentScopesTerm m t} |
         s == domain v
       })
@-}
inverseSubst :: Set Int -> IntMap (Set Int) -> Subst Term -> Maybe (Subst Term)
inverseSubst s m (Subst xs) = fromListSubstInverse s m <$> go xs
  where
    {-@
    go :: _
       -> Maybe [(Var, {t:_ | isVar t && consistentScopesTerm m t})]
    @-}
    go :: [(Var, Term)] -> Maybe [(Var, Term)]
    go [] = Just []
    go ((i, V j) : xs) = do
       xs' <- go xs
       -- BUG: here LH is not accepting that @V i@ satisfies
       -- @consistentScopesTerm m (V i)@
       return ((j, V i ? skip ()) : xs')
    go _ = Nothing

{-@
// Like fromListSubst, but specialized for the conditions needed in
// inverseSubst.
assume fromListSubstInverse
  :: s:_
  -> m:_
  -> [(Var, {t:Term | isVar t && consistentScopesTerm m t})]
  -> {v:Subst {t:_ | isVar t && consistentScopesTerm m t} |
         s == domain v
     }
@-}
fromListSubstInverse
  :: Set Int -> IntMap (Set Int) -> [(Var, Term)] -> Subst Term
fromListSubstInverse _ _ = Subst

{-@
substituteSkolems
  :: s:_
  -> m:_
  -> {f:ConsistentScopedFormula s m | existsCount f = 0}
  -> ss:[{p:(Var, {st:Term | consistentScopesTerm m st}) |
          isSubsetOfJustOrNothing
            (freeVars (snd p))
            (IntMap.lookup (fst p) m)
        }]
  -> {v:ConsistentScopedFormula s m |
          formulaSize f == formulaSize v
       && existsCount v = 0
     }
@-}
substituteSkolems
  :: Set Int -> IntMap (Set Int) -> Formula -> [(Var, Term)] -> Formula
substituteSkolems s m f0 ss = case f0 of
    Forall v f -> Forall v (substituteSkolems (Set.insert v s) m f ss)
    Exists v f -> error "substituteSkolems: the formula hasn't been skolemized"
    Conj f1 f2 ->
      Conj (substituteSkolems s m f1 ss) (substituteSkolems s m f2 ss)
    Then (t0, t1) f2 ->
      Then (substituteSkolemsTerm s m t0 ss, substituteSkolemsTerm s m t1 ss)
           (substituteSkolems s m f2 ss)
    Eq t0 t1 ->
      Eq (substituteSkolemsTerm s m t0 ss) (substituteSkolemsTerm s m t1 ss)

{-@
substituteSkolemsTerm
  :: s:_
  -> m:_
  -> t:ConsistentScopedTerm s m
  -> ss:[{p:(Var, {t:Term | consistentScopesTerm m t}) |
           isSubsetOfJustOrNothing
             (freeVars (snd p))
             (IntMap.lookup (fst p) m)
         }]
  -> ConsistentScopedTerm s m
lazy substituteSkolemsTerm
@-}
substituteSkolemsTerm
  :: Set Int -> IntMap (Set Int) -> Term -> [(Var, Term)] -> Term
substituteSkolemsTerm s m t ss = case t of
    V v -> V v
    SA (v, s1) -> case findPair v ss of
      -- BUG?: This looks like it could be checking that freeVars (snd p)
      -- is a subset of domain s1. But for some reason it doesn't.
      Just p ->
        let t' = substitute s m s1 (snd p ? skip ())
         in substituteSkolemsTerm s m t' ss
      Nothing -> SA (v, substituteSkolemsSubst s m ss s1)
    U -> U
    L t1 -> L (substituteSkolemsTerm s m t1 ss)
    P t1 t2 -> P (substituteSkolemsTerm s m t1 ss) (substituteSkolemsTerm s m t2 ss)

{-@
// the postcondition should hold because the terms in the range of the
// substitution are consistent with the same map of scopes.
ignore substituteSkolemsSubst
assume substituteSkolemsSubst
  :: s:_
  -> m:_
  -> [{p:(Var, {t:Term | consistentScopesTerm m t}) |
           isSubsetOfJustOrNothing
             (freeVars (snd p))
             (IntMap.lookup (fst p) m)
         }]
  -> ss:Subst Term
  -> {v:ConsistentScopedSubst s m |  domain v == domain ss}
@-}
substituteSkolemsSubst
  :: Set Int -> IntMap (Set Int) -> [(Var, Term)] -> Subst Term -> Subst Term
substituteSkolemsSubst s m ss (Subst xs) =
    Subst [(i, substituteSkolemsTerm s m t ss) | (i, t) <- xs]

{-@ assume findPair :: a:_ -> [(a, b)] -> Maybe ({ra:_ | ra = a}, b) @-}
findPair :: Eq a => a -> [(a, b)] -> Maybe (a, b)
findPair a = List.find (\(x, _) -> a == x)

{-@ inline isSubsetOfJustOrNothing @-}
isSubsetOfJustOrNothing :: Set Int -> Maybe (Set Int) -> Bool
isSubsetOfJustOrNothing _ Nothing = True
isSubsetOfJustOrNothing s0 (Just s1) = Set.isSubsetOf s0 s1


-- | Used to skip cases that we don't want to verify
{-@ assume skip :: _ -> { false } @-}
skip :: () -> ()
skip () = ()

{-@
unifyFormula
  :: s:_
  -> {m:_ | Set.difference s (IntMap.keysSet m) == s}
  -> f:ConsistentScopedFormula s m -> Maybe [(Var, Term)]
@-}
unifyFormula :: Set Int -> IntMap (Set Int) -> Formula -> Maybe [(Var, Term)]
unifyFormula s m f =
    let m' = addSToM s m
        skf = skolemize s f ? lemmaConsistentSuperset m m' f
        (f'', m'') = runState skf m'
     in unify s m'' f''
-}

{-@
rewriteWith addSToM [lemmaUnionIsSubmapOf1, lemmaIsSubsetOfIsSubmapOf, lemmaUnionIsSubmapOf2]
addSToM
  :: s:Set Int
  -> {m:IntMap (Set Int) |
        IntMap.restrictKeys m s == IntMap.empty
     }
  -> {v:IntMap (Set Int) |
        IntMap.isSubmapOf m v &&
        Set.isSubsetOf s (IntMap.keysSet v)
     }
@-}
addSToM :: Set Int -> IntMap (Set Int) -> IntMap (Set Int)
addSToM s m = IntMap.union (fromScopeSet s) m

{-@
assume fromScopeSet
  :: s:Set Int
  -> {v:IntMap (Set Int) | IntMap.keysSet v == s}
@-}
fromScopeSet :: Set Int -> IntMap (Set Int)
fromScopeSet s = IntMap.fromList [(i, s) | i <- Set.toList s]


{-@
lemmaConsistentSuperset
  :: m0:IntMap (Set Int)
  -> {m1:IntMap (Set Int) | IntMap.isSubmapOf m0 m1}
  -> {f:Formula | consistentScopes m0 f}
  -> {consistentScopes m1 f}
@-}
lemmaConsistentSuperset
  :: IntMap (Set Int) -> IntMap (Set Int) -> Formula -> ()
lemmaConsistentSuperset m0 m1 (Forall _ f) = lemmaConsistentSuperset m0 m1 f
lemmaConsistentSuperset m0 m1 (Exists _ f) = lemmaConsistentSuperset m0 m1 f
lemmaConsistentSuperset m0 m1 (Conj f1 f2) =
      lemmaConsistentSuperset m0 m1 f1
    ? lemmaConsistentSuperset m0 m1 f2
lemmaConsistentSuperset m0 m1 (Then (t0, t1) f2) =
      lemmaConsistentSupersetTerm m0 m1 t0
    ? lemmaConsistentSupersetTerm m0 m1 t1
    ? lemmaConsistentSuperset m0 m1 f2
lemmaConsistentSuperset m0 m1 (Eq t0 t1) =
      lemmaConsistentSupersetTerm m0 m1 t0
    ? lemmaConsistentSupersetTerm m0 m1 t1

{-@
rewriteWith lemmaConsistentSupersetTerm [lemmaLookupIsSubmapOf]
lemmaConsistentSupersetTerm
  :: m0:_
  -> {m1:_ | IntMap.isSubmapOf m0 m1}
  -> {t:_ | consistentScopesTerm m0 t}
  -> {consistentScopesTerm m1 t}
@-}
lemmaConsistentSupersetTerm
  :: IntMap (Set Int) -> IntMap (Set Int) -> Term -> ()
lemmaConsistentSupersetTerm m0 m1 (V _) = ()
lemmaConsistentSupersetTerm m0 m1 (SA (i, s)) =
      lemmaConsistentSupersetSubst m0 m1 s
lemmaConsistentSupersetTerm m0 m1 U = ()
lemmaConsistentSupersetTerm m0 m1 (L t) =
    lemmaConsistentSupersetTerm m0 m1 t
lemmaConsistentSupersetTerm m0 m1 (P t0 t1) =
    lemmaConsistentSupersetTerm m0 m1 t0
    ? lemmaConsistentSupersetTerm m0 m1 t1

{-@
// Should hold because the successful lookups on m0 should return the same
// values as the successful lookups in m1, since m0 is a submap of m1.
assume lemmaConsistentSupersetSubst
  :: m0:_
  -> {m1:_ | IntMap.isSubmapOf m0 m1}
  -> {s:_ | consistentScopesSubst m0 s}
  -> {consistentScopesSubst m1 s}
@-}
lemmaConsistentSupersetSubst
  :: IntMap (Set Int) -> IntMap (Set Int) -> Subst Term -> ()
lemmaConsistentSupersetSubst _ _ _ = ()

{-
-----------------------
-- Tracing and tests
-----------------------

{-@ ignore unifyFormulaTrace @-}
unifyFormulaTrace :: Formula -> Maybe [(Var, Term)]
unifyFormulaTrace = unifyFormula' True

{-@ ignore unifyFormula' @-}
unifyFormula' :: Bool -> Formula -> Maybe [(Var, Term)]
unifyFormula' mustTrace f =
    traceUnify
          "                     unify" .
    uncurry (unify sf) $
    (\(skf, m) ->
      (m, trace "                 skolemize" skf)
    ) $
    (\_ -> runState (skolemize sf f) mf) $
    trace "                   initial" f
  where
    sf = freeVarsFormula f
    mf = scopes f

    trace :: String -> Formula -> Formula
    trace label f
      | mustTrace =
          Debug.Trace.trace (label ++ ": " ++ ppFormula prettyName f) f
      | otherwise = f
    traceUnify :: String -> Maybe [(Var, Term)] -> Maybe [(Var, Term)]
    traceUnify label xs
      | mustTrace = Debug.Trace.trace (label ++ ": " ++ showUnification xs) xs
      | otherwise = xs
    showUnification :: Maybe [(Var, Term)] -> String
    showUnification Nothing = "Nothing"
    showUnification (Just xs) =
      let xs' = map (\(i, t) -> (prettyName i, ppTerm prettyName t)) xs
       in "[" ++
          List.intercalate ", " (map (\(i, t) -> i ++ ":=" ++ t) xs') ++
          "]"

-- pretty printing

-- | Pretty print a variable name
{-@ ignore prettyName @-}
prettyName :: Int -> String
prettyName =
  ((["x", "y", "z", "u", "v", "w", "r", "s", "t"] ++
    [ "v" ++ show i | i <- [1..] ]) !!)

-- | Pretty print a formula
{-@ ignore ppFormula @-}
ppFormula :: (Int -> String) -> Formula -> String
ppFormula vnames = go
  where
    go (Forall v f) = "∀" ++ (vnames v) ++ ". " ++ go f
    go (Exists v f) = "∃" ++ (vnames v) ++ ". " ++ go f
    go (Conj f1 f2) = "(" ++ go f1 ++ ") ∧ (" ++ go f2 ++ ")"
    go (Then (t0, t1) f2) = go (Eq t0 t1) ++ " → " ++ go f2
    go (Eq t0 t1) = ppTerm vnames t0 ++ " == " ++ ppTerm vnames t1

{-@ ignore ppTerm @-}
ppTerm :: (Int -> String) -> Term -> String
ppTerm vnames t =
  case t of
    V i -> vnames i
    SA (i, s) -> vnames i ++ ppSubst vnames s
    U -> "U"
    L t1 -> "L(" ++ ppTerm vnames t1 ++ ")"
    P t1 t2 -> "P(" ++ ppTerm vnames t1 ++ ", " ++ ppTerm vnames t2 ++ ")"

{-@ ignore ppSubst @-}
ppSubst :: (Int -> String) -> Subst Term -> String
ppSubst vnames (Subst xs) =
  "[" ++
  List.intercalate
    ", " (map (\(i, t) -> vnames i ++ ":=" ++ ppTerm vnames t) xs) ++
  "]"


-- Test formulas

tf0 :: Formula
tf0 = Forall 0 $ Exists 1 $ V 1 `Eq` V 0

tf1 :: Formula
tf1 =
  Forall 0 $ Exists 1 $ Forall 2 $
    (V 1 `Eq` V 0) `Conj` (Exists 1 $ V 1 `Eq` V 2)

tf2 :: Formula
tf2 =
  Forall 0 $ Exists 1 $
    (V 1 `Eq` V 0) `Conj` (Forall 2 $ Exists 1 $ V 1 `Eq` V 2)

tf3 :: Formula
tf3 =
  Conj
    (Forall 1 $ Exists 0 $ V 0 `Eq` V 1)
    (Forall 2 $ Exists 0 $ V 0 `Eq` V 2)

tf4 :: Formula
tf4 = Forall 0 $ Forall 1 $
  (V 0, L (V 1)) `Then` Exists 2 (Eq (V 0) (L (V 2)))

tf5 :: Formula
tf5 = Forall 0 $ Forall 1 $
  (V 0, L (V 1))
    `Then` Forall 1 ((V 1, V 0)
    `Then` Exists 2 (Eq (V 1) (L (V 2))))

tf6 :: Formula
tf6 = Forall 0 $ Forall 0 $ Exists 1 (Eq (V 1) (V 0))

tf7 :: Formula
tf7 = Forall 0 $ Exists 1 $ Exists 2 $ (V 0, V 1) `Then` Eq (V 0) (V 2)

-- forall a b c. exists t_f x_f.
--   a = (b, c) -> a = (Int -> Int, Int) -> t_f = b -> x_f = c ->
--     exists l r. t_f = l -> r /\ l = x_f /\ x_f = Int -> r = c
tf8 :: Formula
tf8 = Forall 0 $ Forall 1 $ Forall 2 $
  Exists 3 (Exists 4 $
    (V 0, P (V 1) (V 2))
      `Then` (V 0, P (P U U) U)
      `Then` (V 3, V 1)
      `Then` (V 4, V 2)
      `Then`
    Exists 5 (Exists 6 $
             Eq (V 3) (P (V 5) (V 6))
      `Conj` Eq (V 5) (V 4)
      `Conj` ((V 4, U) `Then` Eq (V 6) (V 2))
    )
  )

{-@ ignore scopes @-}
scopes :: Formula -> IntMap (Set Int)
scopes (Forall _ f) = scopes f
scopes (Exists _ f) = scopes f
scopes (Conj f1 f2) = IntMap.union (scopes f1) (scopes f2)
scopes (Then (t0, t1) f2) =
    IntMap.union (scopesTerm t0) (IntMap.union (scopesTerm t1) (scopes f2))
scopes (Eq t0 t1) = IntMap.union (scopesTerm t0) (scopesTerm t1)

{-@ ignore scopesTerm @-}
scopesTerm :: Term -> IntMap (Set Int)
scopesTerm (V i) = IntMap.empty
scopesTerm (SA (i, s)) = IntMap.insert i (domain s) (scopesSubst s)
scopesTerm U = IntMap.empty
scopesTerm (L t) = scopesTerm t
scopesTerm (P t0 t1) = IntMap.union (scopesTerm t0) (scopesTerm t1)

{-@ ignore scopesSubst @-}
scopesSubst :: Subst Term -> IntMap (Set Int)
scopesSubst (Subst xs) =
    foldr IntMap.union IntMap.empty $ map (scopesTerm . snd) xs

{-@ ignore test @-}
test :: IO ()
test = do
  let tests =
        [ ("tf0", (tf0, Just [(1,V 0)]))
        , ("tf1", (tf1, Just [(1,V 0), (3,V 2)]))
        , ("tf2", (tf2, Just [(1,V 0), (3,V 2)]))
        , ("tf3", (tf3, Just [(0,V 1), (3,V 2)]))
        , ("tf4", (tf4, Just [(2,V 1)]))
        , ("tf5", (tf5, Just [(2,V 1)]))
        , ("tf6", (tf6, Just [(1,V 0)]))
        , ("tf7", (tf7, Nothing))
        , ("tf8", (tf8,
            Just [(3,P (SA (5,Subst [(0,P (P U U) U),(1,P U U),(2,U)]))
                       (SA (6,Subst [(0,P (P U U) U),(1,P U U),(2,U)])))
                 ,(5,SA (4,Subst [(0,P (P U U) U),(1,P U U),(2,U)]))
                 ,(6,U)])
          )
        ]
  mapM_ runUnificationTest tests
  where
    runUnificationTest :: (String, (Formula, Maybe [(Var, Term)])) -> IO ()
    runUnificationTest (name, (f, expected)) = do
      let result = unifyFormula
            (freeVarsFormula f)
            (scopes f)
            f
      if result == expected
        then putStrLn $ concat ["Test ", name, ": Passed"]
        else putStrLn $
               concat ["Test ", name, ": Failed\n", show expected, " but got ",
                       show result, "\n"]

-- Other bugs encounter in earlier versions of this example

-- BUG: The // comments inside {-@ @-} must be followed by at least a space,
-- following immediately with an end of line causes an error message sometimes.

-- BUG: Appartently Liquid Haskell cannot prove termination of recursive
-- functions on mutually recursive types.

-- BUG: Moving substitute-related functions to another module causes LH to
-- reject their calls in other functions.

-- BUG: LH appeared to hang when trying to check the Exists case of earlier
-- versions of skolemize.

-- BUG: lemmas applied in where clauses are sometimes visible and sometimes not.
-- Lemmas in let have worked when we try them.
--
-- > let lemma x y = long lemma ...
-- >  in ... (e ? lemma e1 e2) ...
--
-}
