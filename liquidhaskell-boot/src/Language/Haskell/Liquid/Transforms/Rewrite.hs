{-# LANGUAGE OverloadedStrings         #-}
{-# LANGUAGE FlexibleInstances         #-}
{-# LANGUAGE GADTs                     #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE RankNTypes                #-}
{-# LANGUAGE TupleSections             #-}
{-# LANGUAGE UndecidableInstances      #-}
{-# LANGUAGE FlexibleContexts          #-}
{-# LANGUAGE ViewPatterns              #-}

{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | This module contains functions for recursively "rewriting"
--   GHC core using "rules".

module Language.Haskell.Liquid.Transforms.Rewrite
  ( -- * Top level rewrite function
    rewriteBinds

  -- * Low-level Rewriting Function
  -- , rewriteWith

  -- * Rewrite Rule
  -- ,  RewriteRule

  ) where

import           Liquid.GHC.API as Ghc hiding (get, showPpr)
import           Language.Haskell.Liquid.GHC.TypeRep ()
import           Data.Bifunctor (first)
import           Data.Maybe     (fromMaybe, isJust, listToMaybe, mapMaybe)
import           Control.Monad (zipWithM)
import           Control.Monad.State hiding (lift)
import           Language.Haskell.Liquid.Misc (Nat)
import           Language.Haskell.Liquid.GHC.Misc (unTickExpr, isTupleId, mkAlive)
import           Language.Haskell.Liquid.Types.Errors (impossible)
import           Language.Haskell.Liquid.UX.Config  (Config, noSimplifyCore)
import qualified Data.List as L

--------------------------------------------------------------------------------
-- | Top-level rewriter --------------------------------------------------------
--------------------------------------------------------------------------------
rewriteBinds :: Config -> [CoreBind] -> [CoreBind]
rewriteBinds cfg
  | simplifyCore cfg
  -- 'inlineLoopBreakerTop' needs all of the top level bindings together. The
  -- stages on either side of it rewrite one top level binding at a time.
  = fmap afterLoopBreakers . inlineLoopBreakerTop . fmap beforeLoopBreakers
  | otherwise
  = id
  where
    beforeLoopBreakers =
      rewriteBindWith strictifyLazyLets
        . inlineFailCases
    afterLoopBreakers =
      normalizeTuples
        . rewriteBindWith undollar
        . tidyTuples
        . rewriteBindWith inlineLoopBreakerTx

simplifyCore :: Config -> Bool
simplifyCore = not . noSimplifyCore

undollar :: RewriteRule
undollar e
    | Just (f, a) <- splitDollarApp e =
      Just $ App f a
    | otherwise = Nothing

tidyTuples :: CoreBind -> CoreBind
tidyTuples ce = case ce of
   NonRec x e -> NonRec x (evalState (go e) [])
   Rec xs -> Rec $ map (fmap (\e -> evalState (go e) [])) xs
  where
    go (Tick t e)
      = Tick t <$> go e
    go (Let (NonRec x ex) e)
      = do ex' <- go ex
           e'  <- go e
           return $ Let (NonRec x ex') e'
    go (Let (Rec bes) e)
      = Let <$> (Rec <$> mapM goRec bes) <*> go e
    go (Case (Var v) x t alts)
      = Case (Var v) x t <$> mapM (goAltR v) alts
    go (Case e x t alts)
      = Case e x t <$> mapM goAlt alts
    go (App e1 e2)
      = App <$> go e1 <*> go e2
    go (Lam x e)
      = Lam x <$> go e
    go (Cast e c)
      = (`Cast` c) <$> go e
    go e
      = return e

    goRec (x, e)
      = (x,) <$> go e

    goAlt (Alt c bs e)
      = Alt c bs <$> go e

    goAltR v (Alt c bs e)
      = do m <- get
           case L.lookup (c,v) m of
            Just bs' -> return (Alt c bs' (substTuple bs' bs e))
            Nothing  -> do let bs' = mkAlive <$> bs
                           modify (((c,v),bs'):)
                           return (Alt c bs' e)



normalizeTuples :: CoreBind -> CoreBind
normalizeTuples cb
  | NonRec x e <- cb
  = NonRec x $ go e
  | Rec xes <- cb
  = let (xs,es) = unzip xes in
    Rec $ zip xs (go <$> es)
  where
    go (Let (NonRec x ex) e)
      | Case _ _ _ alts  <- unTickExpr ex
      , [Alt _ vs (Var z)] <- alts
      , z `elem` vs
      = Let (NonRec z (go ex)) (substTuple [z] [x] (go e))
    go (Let (NonRec x ex) e)
      = Let (NonRec x (go ex)) (go e)
    go (Let (Rec xes) e)
      = Let (Rec (fmap go <$> xes)) (go e)
    go (App e1 e2)
      = App (go e1) (go e2)
    go (Lam x e)
      = Lam x (go e)
    go (Case e b t alt)
      = Case (go e) b t ((\(Alt c bs e') -> Alt c bs (go e')) <$> alt)
    go (Cast e c)
      = Cast (go e) c
    go (Tick t e)
      = Tick t (go e)
    go (Type t)
      = Type t
    go (Coercion c)
      = Coercion c
    go (Lit l)
      = Lit l
    go (Var x)
      = Var x


--------------------------------------------------------------------------------
-- | A @RewriteRule@ is a function that maps a CoreExpr to another
--------------------------------------------------------------------------------
type RewriteRule = CoreExpr -> Maybe CoreExpr
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
rewriteBindWith :: RewriteRule -> CoreBind -> CoreBind
--------------------------------------------------------------------------------
rewriteBindWith r (NonRec x e) = NonRec x (rewriteWith r e)
rewriteBindWith r (Rec xes)    = Rec    (fmap (rewriteWith r) <$> xes)

--------------------------------------------------------------------------------
rewriteWith :: RewriteRule -> CoreExpr -> CoreExpr
--------------------------------------------------------------------------------
rewriteWith tx           = go
  where
    go                   = step . txTop
    txTop e              = fromMaybe e (tx e)
    goB (Rec xes)        = Rec         (fmap go <$> xes)
    goB (NonRec x e)     = NonRec x    (go e)
    step (Let b e)       = Let (goB b) (go e)
    step (App e e')      = App (go e)  (go e')
    step (Lam x e)       = Lam x       (go e)
    step (Cast e c)      = Cast (go e) c
    step (Tick t e)      = Tick t      (go e)
    step (Case e x t cs) = Case (go e) x t ((\(Alt c bs e') -> Alt c bs (go e')) <$> cs)
    step e@(Type _)      = e
    step e@(Lit _)       = e
    step e@(Var _)       = e
    step e@(Coercion _)  = e


--------------------------------------------------------------------------------
-- | Rewriting Pattern-Match-Tuples --------------------------------------------
--------------------------------------------------------------------------------

-- | Transforms
--
-- > let ds = case e0 of
-- >            pat -> (x1,...,xn)
-- >     y1 = proj1 ds
-- >     ...
-- >     yn = projn ds
-- >  in e1
--
--  to
--
-- > case e0 of
-- >   pat -> e1[y1 := x1,..., yn := xn]
--
-- Note that the transformation changes the meaning of the expression if
-- evaluation order matters. But it changes it in a way that LH cannot
-- distinguish.
--
-- Also transforms a variant of the above
--
-- > let y1 = case v of
-- >            C x1 ... xn -> xi
-- >     y2 = proj2 v
-- >     ...
-- >     yn = projn v
-- >  in e1
--
--  to
--
-- > case v of
-- >   C x1 ... xn -> e1[y1 := x1,..., yn := xn]
--
-- The purpose of the transformations is to unpack all of the variables in
-- @pat@ at once in a single scope when verifying @e1@, which allows LH to
-- see the dependencies between the fields of @pat@.
--
strictifyLazyLets :: RewriteRule
strictifyLazyLets (Let (NonRec x e@(Case _ _ _ [Alt (DataAlt _) _ _])) rest)
  | Just (bs, bs') <- onlyHasATupleInNestedCases e
  , null (bs' L.\\ bs) -- All variables are from the pattern and occur only once
  , let n = length bs'
  , n > 1
  =
    let (nrbinds, e') = takeBinds n rest
        fields = [ (isProjectionOf x ce, b) | b@(_, ce) <- nrbinds ]
        (projs, otherBinds) = L.partition (isJust . fst) fields
        ss = [ (bs' !! i, v) | (Just i, (v, _)) <- projs ]
        e'' = foldr (\(_, (v, ce)) -> Let (NonRec v ce)) e' otherBinds
     in Just $ Let (NonRec x e) $
        replaceAltInNestedCases (Ghc.exprType e') ss e'' e

strictifyLazyLets (Let (NonRec x e@(Case e0 _ _ [Alt (DataAlt _) bs _])) rest)
  | Just v0 <- isVar e0
  , Just i0 <- isProjectionOf v0 e
  , let n = length bs
  , n > 1
  =
    let (nrbinds, e') = takeBinds (n - 1) rest
        fields = [ (isProjectionOf v0 ce, b) | b@(_, ce) <- nrbinds ]
        (projs, otherBinds) = L.partition (isJust . fst) fields
        ss = [ (bs !! i, v) | (Just i, (v, _)) <- (Just i0, (x, e)) : projs ]
        e'' = foldr (\(_, (v, ce)) -> Let (NonRec v ce)) e' otherBinds
     in Just $ replaceAltInNestedCases (Ghc.exprType e') ss e'' e

strictifyLazyLets _
  = Nothing

-- | Replaces an expression at the end of a sequence of nested cases with a
-- single alternative.
replaceAltInNestedCases
  :: Type
  -> [(Var, Var)]
  -> CoreExpr -- ^ The expression to place at the end of the nested cases
  -> CoreExpr -- ^ The expression with the nested cases
  -> CoreExpr
replaceAltInNestedCases t ss ef = go
  where
    go (Case e0 v _ [Alt c bs e1]) =
      let bs' = [ fromMaybe b (lookup b ss) | b <- bs ]
       in Case e0 v t [Alt c bs' (go e1)]
    go _ = ef


-- | Takes at most n binds from an expression that starts with n non-recursive
-- lets.
takeBinds  :: Nat -> CoreExpr -> ([(Var, CoreExpr)], CoreExpr)
takeBinds nat ce = go nat ce
    where
      go 0 e = ([], e)
      go n (Let (NonRec x e) e') =
        let (xes, e'') = go (n-1) e'
         in ((x,e) : xes, e'')
      go _ e = ([], e)

-- | Checks that the binding is a projections of some data constructor.
-- | Yields the index of the field being projected
isProjectionOf :: Var -> CoreExpr -> Maybe Int
isProjectionOf v (Case xe _ _ [Alt (DataAlt _) ys (Var y)])
  | Just xv <- isVar xe
  , v == xv = y `L.elemIndex` ys
isProjectionOf _ _ = Nothing

--------------------------------------------------------------------------------
-- | `substTuple xs ys e'` returns e' [y1 := x1,...,yn := xn]
--------------------------------------------------------------------------------
substTuple :: [Var] -> [Var] -> CoreExpr -> CoreExpr
substTuple xs ys e = Ghc.substExpr subst e
  where
    inScope = Ghc.mkInScopeSet (Ghc.exprFreeVars e `extendVarSetList` xs)
    subst   = Ghc.extendIdSubstList (Ghc.mkEmptySubst inScope)
                [ (v, Var v') | (v, v') <- zip ys xs ]

-- | Yields the tuple of variables at the end of nested cases with
-- a single alternative each.
--
-- > case e0 of
-- >   pat0 -> case e1 of
-- >     pat1 -> (x1,...,xn)
--
-- Yields both the bound variables of the patterns, and the
-- variables @x1,...,xn@
onlyHasATupleInNestedCases :: CoreExpr -> Maybe ([Var], [Var])
onlyHasATupleInNestedCases = go []
  where
    go bss (Case _ _ _ [Alt (DataAlt _) bs e]) = go (bs:bss) e
    go bss e = (concat bss,) <$> isTuple e

isTuple :: CoreExpr -> Maybe [Var]
isTuple e
  | (Var t, es) <- collectArgs e
  , isTupleId t
  , Just xs     <- mapM isVar (secondHalf es)
  = Just xs
  | otherwise
  = Nothing

isVar :: CoreExpr -> Maybe Var
isVar (Var x) = Just x
isVar (Tick _ e) = isVar e
isVar _       = Nothing

secondHalf :: [a] -> [a]
secondHalf xs = drop (n `div` 2) xs
  where
    n         = length xs


inlineLoopBreakerTx :: RewriteRule
inlineLoopBreakerTx (Let b e) = Just $ Let (inlineLoopBreaker (Ghc.exprFreeVars e') b') e'
  where
    (nrbinds, e0) = collectNonRecLets e
    (b', nrbinds') = floatInAliasesAndSelectors b nrbinds
    e' = mkLets nrbinds' e0
inlineLoopBreakerTx _ = Nothing

-- | Applies 'inlineLoopBreaker' to each of the top level bindings.
inlineLoopBreakerTop :: [CoreBind] -> [CoreBind]
inlineLoopBreakerTop = go []
  where
    go done [] = reverse done
    go done (b : bs) =
      -- An alias or a selector of the group b is expected among the bindings
      -- after it, bs. The desugarer ends with an occurrence analysis that puts
      -- a binding after the ones it refers to. The bindings before it, done,
      -- are searched as well so that this pass does not rely on that order.
      let (b', done') = floatInAliasesAndSelectors b done
          (b'', bs') = floatInAliasesAndSelectors b' bs
       in go (inlineLoopBreaker (bindsFreeVars (done' ++ bs')) b'' : done') bs'

    bindsFreeVars = exprsFreeVars . concatMap rhssOfBind

-- | The free variables of all of the expressions.
exprsFreeVars :: [CoreExpr] -> VarSet
exprsFreeVars = foldr (unionVarSet . Ghc.exprFreeVars) emptyVarSet

-- | Moves aliases, and bindings that select a component of a tuple (GHC
-- calls these tuple selectors), into the recursive group that they refer to.
-- In the following, @v@ is an alias of @v0@. No binding of the group refers
-- to @v@, so @v@ is not in the group. It has a @let@ of its own after the
-- group, and @e@ is the code that follows.
--
-- > letrec
-- >   v0 = e0
-- >   w = e1
-- > in let v = v0 in e
--
-- becomes
--
-- > letrec
-- >   v0 = e0
-- >   w = e1
-- >   v = v0
-- > in e
--
-- At the top level there is no @in@. The group and the alias are two of the
-- bindings of the module, and the alias may come before or after the group.
-- GHC prints a recursive group at the top level between @Rec {@ and
-- @end Rec }@.
--
-- > Rec {
-- > v0 = e0
-- > w = e1
-- > end Rec }
-- >
-- > v = v0
--
-- becomes
--
-- > Rec {
-- > v0 = e0
-- > w = e1
-- > v = v0
-- > end Rec }
--
-- Afterwards 'removeRecAliases' finds the alias in the group and removes it.
-- If the alias had been left where it was, it would have counted as code
-- outside the group that refers to @v0@, and 'removeRecAliases' would have
-- left @v0@ alone. A binding that selects from a tuple that the group binds
-- is moved in the same way, so that 'removeRecTuples' finds it in the group.
--
-- An alias is moved only if @v0@ has an internal name, as 'removeRecAliases'
-- would not remove it otherwise.
floatInAliasesAndSelectors
  :: Bind Id -- ^ The recursive group. Any other binding is returned as it is.
  -> [CoreBind] -- ^ The bindings to look in for aliases and selectors.
  -> (Bind Id, [CoreBind])
  -- ^ The group with those moved into it, and the bindings that were not moved.
floatInAliasesAndSelectors (Rec xes) bs =
  (Rec (xes ++ flattenBinds outer), rest)
  where
    (outer, rest) = L.partition (\b -> isAlias b || isSelector b) bs
    isAlias (NonRec _ e)
      | Just v <- isVar e
      = v `elem` map fst xes && isInternalName (varName v)
    isAlias _ = False
    isSelector (NonRec _ e)
      | Just (_, scrut, _) <- tupleSelector e
      , (Var t, _) <- collectArgs scrut
      = t `elem` map fst xes
    isSelector _ = False
floatInAliasesAndSelectors b bs = (b, bs)

-- | Changes bindings of the form
--
-- > v = \x1...xn ->
-- >   letrec v0 = \y0...ym -> e0
-- >       in v0 xj..xn
--
-- to
--
-- > v = \x1...xj y0...ym ->
-- >   e0 [ v0 := v x1...xj y0...ym ]
--
-- The same is done to each member of a recursive group that has this form.
-- The tuples and the aliases that GHC leaves in such a group are removed too,
-- by 'removeRecTuples' and 'removeRecAliases'.
-- See Note [Bindings without a signature in recursive groups].
--
-- The first argument holds the free variables of the code outside the
-- binding. It is used for a recursive group alone, where it is passed on to
-- 'removeRecTuples' and 'removeRecAliases'.
inlineLoopBreaker :: VarSet -> Bind Id -> Bind Id
inlineLoopBreaker _ (NonRec x e)
  | Just e' <- inlineLoopBreakerRhs x e
  = Rec [(x, e')]
inlineLoopBreaker scopeFvs (Rec xes)
  = Rec $ removeRecAliases scopeFvs
      [ (x, fromMaybe e $ inlineLoopBreakerRhs x e)
      | (x, e) <- removeRecTuples scopeFvs xes
      ]
inlineLoopBreaker _ b
  = b

-- | @inlineLoopBreakerRhs v e@ is the new right hand side of @v@ if @e@ has
-- the form that 'inlineLoopBreaker' rewrites. The result mentions @v@.
inlineLoopBreakerRhs :: Id -> CoreExpr -> Maybe CoreExpr
inlineLoopBreakerRhs x e
    | Just (lbx, lbe, lbargs) <- hasLoopBreaker be =
       let asPrefix = take (length as - length lbargs) as
           inScope =
             Ghc.mkInScopeSet $
               Ghc.exprFreeVars (ecall asPrefix) `unionVarSet` Ghc.exprFreeVars lbe
           subst = Ghc.extendIdSubst (Ghc.mkEmptySubst inScope) lbx (ecall asPrefix)
           lbe' = Ghc.substExpr subst lbe
        in Just $ mkLams (αs ++ asPrefix) (mkLets nrbinds lbe')
    | otherwise = Nothing
  where
    (αs, as, e') = collectTyAndValBinders e
    (nrbinds, be) = collectNonRecLets e'

    ecall xs = L.foldl' App (L.foldl' App (Var x) (Type . TyVarTy <$> αs)) (Var <$> xs)

    hasLoopBreaker :: CoreExpr -> Maybe (Var, CoreExpr, [CoreExpr])
    hasLoopBreaker (Let (Rec [(x1, e1)]) e2)
      | not (isNoInlinePragma (idInlinePragma x1))
      , (Var x2, args) <- collectArgs e2
      , isLoopBreaker x1
      , x1 == x2
      , all (isJust . isVar) args
      , L.isSuffixOf (mapMaybe getVar args) as
      = Just (x1, e1, args)
    hasLoopBreaker _ = Nothing

    isLoopBreaker =  isStrongLoopBreaker . occInfo . idInfo

    getVar (Var v) = Just v
    getVar _ = Nothing

-- | Removes the aliases that GHC leaves in a recursive group when it
-- desugars bindings without a type signature. In the following, the source
-- defines @v@ as @e0@. GHC binds @e0@ to a local name @v0@ and makes @v@ an
-- alias of it. Any other binding of the group is @w@.
--
-- > letrec
-- >   v0 = e0
-- >   v = v0
-- >   w = e1
--
-- becomes
--
-- > letrec
-- >   v = e0 [ v0 := v ]
-- >   w = e1 [ v0 := v ]
--
-- Afterwards @v@ is bound to its definition in the source. Where that is a
-- function written with its arguments, @v@ now has the lambdas that the
-- termination check pairs with the parameters in the type of @v@.
--
-- This rewrite removes @v0@ from the group. It does not tell an alias that
-- GHC made from one in the source, such as @more = go@, where the code
-- outside the group may refer to @go@. So it is applied only if @v0@ is
-- referred to from the group alone. Two checks establish that. An internal
-- name means that no other module refers to @v0@, and the first argument
-- holds the free variables of the code outside the group, which must not
-- include @v0@.
-- See Note [Bindings without a signature in recursive groups].
removeRecAliases :: VarSet -> [(Id, CoreExpr)] -> [(Id, CoreExpr)]
removeRecAliases scopeFvs xes0 = go xes0
  where
    go xes = case aliases of
      [] -> xes
      (x, y) : _ -> go (removeAlias x y xes)
      where
        aliases =
          [ (x, y)
          | (x, e) <- xes
          , Just y <- [isVar e]
          , isRemovable xes x y
          ]

    -- Whether the binding @x = y@ can be removed and @y@ renamed to @x@.
    isRemovable xes x y =
         x /= y
      -- The group binds y.
      && isJust (lookup y xes)
      -- No other module can refer to y.
      && isInternalName (varName y)
      -- The code outside the group does not refer to y.
      && not (y `elemVarSet` scopeFvs)

    removeAlias x y xes@(unzip -> (zs, es)) =
      let inScope = Ghc.mkInScopeSet . exprsFreeVars $ (Var <$> zs) ++ es
          subst = Ghc.extendIdSubst (Ghc.mkEmptySubst inScope) y (Var x)
       in [ (if z == y then x else z, Ghc.substExpr subst e)
          | (z, e) <- xes
          , z /= x
          ]

-- | Removes the tuple that GHC leaves in a recursive group when it desugars
-- several bindings without a type signature whose types have type variables
-- or class constraints. In the following, the source defines @v@ as @e0@
-- and @w@ as @e1@. GHC binds them to local names @v0@ and @w0@ inside a
-- tuple @t@, which takes the type and dictionary parameters @as@, and makes
-- @v@ and @w@ select from it.
--
-- > letrec
-- >   t = \as ->
-- >     letrec
-- >       v0 = e0
-- >       w0 = e1
-- >      in (v0, w0)
-- >   v = \as -> case t as of (x, _) -> x
-- >   w = \as -> case t as of (_, y) -> y
-- >   ...
--
-- becomes
--
-- > letrec
-- >   v = \as -> e0 [ v0 := v as, w0 := w as ]
-- >   w = \as -> e1 [ v0 := v as, w0 := w as ]
-- >   ...
--
-- Afterwards @v@ and @w@ are bound to their definitions in the source, each
-- taking the parameters @as@ first.
--
-- This rewrite removes @t@ from the group. It is applied only if @t@ is
-- referred to by its selectors alone. So no other binding of the group may
-- mention @t@, and the first argument holds the free variables of the code
-- outside the group, which must not include @t@.
-- See Note [Bindings without a signature in recursive groups].
removeRecTuples :: VarSet -> [(Id, CoreExpr)] -> [(Id, CoreExpr)]
removeRecTuples scopeFvs xes0 = go xes0
  where
    go xes = maybe xes go (listToMaybe (mapMaybe (untuple xes) xes))

    untuple xes (t, e)
      -- t binds a tuple of the functions of an inner group.
      | Just (as, nrbinds, monos, ms) <- recTuple e
      -- The code outside the group does not refer to t.
      , not (t `elemVarSet` scopeFvs)
      -- In the group, only the selectors refer to t.
      , not (any (elemVarSet t . Ghc.exprFreeVars . snd) others)
      = Just $ others ++ polyBinds as nrbinds monos
          [ (m, v) | (v, is) <- sels, Just m <- [lookup is ms] ]
      | otherwise
      = Nothing
      where
        sels =
          [ (v, is)
          | (v, e') <- xes
          , Just (_, scrut, is) <- [tupleSelector e']
          , (Var t', _) <- [collectArgs scrut]
          , t' == t
          ]
        others = [ xe | xe@(x, _) <- xes, x /= t, x `notElem` map fst sels ]

    polyBinds as nrbinds monos exports =
      let poly m = fromMaybe
            (setVarType m (Ghc.exprType (mkLams as (Var m))))
            (lookup m exports)
          calls = [ (m, mkVarApps (Var (poly m)) as) | (m, _) <- monos ]
          inScope = Ghc.mkInScopeSet $ exprsFreeVars (snd <$> calls ++ monos)
          subst = Ghc.extendIdSubstList (Ghc.mkEmptySubst inScope) calls
       in [ (poly m, mkLams as (mkLets nrbinds (Ghc.substExpr subst e)))
          | (m, e) <- monos
          ]

-- | If @e@ has the form
--
-- > \as -> let bs in letrec ves in (v0, .., vn)
--
-- then @recTuple e@ is
--
-- > Just (as, bs, ves, vs@[v0, .., vn])
--
-- with each of @vs@ paired with its position in the tuple. The position is
-- a path of indices, as GHC nests tuples when there are more than 64
-- components.
recTuple :: CoreExpr -> Maybe ([Var], [CoreBind], [(Id, CoreExpr)], [([Int], Id)])
recTuple e
  | (nrbinds, Let (Rec monos) body) <- collectNonRecLets e'
  , Just ms <- tupleVars body
  , all ((`elem` map fst monos) . snd) ms
  = Just (as, nrbinds, monos, ms)
  | otherwise
  = Nothing
  where
    (as, e') = collectBinders e

    tupleVars e0
      | (Var c, args) <- collectArgs e0
      , isTupleId c
      = concat <$> zipWithM component [0 ..] (filter (not . isTypeArg) args)
      | otherwise
      = Nothing

    component i arg
      | Just v <- isVar arg = Just [([i], v)]
      | otherwise = fmap (first (i :)) <$> tupleVars arg

-- | If @e@ has the form
--
-- > \as -> case e0 of (x0, .., xn) -> xi
--
-- then @tupleSelector e@ is
--
-- > Just (as, e0, [i])
--
-- GHC nests tuples when there are more than 64 components. Then @e0@ is
-- itself a selection from a tuple, and for
--
-- > \as -> case (case e1 of (y0, .., ym) -> yj) of (x0, .., xn) -> xi
--
-- the result is
--
-- > Just (as, e1, [j, i])
--
-- and likewise for deeper nesting.
tupleSelector :: CoreExpr -> Maybe ([Var], CoreExpr, [Int])
tupleSelector e
  | Just (scrut, is) <- path e'
  = Just (as, scrut, is)
  | otherwise
  = Nothing
  where
    (as, e') = collectBinders e

    path (Case scrut _ _ [Alt (DataAlt c) xs (Var x)])
      | Ghc.isTupleDataCon c
      , Just i <- L.elemIndex x xs
      = Just $ maybe (scrut, [i]) (fmap (++ [i])) (path scrut)
    path _ = Nothing

{- Note [Bindings without a signature in recursive groups]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC infers the type of a binding without a complete type signature separately
from the bindings with a complete signature that it is mutually recursive with.
A signature is complete when it has no wildcard. In

> count = go 0
>   where
>     go off xs = ... go (off + 1) xs' ... more off xs' ...
>
>     more :: Int -> [Int] -> Bool
>     more off xs = go (off + 1) xs

the type of @go@ is inferred. While that goes on, the recursive calls in @go@
are to a monomorphic binder. Once the type is known, a second binder with the
generalised type gets the source name. The desugarer keeps both. Below, @go0@
stands for the monomorphic binder and @go@ for the other one. In Core the two
have the same name and differ in their uniques.

The parameter @off@ is an offset into the list. It plays no part in
termination. The name is the one used in the tests listed below.

The desugarer defines @go@ from @go0@ in one of three ways, as a wrapper (1),
as an alias (2) or as a selector on a tuple (3).

> go = letrec go0 = \off xs -> ... in go0 -- (1)
> go = go0 -- (2)
> go = \@t -> case ds @t of (x, _) -> x -- (3)

In each of these the type of @go@ has the parameters @off@ and @xs@, and the
right hand side of @go@ does not start with lambdas for them. The termination
checker takes as many variables from the lambdas at the start of a right hand
side as the type has parameters. For these three it finds none. See
'Language.Haskell.Liquid.Constraint.Termination.collectArguments' and
Note [Shape of normalized terms] in "Language.Haskell.Liquid.Transforms.ANF".

A specification for a function in a @where@ or a @let@ is also attached to just
one of @go@ and @go0@. So each of the three is rewritten, leaving one binder
for each source binding, bound to what the source wrote.

None of the rewrites changes what a source binding denotes. After the wrapper
and tuple rewrites a function takes its type and dictionary parameters again
at every recursive call, where GHC's form takes them once. That could repeat
work if the rewritten bindings were run. They never are. LiquidHaskell
verifies the rewritten bindings and GHC compiles the original ones.

The Core shown here is what the plugin desugars, which can differ from the
output of @ghc -ddump-ds@. Before desugaring, the plugin sets the exported
flag, which keeps a binding alive, and NOINLINE on every binder from the
source, local ones included, in
'Liquid.GHC.API.Extra.addNoInlinePragmasToBinds'. So GHC keeps an alias or a
selector that nothing refers to, and it never inlines the tuple @ds@ into a
selector.

1. A wrapper, when one binding has no signature.

> letrec
>   more = \off xs -> go (off + 1) xs
>   go = letrec go0 = \off xs -> ... go0 (off + 1) xs' ... more off xs' ...
>         in go0

Here @go0@ has the body that the source gives @go@, with the recursive call
going to @go0@. The outer @go@ is a wrapper. It binds @go0@ and returns it,
so that @more@ and the body of the outer @letrec@ have a @go@ to call.
'inlineLoopBreakerRhs' puts the body of @go0@ in place of the wrapper, with
@go@ substituted for @go0@.

> letrec
>   more = \off xs -> go (off + 1) xs
>   go = \off xs -> ... go (off + 1) xs' ... more off xs' ...

The wrapper may bind type and dictionary parameters first.

>   go = \@t -> letrec go0 = \u off xs -> ... in go0

Then @go \@t@ is substituted for @go0@.

2. Aliases, when several bindings have no signature and their types have no
type variables and no class constraints. With a second such binding, @step@,
the group is

> letrec
>   more = \off xs -> go (off + 1) xs
>   go0 = \off xs -> ... step0 (off + 1) xs' ... more off xs' ...
>   step0 = \off xs -> ... go0 off xs ...
>   go = go0
>   step = step0

'removeRecAliases' takes one alias at a time. It drops the binding @go = go0@,
renames the binder @go0@ to @go@ and substitutes @go@ for @go0@ in every right
hand side of the group. Then it does the same for @step@.

> letrec
>   more = \off xs -> go (off + 1) xs
>   go = \off xs -> ... step (off + 1) xs' ... more off xs' ...
>   step = \off xs -> ... go off xs ...

The rewrite removes the binder @go0@, so nothing outside the group may refer
to it. Its internal name means that it is not visible outside the module. The
free variables of the code outside the group are passed in, so that an alias
is left alone if that code refers to @go0@. That code can only refer to @go0@
when the alias is one written in the source, such as @more = go@, which this
rewrite does not tell from one that GHC made.

An alias that no member of the group calls is not a member of the group. It
has a binding of its own outside the group, so the group has @step0@ and not
@step@. 'floatInAliasesAndSelectors' moves such aliases into the group first.

3. A tuple, when several bindings have no signature and their types do have
type variables or class constraints. If @go@ and @step@ took one more
parameter, of any type @t@, the group would be

> letrec
>   more = \off xs -> go () (off + 1) xs
>   ds = \@t ->
>     letrec
>       go0 = \u off xs -> ... step0 u (off + 1) xs' ... more off xs' ...
>       step0 = \u off xs -> ... go0 u off xs ...
>      in (go0, step0)
>   go = \@t -> case ds @t of (x, _) -> x
>   step = \@t -> case ds @t of (_, y) -> y

The monomorphic binders are local to the tuple @ds@, and @go@ and @step@ each
select one component of it. 'removeRecTuples' drops @ds@ and the selectors. It
gives each function the type and dictionary parameters of @ds@ and substitutes
@go \@t@ for @go0@ and @step \@t@ for @step0@.

> letrec
>   more = \off xs -> go () (off + 1) xs
>   go = \@t u off xs -> ... step @t u (off + 1) xs' ... more off xs' ...
>   step = \@t u off xs -> ... go @t u off xs ...

The rewrite removes the tuple @ds@, so nothing but the selectors may refer to
it. As with an alias, a selector that no member of the group calls has a
binding of its own outside the group, where it would count as another use of
@ds@. 'floatInAliasesAndSelectors' moves such selectors into the group first.

GHC has no tuple with more than 64 components. For a group with more such
bindings than that, it nests tuples, and each selector is a @case@ on the
result of another. 'recTuple' and 'tupleSelector' follow the nesting.

See tests:

* tests/terminate/pos/PartialSigs1Of2Where.hs
* tests/terminate/pos/PartialSigs1Of2Let.hs
* tests/terminate/pos/PartialSigs1Of2Top.hs
* tests/terminate/pos/PartialSigs1Of3Where.hs
* tests/terminate/pos/PartialSigs1Of3Top.hs
* tests/terminate/pos/PartialSigs1Of3PolyWhere.hs
* tests/terminate/pos/PartialSigs1Of3PolyWhereBothUsed.hs
* tests/terminate/pos/PartialSigs1Of3PolyLet.hs
* tests/terminate/pos/PartialSigs1Of3PolyTop.hs
* tests/terminate/pos/PartialSigs1Of3PolyTopExported.hs
* tests/terminate/pos/PartialSigs1Of3ClassWhere.hs
* tests/terminate/pos/WildcardSigsWhere.hs
* tests/terminate/pos/WildcardSigsPolyWhere.hs
* tests/terminate/pos/WildcardSigsClassWhere.hs
* tests/terminate/pos/ArgSigsWhere.hs
* tests/terminate/pos/ViewPatternWhere.hs
* tests/terminate/pos/FunArgWhere.hs
* tests/terminate/neg/FunArgWhere.hs
* tests/terminate/pos/FunResultWhere.hs
* tests/terminate/neg/PartialSigs1Of3PolyWhere.hs
* tests/terminate/pos/PartialSigs1Of66PolyWhere.hs
* tests/terminate/pos/AliasWhere.hs
* tests/terminate/pos/AliasLet.hs
* tests/terminate/neg/AliasUsedOutsideWhere.hs
-}

collectNonRecLets :: Expr t -> ([Bind t], Expr t)
collectNonRecLets = go []
  where go bs (Let b@(NonRec _ _) e') = go (b:bs) e'
        go bs e'                      = (reverse bs, e')

-- | Inlines bindings of the form
--
-- > let v = \x -> e0
-- >  in e1
--
-- whenever all of the following hold:
--  * "fail" is a prefix of variable @v@,
--  * @x@ is not free in @e0@, and
--  * v is applied to some value in @e1@.
--
-- In addition to inlining, this function also beta reduces
-- the resulting expressions @(\x -> e0) a@ by replacing them
-- with @e0@.
--
inlineFailCases :: CoreBind -> CoreBind
inlineFailCases = go []
  where
    go su (Rec xes)    = Rec (fmap (go' su) <$> xes)
    go su (NonRec x e) = NonRec x (go' su e)

    go' su (App (Var x) _)       | isFailId x, Just e <- getFailExpr x su = e
    go' su (Let (NonRec x ex) e) | isFailId x   = go' (addFailExpr x (go' su ex) su) e

    go' su (App e1 e2)      = App (go' su e1) (go' su e2)
    go' su (Lam x e)        = Lam x (go' su e)
    go' su (Let xs e)       = Let (go su xs) (go' su e)
    go' su (Case e x t alt) = Case (go' su e) x t (goalt su <$> alt)
    go' su (Cast e c)       = Cast (go' su e) c
    go' su (Tick t e)       = Tick t (go' su e)
    go' _  e                = e

    goalt su (Alt c xs e)   = Alt c xs (go' su e)

    isFailId x  = isLocalId x && isSystemName (varName x) && L.isPrefixOf "fail" (getOccString x)
    getFailExpr = L.lookup

    addFailExpr x (Lam v e) su
      | not (elemVarSet v $ exprFreeVars e)  = (x, e):su
    addFailExpr _ _         _  = impossible Nothing "internal error" -- this cannot happen
