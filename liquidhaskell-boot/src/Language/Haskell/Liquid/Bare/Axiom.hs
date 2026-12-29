{-# LANGUAGE OverloadedStrings    #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE FlexibleContexts     #-}
{-# LANGUAGE FlexibleInstances    #-}

{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | This module contains the code that DOES reflection; i.e. converts Haskell
--   definitions into refinements.

module Language.Haskell.Liquid.Bare.Axiom ( makeHaskellAxioms, strengthenSpecWithMeasure, makeAssumeReflectAxioms, AxiomType(..), nonEmbeddedDictParams, nonEmbeddedDictMsg ) where

import Prelude hiding (error)
import Prelude hiding (mapM)
import qualified Control.Exception         as Ex

-- import           Control.Monad.Except      hiding (forM, mapM)
-- import           Control.Monad.State       hiding (forM, mapM)
import qualified Text.PrettyPrint.HughesPJ as PJ -- (text)
import qualified Data.HashSet              as S
import qualified Data.Maybe                as Mb
import Control.Monad.Trans.State.Lazy (runState, get, put)

import qualified Language.Haskell.Liquid.Measure as Ms
import qualified Language.Fixpoint.Types as F
import qualified Liquid.GHC.API as Ghc
import           GHC.Core.Predicate (classifyPredType, Pred(ClassPred), isEqualityClass, isIPClass)
import qualified Language.Haskell.Liquid.GHC.Misc as GM
import           Language.Haskell.Liquid.Types.RefType
import           Language.Haskell.Liquid.Transforms.CoreToLogic
import           Language.Haskell.Liquid.GHC.Misc
import           Language.Haskell.Liquid.Types.Errors
import           Language.Haskell.Liquid.Types.Names
import           Language.Haskell.Liquid.Types.RType
import           Language.Haskell.Liquid.Types.RTypeOp
import           Language.Haskell.Liquid.Types.Specs
import           Language.Haskell.Liquid.Types.Types

import           Language.Haskell.Liquid.Bare.Resolve as Bare
import           Language.Haskell.Liquid.Bare.Types   as Bare
import           Language.Haskell.Liquid.Bare.Measure as Bare
import           Language.Haskell.Liquid.UX.Config
import qualified Data.List as L
import Control.Applicative
import Control.Arrow (second)
import Data.Function (on)
import qualified Data.Map as Map
import qualified Data.HashMap.Strict as M
import System.IO.Unsafe (unsafePerformIO)

findDuplicatePair :: Ord k => (a -> k) -> [a] -> Maybe (a, a)
findDuplicatePair key xs =
  Mb.listToMaybe
    [ (a, b)
    | a:b:_ <- L.groupBy ((==) `on` key) (L.sortOn key xs)
    ]

findDuplicateBetweenLists :: (Ord k) => (a -> k) -> [a] -> [a] -> Maybe (a, a)
findDuplicateBetweenLists key l1 l2 =
  findDuplicate key (Map.fromList [ (key x, x) | x <- l1 ]) l2
  where
    findDuplicate :: Ord k => (a -> k) -> Map.Map k a -> [a] -> Maybe (a, a)
    findDuplicate key' seen l2' =
      Mb.listToMaybe
      [ (x, y) | x <- l2', Just y <- [Map.lookup (key' x) seen]]

-----------------------------------------------------------------------------------------------
makeHaskellAxioms :: GhcSrc -> Bare.Env -> Bare.TycEnv -> LogicMap -> GhcSpecSig -> Ms.BareSpec
                  -> Bare.Lookup [(Ghc.Var, LocSpecType, F.Equation)]
-----------------------------------------------------------------------------------------------
makeHaskellAxioms src env tycEnv lmap spSig spec = do
  let refDefs = getReflectDefs src spSig spec env
  return (concatMap (makeAxioms env tycEnv lmap) refDefs)

-- | Makes the axiom of a reflected function, and the axioms of the local
-- recursive functions that it defines (#2480).
makeAxioms :: Bare.Env -> Bare.TycEnv -> LogicMap
           -> (LocSymbol, Maybe SpecType, Ghc.Var, Ghc.CoreExpr)
           -> [(Ghc.Var, LocSpecType, F.Equation)]
makeAxioms env tycEnv lmap (x, mbT, v, def) =
  makeAxiom env tycEnv lmap (x, mbT, v, def')
  : [ makeAxiom env tycEnv lmap (F.symbol v' <$ x, Nothing, v', e) | (v', e) <- lifted ]
  where
    (def', lifted) = liftLocalRecs (Ghc.tcg_mod (Bare.reTcGblEnv env)) v def

-- | Lambda lifts the local recursive functions in the definition of a
-- reflected function, so they can be reflected as functions of their own.
--
-- A group @letrec g1 = e1; ...; gn = en in body@ becomes the new functions
-- @f$g1, ..., f$gn@, which take as first arguments the type variables and the
-- local variables that occur free in the group. Every occurrence of @gi@ is
-- then replaced with @f$gi \@as ys@.
--
-- Groups that define values, like @ones = 1 : ones@, are lifted as well. As
-- with top-level definitions, the termination check rejects them unless it
-- is disabled.
--
-- Returns the new definition of the reflected function and the definitions
-- of the lifted functions.
liftLocalRecs
  :: Ghc.Module -> Ghc.Var -> Ghc.CoreExpr
  -> (Ghc.CoreExpr, [(Ghc.Var, Ghc.CoreExpr)])
liftLocalRecs thisModule f e0 = (e', reverse lifted)
  where
    (e', (lifted, _)) = runState (go (Ghc.getOccString f) e0) ([], S.empty)

    go p e = case e of
      Ghc.Let (Ghc.Rec xes) body -> liftGroup p xes body
      Ghc.Let (Ghc.NonRec x r) body ->
        Ghc.Let . Ghc.NonRec x <$> go p r <*> go p body
      Ghc.App a b -> Ghc.App <$> go p a <*> go p b
      Ghc.Lam x b -> Ghc.Lam x <$> go p b
      Ghc.Case s b t alts ->
        Ghc.Case <$> go p s <*> pure b <*> pure t <*> mapM (goAlt p) alts
      Ghc.Cast a c -> (`Ghc.Cast` c) <$> go p a
      Ghc.Tick t a -> Ghc.Tick t <$> go p a
      _ -> pure e

    goAlt p (Ghc.Alt c bs r) = Ghc.Alt c bs <$> go p r

    liftGroup p xes body = do
      (done, used) <- get
      let bs = map fst xes
          rhss = map snd xes
          -- The local variables that the group needs from its context. The
          -- top-level binders of the module have external names, and are not
          -- needed as arguments.
          ys = filter (`notElem` bs) $
                 Ghc.exprsSomeFreeVarsList isLocalVar rhss
          as = Ghc.scopedSort $ L.nub $ filter Ghc.isTyVar $
                 Ghc.exprsSomeFreeVarsList Ghc.isTyVar rhss
                 ++ Ghc.tyCoVarsOfTypesList (map Ghc.varType (bs ++ ys))
          (used', names) = L.mapAccumL (freshName p) used (map Ghc.getOccString bs)
          bs' = [ mkLifted n b as ys | (n, b) <- zip names bs ]
          call b' = Ghc.mkVarApps (Ghc.mkTyApps (Ghc.Var b') (Ghc.mkTyVarTys as)) ys
          inScope = Ghc.extendSubstInScopeSet Ghc.emptySubst
                      (Ghc.exprFreeVars (Ghc.Let (Ghc.Rec xes) body))
          su = Ghc.extendIdSubstList (foldl Ghc.extendSubstInScope inScope bs')
                 (zip bs (map call bs'))
      put (done, used')
      rhss' <- sequence
        [ go n (Ghc.mkLams (as ++ tbs ++ ys) (Ghc.substExpr su r'))
        | (n, r) <- zip names rhss
        , let (tbs, r') = Ghc.collectTyBinders r
        ]
      (done', used'') <- get
      put (reverse (zip bs' rhss') ++ done', used'')
      go p (Ghc.substExpr su body)

    -- The type variables that the local function quantifies, as in
    -- @go :: forall a. [a] -> Int@, are moved in front of the new arguments,
    -- so the lifted function has a prenex type like @forall a. Int -> [a] -> Int@.
    mkLifted n b as ys =
      let (tbs, t) = Ghc.splitForAllTyCoVars (Ghc.varType b)
       in Ghc.mkExportedVanillaId
            (Ghc.mkExternalName (liftedUnique b) thisModule (Ghc.mkVarOcc n) (Ghc.getSrcSpan b))
            (Ghc.mkSpecForAllTys (as ++ tbs) $
               foldr (Ghc.mkFunctionType Ghc.ManyTy . Ghc.varType) t ys)

    -- The lifted function only lives in the logic. We give it the key of the
    -- local binder with a tag of its own, so the two are not confused.
    liftedUnique b = Ghc.mkUnique 'x' (Ghc.getKey (Ghc.varUnique b))

    -- Two local functions of the same name get different lifted names.
    freshName p used occ =
      let n0 = p ++ "$" ++ occ
          n = Mb.fromMaybe n0 $ L.find (not . (`S.member` used)) $
                n0 : [ n0 ++ show i | i <- [(1::Int)..] ]
       in (S.insert n used, n)

    isLocalVar v =
      Ghc.isId v && Ghc.isLocalId v && Ghc.isInternalName (Ghc.varName v)

-----------------------------------------------------------------------------------------------
--          Returns a list of elements, one per assume reflect                               --
-- Each element is made of:                                                                  --
-- * The variable name of the actual function                                                --
-- * The refined type of actual function, where the post-condition is strengthened with      --
--   ``VV == pretendedFn arg1 arg2 ...`                                                      --
-- * The assume reflect equation, linking the pretended and actual function:                 --
--   `actualFn arg1 arg 2 ... = pretendedFn arg1 arg2 ...`                                   --
makeAssumeReflectAxioms :: GhcSrc -> Bare.Env -> Bare.TycEnv -> GhcSpecSig -> Ms.BareSpec
                  -> Bare.Lookup [(Ghc.Var, LocSpecType, F.Equation)]
-----------------------------------------------------------------------------------------------
makeAssumeReflectAxioms src env tycEnv spSig spec = do
  -- Send an error message if we're redefining a reflection
  case findDuplicatePair val reflActSymbols <|> findDuplicateBetweenLists val refSymbols reflActSymbols of
    Just (x , y) -> Ex.throw $ mkError y $
                      "Duplicate reflection of " ++
                      show (lhNameToUnqualifiedSymbol <$> x) ++
                      " and " ++
                      show (lhNameToUnqualifiedSymbol <$> y)
    Nothing -> return $ turnIntoAxiom <$> Ms.asmReflectSigs spec
  where
    turnIntoAxiom (actual, pretended) = makeAssumeReflectAxiom spSig env embs (actual, pretended)
    refDefs                 = getReflectDefs src spSig spec env
    embs                    = Bare.tcEmbs       tycEnv
    refSymbols              =
      (\(x, _, v, _) -> F.atLoc x $ makeGHCLHName (Ghc.getName v) (F.symbol v)) <$> refDefs
    reflActSymbols          = fst <$> Ms.asmReflectSigs spec

-----------------------------------------------------------------------------------------------
-- Processes one `assume reflect` and returns its axiom element, as detailed in              --
-- `makeAssumeReflectAxioms`. Can also be used to compute the updated SpecType of            --
-- a type where we add the post-condition that actual and pretended are the same             --
makeAssumeReflectAxiom :: GhcSpecSig -> Bare.Env -> F.TCEmb Ghc.TyCon
                       -> (Located LHName, Located LHName) -- actual function and pretended function
                       -> (Ghc.Var, LocSpecType, F.Equation)
-----------------------------------------------------------------------------------------------
makeAssumeReflectAxiom sig env tce (actual, pretended) =
   -- The actual and pretended function must have the same type
  if pretendedTy == actualTy then
    (actualV, actual{val = aty at}, actualEq)
  else
    Ex.throw $ mkError actual $
      show qPretended ++ " and " ++ show qActual ++ " should have the same type. But " ++
      "types\n\n" ++ showType pretendedTy ++ "\n\n and\n\n" ++ showType actualTy  ++ "\n\ndo not match."
  where
    showType = Ghc.showPpr
      (unsafePerformIO $ Ghc.reflectGhc Ghc.getDynFlags $ gtleSession $ reTyLookupEnv env)

    at = val $ strengthenSpecWithMeasure sig env actualV pretended{val=qPretended}

    -- Get the Ghc.Var's of the actual and pretended function names
    actualV = case Bare.lookupGhcIdLHName env actual of
      Right x -> x
      Left _ -> panic (Just $ GM.fSrcSpan actual) "function to reflect not in scope"
    pretendedV = case Bare.lookupGhcIdLHName env pretended of
      Right x -> x
      Left _ -> panic (Just $ GM.fSrcSpan pretended) "function to reflect not in scope"
    -- Get the qualified name symbols for the actual and pretended functions
    lhNameToSymbol lx =
      F.symbol $
      Mb.fromMaybe (panic (Just $ GM.fSrcSpan lx) $ "expected a resolved Haskell name: " ++ show lx) $
      getLHGHCName $
      val lx
    qActual = lhNameToSymbol actual
    qPretended = lhNameToSymbol pretended
    -- Get the GHC type of the actual and pretended functions
    actualTy = Ghc.varType actualV
    pretendedTy = Ghc.varType pretendedV

    -- The return type of the function
    out   = rTypeSort tce $ ares at
    -- The arguments names and types, as given by `AxiomType`
    xArgs = fmap (rTypeSort tce) <$> aargs at

    -- Expression of the equation. It is just saying that the actual and pretended functions are the same
    -- when applied to the same arguments
    le    = foldl F.EApp (F.EVar qPretended) (F.EVar . fst <$> xArgs)

    actualEq = F.mkEquation qActual xArgs le out

strengthenSpecWithMeasure :: GhcSpecSig -> Bare.Env
                       -> Ghc.Var -- var owning the spec
                       -> LocSymbol     -- measure name
                       -> Located AxiomType
-----------------------------------------------------------------------------------------------
strengthenSpecWithMeasure sig env actualV qPretended =
    qPretended{ val = addSingletonApp allowTC (val qPretended) rt}
  where
    -- Get the GHC type of the actual and pretended functions
    actualTy = Ghc.varType actualV

    -- Compute the refined type of the actual function. See `makeAssumeType` for details
    sigs                    = gsTySigs sig ++ gsAsmSigs sig -- We also look into assumed signatures
    -- Try to get the specification of the actual function from the signatures
    mbT   = val <$> lookup actualV sigs
    -- Refines that spec. If the specification is not in the scope, just use the GHC type as a dummy spec
    -- to proceed with.
    rt    = fromRTypeRep .
            (\trep@RTypeRep{..} ->
                trep{ty_info = fmap (\i -> i{permitTC = Just allowTC}) ty_info}) .
            toRTypeRep $ Mb.fromMaybe (ofType actualTy) mbT
    allowTC = typeclass (getConfig env)

-- Gets the definitions of all the symbols that `BareSpec` wants to reflect.
--
-- Because we allow to name private variables here, not all symbols can easily
-- be turned into `Ghc.Var`. Essentially, `findVarDefType` can initially only
-- fetch the definitions of public variables. We use a fixpoint so that for each
-- newly retrieved definition, we get the list of variables used inside it and
-- record them in a HashMap so that in the next round, we might be able to get
-- more definitions (because once you have a variable, it's easy to get its
-- unfolding).
--
-- Iterates until no new definition is found. In which case, we fail
-- if there are still symbols left which we failed to find the source for.
getReflectDefs :: GhcSrc -> GhcSpecSig -> Ms.BareSpec -> Bare.Env
               -> [(LocSymbol, Maybe SpecType, Ghc.Var, Ghc.CoreExpr)]
getReflectDefs src sig spec env =
  searchInTransitiveClosure symsToResolve initialDefinedMap []
  where
    sigs                    = gsTySigs sig
    symsToResolve =
      map Left (S.toList (Ms.reflects spec)) ++
      map Right (S.toList (Ms.privateReflects spec))
    cbs = Ghc.flattenBinds $ _giCbs src
    initialDefinedMap          = M.empty

    -- First argument of the `searchInTransitiveClosure` function should always
    -- decrease.
    -- The second argument contains the Vars that appear free in the definitions
    -- of the symbols in the third argument.
    -- The third argument contains the symbols that have been resolved.
    --
    -- The set of symbols in the union of the first and third argument should
    -- remain constant in every recursive call. Moreover, both arguments are
    -- disjoint.
    --
    -- Base case: No symbols left to resolve - we're good
    searchInTransitiveClosure [] _ acc = acc
    -- Recursive case: there are some left.
    searchInTransitiveClosure toResolve fvMap acc = if null found
         then case newToResolve of
                -- No one newly found but no one left to process - we're good
                [] -> acc
                -- No one newly found but at least one symbol left - we throw
                -- an error
                x:_ -> Ex.throw . either mkError mkError x $
                  "Not found in scope nor in the amongst these variables: " ++
                    foldr (\x1 acc1 -> acc1 ++ " , " ++ show x1) "" newFvMap
         else searchInTransitiveClosure newToResolve newFvMap newAcc
      where
        -- Try to get the definitions of the symbols that are left (`toResolve`)
        resolvedSyms = findVarDefType cbs sigs env fvMap <$> toResolve
        -- Collect the newly found definitions
        found     = Mb.catMaybes resolvedSyms
        -- Add them to the accumulator
        newAcc    = acc ++ found
        -- Add any variable occurrence in them to `fvMap`
        newFvMap = foldl addFreeVarsToMap fvMap found
        -- Collect all the symbols that still failed to be resolved in this
        -- iteration
        newToResolve = [x | (x, Nothing) <- zip toResolve resolvedSyms]

    -- Collects the free variables in an expression and inserts them to the
    -- provided map between symbols and variables. Especially useful to collect
    -- private variables, since it's the only way to reach them (seeing them in
    -- other unfoldings)
    addFreeVarsToMap fvMap (_, _, _, expr) =
      let freeVarsSet = getAllFreeVars expr
          newVars =
            M.fromList [(Bare.varLocSym var, var) | var <- freeVarsSet]
      in M.union fvMap newVars

    getAllFreeVars = Ghc.exprSomeFreeVarsList (const True)

-- | Names for functions that need to be reflected
--
-- > Left nameInScope | Right qualifiedPrivateName
type ToReflectName = Either (Located LHName) LocSymbol

-- Finds the definition of a variable in the given Core binds, or in the
-- unfoldings of a Var. Used for reflection. Returns the same
-- `LHName` given as argument, the SpecType of this symbol, its corresponding
-- variable and definition (the `CoreExpr`).
--
-- Takes as arguments:
-- - The list of bindings, usually taken from the GhcSrc
-- - A map of signatures, used to retrieve the `SpecType`
-- - The current environment, that can be used to resolve symbols
-- - An extra map between symbols and variables for those symbols that are hard
--   to resolve, especially if they are private symbols from foreign
--   dependencies. This map will be used as a fallback if the default resolving
--   mechanism fails.
--
-- Returns `Nothing` iff the symbol could not be resolved. No error is thrown in
-- this case since this function is used by the fixpoint mechanism of
-- `getReflectDefs`. Which will collect all the symbols that could (not) yet be
-- resolved.
--
-- Errors can be raised whenever the symbol was found but the rest of the
-- process failed (no unfoldings available, lifted functions not exported,
-- etc.).
findVarDefType :: [(Ghc.Id, Ghc.CoreExpr)] -> [(Ghc.Var, LocSpecType)] -> Bare.Env
               -> M.HashMap LocSymbol Ghc.Var -> ToReflectName
               -> Maybe (LocSymbol, Maybe SpecType, Ghc.Var, Ghc.CoreExpr)
findVarDefType cbs sigs env _defs (Left x) =
  case L.find ((val x ==) . makeGHCLHNameFromId . fst) cbs of
  -- YL: probably ok even without checking typeclass flag since user cannot
  -- manually reflect internal names
  Just (v, e) ->
    Just (fmap getLHNameSymbol x, val <$> lookup v sigs, v, e)
  Nothing     -> do
    let ecall = panic (Just $ GM.fSrcSpan x) "function to reflect not found"
        var = either ecall id (Bare.lookupGhcIdLHName env x)
        info = Ghc.idInfo var
        unfolding = getExprFromUnfolding . Ghc.realUnfoldingInfo $ info
    case unfolding of
      Just e ->
        Just (fmap getLHNameSymbol x, val <$> lookup var sigs, var, e)
      _ ->
        Ex.throw $ mkError x $ unwords
          [ "Symbol exists but is not defined in the current file,"
          , "and no unfolding is available in the interface files"
          ]

findVarDefType _cbs sigs _env defs (Right x) = do
    var <- M.lookup x defs
    let info = Ghc.idInfo var
    let unfolding = getExprFromUnfolding . Ghc.realUnfoldingInfo $ info
    case unfolding of
      Just e ->
        Just (x, val <$> lookup var sigs, var, e)
      _ ->
        Ex.throw $ mkError x $ unwords
          [ "Symbol exists but is not defined in the current file,"
          , "and no unfolding is available in the interface files"
          ]

getExprFromUnfolding :: Ghc.Unfolding -> Maybe Ghc.CoreExpr
getExprFromUnfolding (Ghc.CoreUnfolding expr _ _ _ _) = Just expr
getExprFromUnfolding _ = Nothing

--------------------------------------------------------------------------------
makeAxiom :: Bare.Env -> Bare.TycEnv -> LogicMap
          -> (LocSymbol, Maybe SpecType, Ghc.Var, Ghc.CoreExpr)
          -> (Ghc.Var, LocSpecType, F.Equation)
--------------------------------------------------------------------------------
makeAxiom env tycEnv lmap (x, mbT, v, def)
            = (v, t, e)
  where
    (t, e)  = makeAssumeType (getConfig env) embs lmap dm x mbT v def
    embs    = Bare.tcEmbs       tycEnv
    dm      = Bare.tcDataConMap tycEnv

mkError :: PPrint a => Located a -> String -> Error
mkError x str = ErrHMeas (sourcePosSrcSpan $ loc x) (pprint $ val x) (PJ.text str)

-- This function is used to generate the fixpoint code for reflected functions
makeAssumeType
  :: Config
  -> F.TCEmb Ghc.TyCon -> LogicMap -> DataConMap -> LocSymbol -> Maybe SpecType
  -> Ghc.Var -> Ghc.CoreExpr
  -> (LocSpecType, F.Equation)
makeAssumeType cfg tce lmap dm sym mbT v def
  = ( sym {val = aty at `strengthenRes` F.subst su ref}
    , F.mkEquation
        symbolV
        (fmap (second $ F.sortSubst sortSub) xts)
        (F.sortSubstInExpr sortSub (F.subst su le))
        (F.sortSubst sortSub out)
    )
  where
    allowTC = typeclass cfg
    symbolV = F.symbol v
    rt    = fromRTypeRep .
            (\trep@RTypeRep{..} ->
                trep{ty_info = fmap (\i -> i{permitTC = Just allowTC}) ty_info}) .
            toRTypeRep $ Mb.fromMaybe (ofType τ) mbT
    τ     = Ghc.varType v
    at    = addSingletonApp allowTC symbolV rt
    out   = rTypeSort tce $ ares at
    xArgs = F.EVar . fst <$> aargs at
    _msg  = unwords [showpp sym, showpp mbT]
    le    = case typesOfNonEmbeddedDicts τ def of
              d : _ | not allowTC -> Ex.throw (nonEmbeddedDictErr d)
              _ -> case runToLogicWithBoolBinds bbs tce lmap dm cfg mkErr (coreToLogic def') of
                Right e -> e
                Left  e -> Ex.throw e
    ref        = F.Reft (F.vv_, F.PAtom F.Eq (F.EVar F.vv_) le)
    mkErr s    = ErrHMeas (sourcePosSrcSpan $ loc sym) (pprint $ val sym) (PJ.text s)
    nonEmbeddedDictErr d = ErrHMeas (sourcePosSrcSpan $ loc sym) (pprint $ val sym) (nonEmbeddedDictMsg d) :: Error
    bbs        = filter isBoolBind xs

    -- rTypeSortExp produces monomorphic sorts from polymorphic types.
    -- As an example, for
    -- id :: a -> a ... id x = x
    -- we got:
    -- define id (x : a#foobar) : a#foobar = { (x : a#foobar) }
    -- Using FObj instead of a real type variable (FVar i) This code solves the
    -- issue by creating a sort substitution that replaces those "fake" type variables
    -- with actual ones.
    -- define id (x : @-1) : a@-1 = { (x : a@-1) }
    (tyVars, _) = Ghc.splitForAllTyCoVars τ
    sortSub     = F.mkSortSubst $ zip (fmap F.symbol tyVars) (F.FVar <$> freeSort)
    -- We need sorts that aren't polluted by rank-n types, we can't just look at
    -- the term to determine statically what is the "maximum" sort bound ex:
    -- freeSort = [1 + (maximum $ -1 : F.sortAbs out : fmap (F.sortAbs . snd) xts) ..]
    -- as some variable may be bound to something of rank-n type.  In
    -- SortCheck.hs in fixpoint they just start at 42 for some reason.  I think
    -- Negative Debruijn indices (levels :^)) are safer
    freeSort    = [-1, -2 ..]

    normalizedExpr = normalizeCoreExpr allowTC def
    inScopeSubst =
      Ghc.emptySubst `Ghc.extendSubstInScopeSet` Ghc.exprFreeVars normalizedExpr
    (xs, def') =
      GM.notracePpr "grabBody" $
      grabBody allowTC inScopeSubst (Ghc.expandTypeSynonyms τ) normalizedExpr
    su         = F.mkSubst  $ zip (F.symbol     <$> xs) xArgs
                           ++ zip (simplesymbol <$> xs) xArgs
    xts        = [(F.symbol x, rTypeSortExp tce t) | (x, t) <- aargs at]

-- | @typesOfNonEmbeddedDicts t e@ gives the types of the dictionaries that the
-- definition @e@ of type @t@ uses, except for the ones of embedded classes
-- like 'Eq', 'Ord' and 'Num'.
--
-- A dictionary is used if it is passed as an argument, or if it is a
-- parameter in @t@ that @e@ doesn't bind, as in @r = k@, where GHC passes the
-- dictionary of @r@ to @k@ without a lambda.
--
-- The call stacks passed to 'error' are left out, since a call to 'error' is only
-- accepted if it is not reachable. This is not the case of 'undefined', and the
-- code that catches its exception can depend on the call stack. The local
-- bindings that are not used otherwise are left out too, as they might only
-- build the call stacks passed to 'error'.
typesOfNonEmbeddedDicts :: Ghc.Type -> Ghc.CoreExpr -> [Ghc.Type]
typesOfNonEmbeddedDicts t e =
  L.nubBy Ghc.eqType $ filter isNonEmbeddedDict $
    map Ghc.exprType (go e) ++ drop (dictLams e) (dictParams t)
  where
    dictLams (Ghc.Lam x b)
      | Ghc.isTyVar x = dictLams b
      | Ghc.isPredTy (Ghc.varType x) = 1 + dictLams b
    dictLams (Ghc.Tick _ b) = dictLams b
    dictLams _ = 0 :: Int

    go :: Ghc.CoreExpr -> [Ghc.CoreExpr]
    go (Ghc.App f a)
      | Ghc.Type _ <- a     = go f
      | Ghc.Coercion _ <- a = go f
      | isErrorCall f, Ghc.isPredTy (Ghc.exprType a) = go f
      | otherwise           = a : go f ++ go a
    go (Ghc.Lam _ b)        = go b
    go (Ghc.Let (Ghc.NonRec x e') body)
      | x `elem` [ y | Ghc.Var y <- used ] = go e' ++ used
      | otherwise = used
      where used = go body
    go (Ghc.Let b body)     = concatMap go (Ghc.rhssOfBind b) ++ go body
    go (Ghc.Case s _ _ alts) = go s ++ concatMap go (Ghc.rhssOfAlts alts)
    go (Ghc.Cast b _)       = go b
    go (Ghc.Tick _ b)       = go b
    go (Ghc.Var x)          = [Ghc.Var x]
    go _                    = []

    isErrorCall f = case fst (Ghc.collectArgs f) of
      Ghc.Var v -> F.symbol v == "GHC.Internal.Err.error"
      _         -> False

-- | The types of the dictionary parameters of a type, except for the ones of
-- embedded classes, as in @k :: C a => Maybe a -> Int@.
nonEmbeddedDictParams :: Ghc.Type -> [Ghc.Type]
nonEmbeddedDictParams = filter isNonEmbeddedDict . dictParams

dictParams :: Ghc.Type -> [Ghc.Type]
dictParams =
  takeWhile Ghc.isPredTy . map Ghc.irrelevantMult . fst . Ghc.splitFunTys . snd . Ghc.splitForAllTyCoVars

-- | Whether this is the type of a dictionary of a class that is not embedded.
--
-- Implicit parameters, like the one of 'HasCallStack', are included, since the
-- result of a function can depend on them. Equalities are not, since there is
-- no choice of evidence for them.
isNonEmbeddedDict :: Ghc.Type -> Bool
isNonEmbeddedDict ty = case classifyPredType ty of
  ClassPred cls _ -> not (isEqualityClass cls || isEmbeddedDictType ty)
  _               -> False

nonEmbeddedDictMsg :: Ghc.Type -> PJ.Doc
nonEmbeddedDictMsg d = PJ.vcat $
  PJ.text ("It uses the dictionary of `" ++ GM.showPpr d ++ "`, which cannot be used in the logic without --typeclass.")
  : [ PJ.text "Add {-@ LIQUID \"--typeclass\" @-} to reflect it." | not (isImplicitParam d) ]

-- | Implicit parameters are not supported in specifications, not even with
-- @--typeclass@.
isImplicitParam :: Ghc.Type -> Bool
isImplicitParam ty = case classifyPredType ty of
  ClassPred cls _ -> isIPClass cls
  _               -> False

rTypeSortExp :: F.TCEmb Ghc.TyCon -> SpecType -> F.Sort
rTypeSortExp tce = typeSort tce . Ghc.expandTypeSynonyms . toType False

grabBody :: Bool -- ^ typeclass enabled
         -> Ghc.Subst -- ^ in-scope set for capture-avoiding substitution
         -> Ghc.Type -> Ghc.CoreExpr -> ([Ghc.Var], Ghc.CoreExpr)
grabBody allowTC inScope (Ghc.ForAllTy _ ty) e
  = grabBody allowTC inScope ty e
grabBody allowTC@False inScope Ghc.FunTy{ Ghc.ft_arg = tx, Ghc.ft_res = t} e | Ghc.isClassPred tx
  = grabBody allowTC inScope t e
grabBody allowTC@True inScope Ghc.FunTy{ Ghc.ft_arg = tx, Ghc.ft_res = t} e | isEmbeddedDictType tx
  = grabBody allowTC inScope t e
grabBody allowTC inScope torig@Ghc.FunTy {} (Ghc.Let (Ghc.NonRec x e) body)
  = grabBody allowTC inScope torig (Ghc.substExpr (Ghc.extendIdSubst inScope x e) body)
grabBody allowTC inScope Ghc.FunTy{ Ghc.ft_res = t} (Ghc.Lam x e)
  = (x:xs, e')
   where (xs, e') = grabBody allowTC (Ghc.extendSubstInScope inScope x) t e
grabBody allowTC inScope t (Ghc.Tick _ e)
  = grabBody allowTC inScope t e
grabBody allowTC inScope ty@Ghc.FunTy{} e
  = (txs++xs, e')
   where (ts,tr)  = splitFun ty
         (xs, e') = grabBody allowTC inScope tr (foldl Ghc.App e (Ghc.Var <$> txs))
         txs      = [ stringVar ("ls" ++ show i) t |  (t,i) <- zip ts [(1::Int)..]]
grabBody _ _ _ e
  = ([], e)

splitFun :: Ghc.Type -> ([Ghc.Type], Ghc.Type)
splitFun = go []
  where go acc Ghc.FunTy{ Ghc.ft_arg = tx, Ghc.ft_res = t} = go (tx:acc) t
        go acc t                                           = (reverse acc, t)


isBoolBind :: Ghc.Var -> Bool
isBoolBind v = isBool (ty_res $ toRTypeRep ((ofType $ Ghc.varType v) :: RRType NoReft))

strengthenRes :: SpecType -> F.Reft -> SpecType
strengthenRes st rf = go st
  where
    go (RAllT a t r)   = RAllT a (go t) r
    go (RAllP p t)     = RAllP p $ go t
    go (RFun x i tx t r) = RFun x i tx (go t) r
    go t               =  t `strengthen` ofReft rf

data AxiomType = AT { aty :: SpecType, aargs :: [(F.Symbol, SpecType)], ares :: SpecType }
  deriving Show

-- | Specification for Haskell function
--
-- @addSingletonApp allowTC f (x:_ -> y: -> {v:_ | p}@ produces a type
-- @x:_ -> y:_ -> {v:_ | p && v = f x y}@
--
addSingletonApp :: Bool -> F.Symbol -> SpecType -> AxiomType
addSingletonApp allowTC s st = AT to (reverse xts) res
  where
    (to, (_,xts, Just res)) = runState (go st) (1,[], Nothing)
    go (RAllT a t r) = RAllT a <$> go t <*> return r
    go (RAllP p t) = RAllP p <$> go t
    go (RFun x i tx t r) | isErasable tx = (\t' -> RFun x i tx t' r) <$> go t
    go (RFun x ii tx t r) = do
      (i,bs,mres) <- get
      let x' = unDummy x i
      put (i+1, (x', tx):bs,mres)
      t' <- go t
      return $ RFun x' ii tx t' r
    go t = do
      (i,bs,_) <- get
      let ys = reverse $ map fst bs
      let t' = strengthen t (singletonApp s ys)
      put (i, bs, Just t')
      return t'
    isErasable = if allowTC then isEmbeddedClass else isClassType
unDummy :: F.Symbol -> Int -> F.Symbol
unDummy x i
  | x /= F.dummySymbol = x
  | otherwise          = F.symbol ("lq" ++ show i)

singletonApp :: F.Symbolic a => F.Symbol -> [a] -> UReft
singletonApp s ys = MkUReft r mempty
  where
    r             = F.exprReft (F.eApps (F.EVar s) (F.eVar <$> ys))
