{-# LANGUAGE ViewPatterns #-}

import           Control.Monad
import           Control.Monad.IO.Class (liftIO)
import           Data.List (find, isPrefixOf)
import           Data.Time (getCurrentTime)
import           Liquid.GHC.API
    ( ApiComment(ApiBlockComment)
    , Expr(..)
    , Alt(..)
    , AltCon(..)
    , LitNumType(..)
    , Literal(..)
    , apiCommentsParsedSource
    , InstDecl(ClsInstD)
    , hsGroupInstDecls
    , isNewtypeAxiomRule_maybe
    , occNameString
    , pAT_ERROR_ID
    , showPprQualified
    , splitDollarApp
    , tcg_rn_decls
    , untick
    )
import           Liquid.GHC.API.Extra (addNoInlinePragmasToBinds)
import           GHC.Hs (cid_binds)
import           Test.Tasty
import           Test.Tasty.HUnit
import           Test.Tasty.Runners.AntXML

import qualified GHC as GHC
import qualified GHC.Builtin.Names as GHC
import qualified GHC.Builtin.Types as GHC
import qualified GHC.Core as GHC
import qualified GHC.Core.Coercion as GHC
import           GHC.Core.TyCo.Rep (Coercion(AppCo, AxiomCo, SymCo, TransCo))
import qualified GHC.Data.EnumSet as EnumSet
import qualified GHC.Data.FastString as GHC
import qualified GHC.Data.StringBuffer as GHC
import qualified GHC.Driver.Main as GHC (hscDesugar)
import qualified GHC.Parser as Parser
import qualified GHC.Parser.Lexer as GHC
import qualified GHC.Types.Id as GHC
import qualified GHC.Types.Var as GHC
import qualified GHC.Types.Name as GHC
import qualified GHC.Types.SrcLoc as GHC
import qualified GHC.Unit.Module.ModGuts as GHC
import qualified GHC.Unit.Types as GHC
import qualified GHC.Utils.Error as GHC

import GHC.Paths (libdir)


main :: IO ()
main =
  defaultMainWithIngredients (antXMLRunner:defaultIngredients) testTree

testTree :: TestTree
testTree =
    testGroup "GHC API"
      [ testCase "apiComments" testApiComments
      , testCase "caseDesugaring" testCaseDesugaring
      , testCase "numericLiteralDesugaring" testNumLitDesugaring
      , testCase "dollarDesugaring" testDollarDesugaring
      , testCase "deadBindingPreservation" testDeadBindingPreservation
      , testCase "exportedBindingNotInlined" testExportedBindingNotInlined
      , testCase "derivingCheck" testDerivingCheck
      , testCase "newtypeUnwrapDesugaring" testNewtypeUnwrapDesugaring
      , testCase "newtypeWrapDesugaring" testNewtypeWrapDesugaring
      , testCase "newtypeParamUnwrapDesugaring" testNewtypeParamUnwrapDesugaring
      , testCase "newtypeParamWrapDesugaring" testNewtypeParamWrapDesugaring
      , testCase "newtypeEtaReducedUnwrapDesugaring" testNewtypeEtaReducedUnwrapDesugaring
      , testCase "newtypeEtaReducedWrapDesugaring" testNewtypeEtaReducedWrapDesugaring
      , testCase "newtypeNestedDesugaring" testNewtypeNestedDesugaring
      , testCase "newtypePolyWrapDesugaring" testNewtypePolyWrapDesugaring
      , testCase "newtypePolyWrapBinderIsTypeVar" testNewtypePolyWrapBinderIsTypeVar
      , testCase "newtypeEtaReducedWrapSymAppOrder" testNewtypeEtaReducedWrapSymAppOrder
      , testCase "newtypePolyArgWrapIsNotForAllCo" testNewtypePolyArgWrapIsNotForAllCo
      , testCase "newtypeMonoWrapIsNotForAllCo" testNewtypeMonoWrapIsNotForAllCo
      ]

-- Tests that Liquid.GHC.API.Extra.apiComments can retrieve the comments in
-- the right order from an AST
testApiComments :: IO ()
testApiComments = do
    let str = unlines
          [ "{-@ LIQUID \"--ple\" @-}"
          , "module A where"
          , "import B"
          , ""
          , "{-@ i :: { v:Int | v>=0 } @-}"
          , "i :: Int"
          , "i = 4"
          , ""
          , "{-@ infixr ++ @-}"
          , ""
          , "{-@ abs :: Int -> { v:Int | v >= 0 } @-}"
          , "abs :: Int -> Int"
          , "abs x = z"
          , "  where"
          , "    {-@ { v: Int | z >= 0 } @-}"
          , "    z = if x < 0 then -x else x"
          ]
    lhsMod <- parseMod str "A.hs"
    let comments = map GHC.unLoc (apiCommentsParsedSource lhsMod)
        expected = map ApiBlockComment
          [ "{-@ LIQUID \"--ple\" @-}"
          , "{-@ i :: { v:Int | v>=0 } @-}"
          , "{-@ infixr ++ @-}"
          , "{-@ abs :: Int -> { v:Int | v >= 0 } @-}"
          , "{-@ { v: Int | z >= 0 } @-}"
          ]
    when (expected /= comments) $
      fail $ unlines $ "Unexpected comments:" : map show comments
  where
    parseMod str filepath = do
      let location = GHC.mkRealSrcLoc (GHC.mkFastString filepath) 1 1
          buffer = GHC.stringToStringBuffer str
          popts = GHC.mkParserOpts EnumSet.empty GHC.emptyDiagOpts False True True True
          parseState = GHC.initParserState popts buffer location
      case GHC.unP Parser.parseModule parseState of
        GHC.POk _ result -> return result
        _ -> fail "Unexpected parser error"

-- | Tests that case expressions desugar as Liquid Haskell expects.
testCaseDesugaring :: IO ()
testCaseDesugaring = do
    let inputSource = unlines
          [ "module CaseDesugaring where"
          , "f :: Bool -> ()"
          , "f x = case x of"
          , "        True -> ()"
          ]

        -- Expected desugaring:
        --
        -- CaseDesugaring.f
        --      = \ (x :: GHC.Types.Bool) ->
        --          case x of {
        --            __DEFAULT ->
        --              case Control.Exception.Base.patError ...
        --              of {
        --              };
        --            GHC.Types.True -> GHC.Tuple.()
        --          }
        --
        isExpectedDesugaring p = case findExpr "f" p of
          Just e0
            | Lam x (untick -> Case (Var x') _ _ [alt0, _alt1]) <- e0
            , x == x'
            , Alt DEFAULT [] e1 <- alt0
            , Case e2 _ _ [] <- e1
            , (Var e3,_) <- GHC.collectArgs e2
            -> e3 == pAT_ERROR_ID
          _ -> False

    coreProgram <- compileToCore "CaseDesugaring" inputSource
    unless (isExpectedDesugaring coreProgram) $
      fail $ unlines $
        "Unexpected desugaring:" : map showPprQualified coreProgram

-- | Tests that numeric literal expressions desugar as Liquid Haskell expects.
--
-- https://github.com/ucsd-progsys/liquidhaskell/issues/2237
testNumLitDesugaring :: IO ()
testNumLitDesugaring = do
    let inputSource = unlines
          [ "module NumLitDesugaring where"
          , "f :: Num a => a"
          , "f = 1"
          ]

        -- Expected desugaring:
        --
        -- NumLitDesugaring.f
        --      = \@a dict -> fromInteger @a dict (GHC.Num.Integer.IS 1#)
        --
        isExpectedDesugaring p = case findExpr "f" p of
          Just e0
            | Lam _a (Lam _dict (untick . dropLets -> App fromIntegerApp (App (Var vIS) lit))) <- e0
            , App (App (Var vFromInteger) _aty) _numDict <- fromIntegerApp
            , GHC.idName vFromInteger  == GHC.fromIntegerName
            , GHC.nameStableString (GHC.idName vIS) == GHC.nameStableString GHC.integerISDataConName
            , Lit (LitNumber LitNumInt 1) <- lit
            -> True
          _ -> False

    coreProgram <- compileToCore "NumLitDesugaring" inputSource
    unless (isExpectedDesugaring coreProgram) $
      fail $ unlines $
        "Unexpected desugaring:" : map showPprQualified coreProgram

dropLets :: GHC.CoreExpr -> GHC.CoreExpr
dropLets (Let _ e) = dropLets e
dropLets e         = e

-- | Tests that dollar sign desugars as Liquid Haskell expects.
testDollarDesugaring :: IO ()
testDollarDesugaring = do
    let inputSource = unlines
          [ "module DollarDesugaring where"
          , "f :: ()"
          , "f = (\\_ -> ()) $ 'a'"
          ]

        isExpectedDesugaring p = case findExpr "f" p of
          Just e0
            | Just (Lam _ _, App _ (Lit (LitChar 'a'))) <- splitDollarApp e0
            -> True
          _ -> False

    coreProgram <- compileToCore "DollarDesugaring" inputSource
    unless (isExpectedDesugaring coreProgram) $
      fail $ unlines $
        "Unexpected desugaring:" : map showPprQualified coreProgram

-- | Find the Core expression bound to the given name.
findExpr :: String -> GHC.CoreProgram -> Maybe GHC.CoreExpr
findExpr _ [] =
  Nothing
findExpr name (p:ps) = case p of
  GHC.NonRec b e
    | occNameString (GHC.occName b) == name
    -> Just e
  GHC.Rec binds
    | Just (_, e) <- find (\(b, _e) -> occNameString (GHC.occName b) == name) binds
    -> Just e
  _ -> findExpr name ps


compileToCore :: String -> String -> IO [GHC.CoreBind]
compileToCore modName inputSource = do
    GHC.runGhc (Just libdir) $ do
      (_, tcMod) <- typecheckSourceCode modName inputSource
      dsMod <- GHC.desugarModule tcMod
      return $ GHC.mg_binds $ GHC.dm_core_module dsMod

typecheckSourceCode
  :: GHC.GhcMonad m => String -> String -> m (GHC.ModSummary, GHC.TypecheckedModule)
typecheckSourceCode modName inputSource = do
    now <- liftIO getCurrentTime
    df1 <- GHC.getSessionDynFlags
    GHC.setSessionDynFlags $ df1 { GHC.backend = GHC.interpreterBackend }
    let target = GHC.Target
               { GHC.targetId           = GHC.TargetFile (modName ++ ".hs") Nothing
               , GHC.targetUnitId       = GHC.homeUnitId_ df1
               , GHC.targetAllowObjCode = False
               , GHC.targetContents     = Just (GHC.stringToStringBuffer inputSource, now)
               }
    GHC.setTargets [target]
    void $ GHC.depanal [] False

    ms <- GHC.getModSummary
            (GHC.mkModule GHC.mainUnit (GHC.mkModuleName modName))
    tm <- GHC.parseModule ms >>= GHC.typecheckModule
    return (ms, tm)

-- | Like 'compileToCore' but applies 'addNoInlinePragmasToBinds' before
-- desugaring, simulating what LH's plugin does to preserve bindings that
-- would otherwise be inlined away.
compileToCoreWithLH :: String -> String -> IO [GHC.CoreBind]
compileToCoreWithLH modName inputSource = do
    GHC.runGhc (Just libdir) $ do
      (ms, tcMod) <- typecheckSourceCode modName inputSource
      let (tcg, _) = GHC.tm_internals_ tcMod
          tcg' = addNoInlinePragmasToBinds tcg
      hsc_env <- GHC.getSession
      guts <- liftIO $ GHC.hscDesugar hsc_env ms tcg'
      return $ GHC.mg_binds guts

-- | Tests that dead bindings (unused where-clause bindings) are preserved
-- when 'addNoInlinePragmasToBinds' marks Ids as exported.
testDeadBindingPreservation :: IO ()
testDeadBindingPreservation = do
    let inputSource = unlines
          [ "module DeadBindingPreservation where"
          , "f :: Int -> ()"
          , "f x = ()"
          , "  where"
          , "    z = x + 1"
          ]

        -- The dead binding 'z' should still appear in the Core output.
        hasDeadBinding p = case findExpr "f" p of
          Just e -> hasLetNamed "z" e
          _      -> False

    coreProgram <- compileToCoreWithLH "DeadBindingPreservation" inputSource
    unless (hasDeadBinding coreProgram) $
      fail $ unlines $
        "Dead binding 'z' was eliminated:" : map showPprQualified coreProgram

-- | Tests that a binding marked as exported is not inlined even when it
-- occurs exactly once (i.e. it would normally be inlined by the simple
-- optimizer).
testExportedBindingNotInlined :: IO ()
testExportedBindingNotInlined = do
    let inputSource = unlines
          [ "module ExportedBindingNotInlined where"
          , "f :: Int -> Int"
          , "f x = z"
          , "  where"
          , "    z = x + 1"
          ]

        -- The binding 'z' is used exactly once. Without the exported
        -- marking, the simple optimizer would inline it. With it,
        -- 'z' should still appear as a let-binding.
        hasBinding p = case findExpr "f" p of
          Just e -> hasLetNamed "z" e
          _      -> False

    coreProgram <- compileToCoreWithLH "ExportedBindingNotInlined" inputSource
    unless (hasBinding coreProgram) $
      fail $ unlines $
        "Binding 'z' was inlined:" : map showPprQualified coreProgram

-- | Check if an expression contains a let-binding with the given name.
hasLetNamed :: String -> GHC.CoreExpr -> Bool
hasLetNamed name = go
  where
    go (Let (GHC.NonRec b _) body) =
      occNameString (GHC.occName b) == name || go body
    go (Let (GHC.Rec pairs) body) =
      any (\(b, _) -> occNameString (GHC.occName b) == name) pairs || go body
    go (Lam _ e) = go e
    go (App e1 e2) = go e1 || go e2
    go (GHC.Case _ _ _ alts) = any (\(Alt _ _ rhs) -> go rhs) alts
    go (GHC.Cast e _) = go e
    go (GHC.Tick _ e) = go e
    go _ = False

-- | Tests that the SrcSpans of methods in a class instance contain the
-- SrcSpans of the corresponding core bindings, and that the instance
-- declaration SrcSpan contains the method SrcSpans.
--
-- The instance has two methods: 'method1' (two equations) and 'method2'
-- (one equation), so the test exercises multi-equation method spans too.
testDerivingCheck :: IO ()
testDerivingCheck = do
    let inputSource = unlines
          [ "module InstMethods where"
          , "class MyClass a where"
          , "  method1 :: a -> a -> a"
          , "  method2 :: a -> Bool"
          , ""
          , "instance MyClass Int where"
          , "  method1 0 y = y"
          , "  method1 x y = x + y"
          , "  method2 x = x > 0"
          ]

    (instSpan, methodBindings, coreProgram) <-
      GHC.runGhc (Just libdir) $ do
        (_, tcMod) <- typecheckSourceCode "InstMethods" inputSource
        let (tcg, _) = GHC.tm_internals_ tcMod
        (iSpan, mBinds) <- liftIO $ case tcg_rn_decls tcg of
          Nothing  -> fail "No renamed declarations found"
          Just grp ->
            case [ ( GHC.getLocA d
                   , cid_binds inst
                   )
                 | d <- hsGroupInstDecls grp
                 , ClsInstD _ inst <- [GHC.unLoc d]
                 ] of
              [(is, bs)] -> return (is, bs)
              other      ->
                fail $ "Expected exactly one instance, got " ++ show (length other)
        dsMod <- GHC.desugarModule tcMod
        let core = GHC.mg_binds $ GHC.dm_core_module dsMod
        return (iSpan, mBinds, core)

    -- Check that the instance declaration span contains all method spans.
    forM_ methodBindings $ \mb -> do
      let ms = GHC.getLocA mb
      unless (ms `GHC.isSubspanOf` instSpan) $
        fail $ "Method span " ++ show ms ++
               " is not a subspan of instance span " ++ show instSpan

    -- Build a mapping from method names to their spans.
    let methodNameToSpans :: [(String, GHC.SrcSpan)]
        methodNameToSpans =
          [ (occNameString (GHC.occName mn), GHC.getLocA mb)
          | mb <- methodBindings
          , let bindLoc = GHC.unLoc mb
                mn = case bindLoc of
                  GHC.FunBind {GHC.fun_id = fid} -> GHC.unLoc fid
                  _ -> error "Unexpected bind type in instance"
          ]

    -- Check that each instance method core binder's span is contained in
    -- the corresponding method span. Instance method core binders have
    -- names starting with "$c" (e.g. "$cmethod1").
    let coreBinders       = concatMap collectBinders coreProgram
        instMethodBinders =
          filter (isPrefixOf "$c" . occNameString . GHC.occName) coreBinders
    when (null instMethodBinders) $
      fail "No instance method core binders found (expected names starting with $c)"
    forM_ instMethodBinders $ \v -> do
      let coreSpan = GHC.getSrcSpan v
          coreBinderName = occNameString (GHC.occName v)
          methodName = drop 2 coreBinderName  -- Remove "$c" prefix
      case lookup methodName methodNameToSpans of
        Nothing ->
          fail $ "Core binder " ++ coreBinderName ++ " does not correspond to any method"
        Just methodSpan ->
          unless (coreSpan `GHC.isSubspanOf` methodSpan) $
            fail $ "Core binder " ++ coreBinderName ++
                   " with span " ++ show coreSpan ++
                   " is not a subspan of method span " ++ show methodSpan
  where
    collectBinders :: GHC.CoreBind -> [GHC.Id]
    collectBinders (GHC.NonRec b _) = [b]
    collectBinders (GHC.Rec pairs)  = map fst pairs

-- | The newtype whose axiom the coercion is, ignoring 'AppCo' applications
-- (GHC eta-reduces the axioms of newtypes with parameters), together with
-- the number of such applications.
newtypeCoercion :: Coercion -> Maybe (String, Int)
newtypeCoercion co = case co of
    AxiomCo ca _
      | Just (tc, _) <- isNewtypeAxiomRule_maybe ca
      -> Just (occNameString (GHC.getOccName tc), 0)
    AppCo co' _ -> fmap (fmap (+1)) (newtypeCoercion co')
    _ -> Nothing

-- | Matches @e |> co@ where @co@ unwraps a newtype.
unwrapCast :: GHC.CoreExpr -> Maybe (GHC.CoreExpr, (String, Int))
unwrapCast (untick -> GHC.Cast e co) = (,) e <$> newtypeCoercion co
unwrapCast _ = Nothing

-- | Matches @e |> Sym co@ where @co@ unwraps a newtype. When the axiom is
-- applied to type arguments, GHC may place the 'SymCo' either around or
-- inside the 'AppCo'.
wrapCast :: GHC.CoreExpr -> Maybe (GHC.CoreExpr, (String, Int))
wrapCast (untick -> GHC.Cast e co) = (,) e <$> go co
  where
    go (SymCo co') = newtypeCoercion co'
    go (AppCo co' _) = fmap (fmap (+1)) (go co')
    go _ = Nothing
wrapCast _ = Nothing

-- | Checks that the binding @name@ of the given source is a lambda whose body
-- is a cast of the lambda-bound variable, as recognized by @matchCast@, with
-- the expected newtype name and number of 'AppCo' applications.
checkNewtypeCast
  :: (GHC.CoreExpr -> Maybe (GHC.CoreExpr, (String, Int)))
  -> (String, Int) -> String -> String -> [String] -> IO ()
checkNewtypeCast matchCast expected modName name body = do
    let inputSource = unlines $ ("module " ++ modName ++ " where") : body
        isExpectedDesugaring p = case findExpr name p of
          Just (Lam x (matchCast -> Just (Var x', nt))) -> x == x' && nt == expected
          _ -> False
    coreProgram <- compileToCore modName inputSource
    unless (isExpectedDesugaring coreProgram) $
      fail $ unlines $
        "Unexpected desugaring:" : map showPprQualified coreProgram

-- | Unwrapping a newtype desugars to a cast with the axiom of the newtype,
-- without a case expression.
--
-- f = \ (ds :: N) -> ds |> N:R:N
testNewtypeUnwrapDesugaring :: IO ()
testNewtypeUnwrapDesugaring =
    checkNewtypeCast unwrapCast ("N", 0) "NewtypeUnwrapDesugaring" "f"
      [ "newtype N = N Int"
      , "f :: N -> Int"
      , "f (N x) = x"
      ]

-- | Wrapping a newtype desugars to a cast with the symmetric axiom.
--
-- g = \ (x :: Int) -> x |> Sym N:R:N
testNewtypeWrapDesugaring :: IO ()
testNewtypeWrapDesugaring =
    checkNewtypeCast wrapCast ("N", 0) "NewtypeWrapDesugaring" "g"
      [ "newtype N = N Int"
      , "g :: Int -> N"
      , "g x = N x"
      ]

-- | Unwrapping a newtype whose field is its type parameter produces a plain
-- axiom cast. The axiom is not eta-reduced, so no 'AppCo' is expected.
--
-- use = \ (ds :: Approved Int) -> ds |> N:Approved[0] <Int>_N
testNewtypeParamUnwrapDesugaring :: IO ()
testNewtypeParamUnwrapDesugaring =
    checkNewtypeCast unwrapCast ("Approved", 0) "NewtypeParamUnwrapDesugaring" "use"
      [ "newtype Approved a = Approved a"
      , "use :: Approved Int -> Int"
      , "use (Approved n) = n"
      ]

-- | Wrapping a newtype whose field is its type parameter.
--
-- approve = \ (n :: Int) -> n |> Sym (N:Approved[0] <Int>_N)
testNewtypeParamWrapDesugaring :: IO ()
testNewtypeParamWrapDesugaring =
    checkNewtypeCast wrapCast ("Approved", 0) "NewtypeParamWrapDesugaring" "approve"
      [ "newtype Approved a = Approved a"
      , "approve :: Int -> Approved Int"
      , "approve n = Approved n"
      ]

-- | GHC eta-reduces the axiom of a newtype when possible, and applies it to
-- the remaining type arguments with 'AppCo'.
--
-- useMany = \ (ds :: Many Int) -> ds |> (N:Many[0] <>_N) <Int>_N
testNewtypeEtaReducedUnwrapDesugaring :: IO ()
testNewtypeEtaReducedUnwrapDesugaring =
    checkNewtypeCast unwrapCast ("Many", 1) "NewtypeEtaReducedUnwrapDesugaring" "useMany"
      [ "newtype Many a = Many [a]"
      , "useMany :: Many Int -> [Int]"
      , "useMany (Many xs) = xs"
      ]

-- | Wrapping a newtype with an eta-reduced axiom.
--
-- mkMany = \ (xs :: [Int]) -> xs |> Sym ((N:Many[0] <>_N) <Int>_N)
testNewtypeEtaReducedWrapDesugaring :: IO ()
testNewtypeEtaReducedWrapDesugaring =
    checkNewtypeCast wrapCast ("Many", 1) "NewtypeEtaReducedWrapDesugaring" "mkMany"
      [ "newtype Many a = Many [a]"
      , "mkMany :: [Int] -> Many Int"
      , "mkMany xs = Many xs"
      ]

-- | Compiles the source and returns the coercion of the cast that is the
-- body of the binding @name@, failing with the Core dump otherwise.
castCoercionOf :: String -> String -> [String] -> IO Coercion
castCoercionOf modName name body = do
    coreProgram <- compileToCore modName $
      unlines $ ("module " ++ modName ++ " where") : body
    case stripTyLams <$> findExpr name coreProgram of
      Just (untick -> GHC.Cast _ co) -> return co
      _ -> fail $ unlines $
        "Unexpected desugaring:" : map showPprQualified coreProgram
  where
    stripTyLams (Lam b e) | GHC.isTyVar b = stripTyLams e
    stripTyLams e = e

failWithCoercion :: String -> Coercion -> IO a
failWithCoercion msg co = fail $ msg ++ ": " ++ showPprQualified co

polyNewtypeSource :: [String]
polyNewtypeSource =
    [ "newtype NT a = NT [a]"
    , "empty :: NT a"
    , "empty = NT []"
    , "emptyInt :: NT Int"
    , "emptyInt = NT []"
    , "two :: NT Int"
    , "two = NT [1, 2]"
    , "emptyLists :: NT [a]"
    , "emptyLists = NT [[]]"
    ]

-- | A polymorphic value of a newtype is wrapped all at once, with a cast
-- whose coercion quantifies over the type variable and wraps the newtype.
--
-- empty = [] |> (forall a. Sym (N:NT <a>_N))
testNewtypePolyWrapDesugaring :: IO ()
testNewtypePolyWrapDesugaring = do
    co <- castCoercionOf "NewtypePolyWrapDesugaring" "empty" polyNewtypeSource
    case GHC.splitForAllCo_ty_maybe co of
      Just (_, _, _, _, co')
        | Just ("NT", _) <- wrapCoercion co' -> return ()
      _ -> failWithCoercion "Unexpected coercion" co

-- | The type variable bound by the quantified coercion of a polymorphic
-- wrap is a type variable of the same kind as the newtype parameter.
testNewtypePolyWrapBinderIsTypeVar :: IO ()
testNewtypePolyWrapBinderIsTypeVar = do
    co <- castCoercionOf "NewtypePolyWrapBinder" "empty" polyNewtypeSource
    case GHC.splitForAllCo_ty_maybe co of
      Just (a, _, _, k_co, _)
        | not (GHC.isCoVar a)
        , GHC.isReflCo k_co
        -> return ()
      _ -> failWithCoercion "Unexpected quantified coercion" co

-- | A monomorphic wrap of a newtype whose axiom is eta-reduced applies the
-- symmetric axiom to the type arguments: the 'SymCo' is below the 'AppCo'.
--
-- emptyInt = [] |> (Sym N:NT <>_N) <Int>_N
testNewtypeEtaReducedWrapSymAppOrder :: IO ()
testNewtypeEtaReducedWrapSymAppOrder = do
    co <- castCoercionOf "NewtypeEtaReducedWrapOrder" "emptyInt" polyNewtypeSource
    case co of
      AppCo (SymCo (AxiomCo _ _)) _
        | Just ("NT", 1) <- wrapCoercion co -> return ()
      _ -> failWithCoercion "Unexpected coercion" co

-- | A wrap of a value that is polymorphic in the type argument of the
-- newtype, but not wrapped all at once, is not a quantified coercion.
testNewtypePolyArgWrapIsNotForAllCo :: IO ()
testNewtypePolyArgWrapIsNotForAllCo = do
    co <- castCoercionOf "NewtypePolyArgWrap" "emptyLists" polyNewtypeSource
    case (GHC.splitForAllCo_ty_maybe co, wrapCoercion co) of
      (Nothing, Just ("NT", _)) -> return ()
      _ -> failWithCoercion "Unexpected coercion" co

-- | Monomorphic wraps are not quantified coercions.
testNewtypeMonoWrapIsNotForAllCo :: IO ()
testNewtypeMonoWrapIsNotForAllCo = forM_ ["two", "emptyInt"] $ \name -> do
    co <- castCoercionOf "NewtypeMonoWrap" name polyNewtypeSource
    case GHC.splitForAllCo_ty_maybe co of
      Nothing -> return ()
      Just _ -> failWithCoercion ("Unexpected quantified coercion in " ++ name) co

-- | The newtype wrapped by a coercion, with the number of 'AppCo'
-- applications. The 'SymCo' may be above or below the 'AppCo's.
wrapCoercion :: Coercion -> Maybe (String, Int)
wrapCoercion co = case co of
    SymCo co' -> newtypeCoercion co'
    AppCo co' _ -> fmap (fmap (+1)) (wrapCoercion co')
    _ -> Nothing

-- | Tests how unwrapping nested newtypes desugars.
testNewtypeNestedDesugaring :: IO ()
testNewtypeNestedDesugaring = do
    let inputSource = unlines
          [ "module NewtypeNestedDesugaring where"
          , "newtype B = B Int"
          , "newtype A = A B"
          , "f :: A -> Int"
          , "f (A (B x)) = x"
          ]

        -- Expected desugaring: a single cast with the composition of the
        -- axioms of both newtypes.
        --
        -- f = \ (ds :: A) -> ds |> (N:A ; N:B)
        --
        isExpectedDesugaring p = case findExpr "f" p of
          Just f
            | Lam x (untick -> GHC.Cast (Var x') (TransCo co1 co2)) <- f
            , Just ("A", 0) <- newtypeCoercion co1
            , Just ("B", 0) <- newtypeCoercion co2
            -> x == x'
          _ -> False

    coreProgram <- compileToCore "NewtypeNestedDesugaring" inputSource
    unless (isExpectedDesugaring coreProgram) $
      fail $ unlines $
        "Unexpected desugaring:" : map showPprQualified coreProgram
