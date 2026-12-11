{-# LANGUAGE FlexibleContexts          #-}
{-# LANGUAGE FlexibleInstances         #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE UndecidableInstances      #-}
{-# LANGUAGE DeriveGeneric             #-}
{-# LANGUAGE OverloadedStrings         #-}
{-# LANGUAGE ScopedTypeVariables       #-}

module Language.Haskell.Liquid.Parse.Expr (
    ParserV, ParseableV (..)
  , bindP, block, colon, condIdR, dot, explicitCommaBlock, exprP, fTyConP
  , freshIntP, funAppP, indentedLine, initPState, isNotReserved, isSmall
  , lexeme, locInfixSymbolP, locLexeme, locLowerIdP, locNatural, locReserved
  , locStringLiteral, locSymbolP, locUpperIdP, located, lowerIdP, parens
  , popLayout, predP, qualifierP, refaP
  , reserved, semi, setLayout, sortP, spaces, sym, symbolP, upperIdP
  , reservedOp, brackets, angles, braces, comma, dcolon, PStateV (..), Assoc (..), LayoutStack (..), Fixity (..), addOperatorP
  ) where

import           Control.Monad (unless, void)
import           Control.Monad.Combinators.Expr
import qualified Data.IntMap.Strict          as IM
import qualified Data.HashMap.Strict         as M
import qualified Data.HashSet                as S
import qualified Data.List                   as List
import qualified Data.Text                   as T
import           Data.Maybe                  (fromMaybe)
import           Data.Void
import           Text.Megaparsec             hiding (State, ParseError)
import           Text.Megaparsec.Char
import qualified Text.Megaparsec.Char.Lexer  as L

import qualified Data.Char                   as Char
import           Language.Fixpoint.Types hiding    (mapSort, fi, GInfo(..))

import Control.Monad.State

-- import Debug.Trace

-- Note [Parser monad]
--
-- For reference,
--
-- in *parsec*, the base monad transformer is
--
-- ParsecT s u m a
--
-- where
--
--   s   is the input stream type
--   u   is the user state type
--   m   is the underlying monad
--   a   is the return type
--
-- whereas in *megaparsec*, the base monad transformer is
--
-- ParsecT e s m a
--
-- where
--
--   e   is the custom data component for errors
--   s   is the input stream type
--   m   is the underlying monad
--   a   is the return type
--
-- The Liquid Haskell parser tracks state in 'PState', primarily
-- for operator fixities.
--
-- The old Liquid Haskell parser did not use parsec's "user state"
-- functionality for 'PState', but instead wrapped a state monad
-- in a parsec monad. We do the same thing for megaparsec.
--
-- However, user state was still used for an additional 'Integer'
-- as a unique supply. We incorporate this in the 'PState'.
--
-- Furthermore, we have to decide whether the state in the parser
-- should be "backtracking" or not. "Backtracking" state resets when
-- the parser backtracks, and thus only contains state modifications
-- performed by successful parses. On the other hand, non-backtracking
-- state would contain all modifications made during the parsing
-- process and allow us to observe unsuccessful attempts.
--
-- It turns out that:
--
-- - parsec's old built-in user state is backtracking
-- - using @StateT s (ParsecT ...)@ is backtracking
-- - using @ParsecT ... (StateT s ...)@ is non-backtracking
--
-- We want all our state to be backtracking.
--
-- Note that this is in deviation from what the old LH parser did,
-- but I think that was plainly wrong.

type ParserV v = StateT (PStateV v) (Parsec Void String)

-- | The parser state.
--
-- We keep track of the fixities of infix operators.
--
-- We also keep track of whether empty list and singleton lists
-- syntax is allowed (and how they are to be interpreted, if they
-- are).
--
-- We also keep track of an integer counter that can be used to
-- supply unique integers during the parsing process.
--
-- Finally, we keep track of the layout stack.
--
data PStateV v = PState { fixityTable :: OpTable v
                     , fixityOps   :: [Fixity v]
                      -- | An expression to use whenever an empty list is parsed (@[]@)
                      --
                      -- Receives the location of the empty list
                     , empList     :: Maybe (Located () -> ExprV v)
                      -- | An expression to use whenever a singleton list is parsed (@[e]@)
                      --
                      -- Receives the location of the singleton list and the inner expression
                     , singList    :: Maybe (Located () -> ExprV v -> ExprV v)
                     , supply      :: !Integer
                     , layoutStack :: LayoutStack
                     , numTyCons   :: !(S.HashSet Symbol)
                     , allowExists :: !Bool
                     }

-- | The layout stack tracks columns at which layout blocks
-- have started.
--
data LayoutStack =
    Empty -- ^ no layout info
  | Reset LayoutStack -- ^ in a block not using layout
  | At Pos LayoutStack -- ^ in a block at the given column
  | After Pos LayoutStack -- ^ past a block at the given column
  deriving Show

-- | Pop the topmost element from the stack.
popLayoutStack :: LayoutStack -> LayoutStack
popLayoutStack Empty       = error "unbalanced layout stack"
popLayoutStack (Reset s)   = s
popLayoutStack (At _ s)    = s
popLayoutStack (After _ s) = s

-- | Modify the layout stack using the given function.
modifyLayoutStack :: (LayoutStack -> LayoutStack) -> ParserV v ()
modifyLayoutStack f =
  modify (\ s -> s { layoutStack = f (layoutStack s) })

-- | Start a new layout block at the current indentation level.
setLayout :: ParserV v ()
setLayout = do
  i <- L.indentLevel
  -- traceShow ("setLayout", i) $ pure ()
  modifyLayoutStack (At i)

-- | Temporarily reset the layout information, because we enter
-- a block with explicit separators.
--
resetLayout :: ParserV v ()
resetLayout = do
  -- traceShow ("resetLayout") $ pure ()
  modifyLayoutStack Reset

-- | Remove the topmost element from the layout stack.
popLayout :: ParserV v ()
popLayout = do
  -- traceShow ("popLayout") $ pure ()
  modifyLayoutStack popLayoutStack

-- | Consumes all whitespace, including LH comments.
--
-- Should not be used directly, but primarily via 'lexeme'.
--
-- The only "valid" use case for spaces is in top-level parsing
-- function, to consume initial spaces.
--
spaces :: ParserV v ()
spaces =
  L.space
    space1
    lhLineComment
    lhBlockComment

-- | Verify that the current indentation level is in the given
-- relation to the provided reference level, otherwise fail.
--
-- This is a variant of 'indentGuard' provided by megaparsec,
-- only that it does not consume whitespace.
--
guardIndentLevel :: Ordering -> Pos -> ParserV v ()
guardIndentLevel ord ref = do
  actual <- L.indentLevel
  -- traceShow ("guardIndentLevel", actual, ord, ref) $ pure ()
  unless (compare actual ref == ord)
    (L.incorrectIndent ord ref actual)

-- | Checks the current indentation level with respect to the
-- current layout stack. May fail. Returns the parser to run
-- after the next token.
--
-- This function is intended to be used within a layout block
-- to check whether the next token is valid within the current
-- block.
--
guardLayout :: ParserV v (ParserV v ())
guardLayout = do
  stack <- gets layoutStack
  -- traceShow ("guardLayout", stack) $ pure ()
  case stack of
    At i s    -> guardIndentLevel EQ i *> pure (modifyLayoutStack (const (After i (At i s))))
      -- Note: above, we must really set the stack to 'After i (At i s)' explicitly.
      -- Otherwise, repeated calls to 'guardLayout' at the same column could push
      -- multiple 'After' entries on the stack.
    After i _ -> guardIndentLevel GT i *> pure (pure ())
    _         -> pure (pure ())

-- | Checks the current indentation level with respect to the
-- current layout stack. The current indentation level must
-- be strictly greater than the one of the surrounding block.
-- May fail.
--
-- This function is intended to be used before we establish
-- a new, nested, layout block, which should be indented further
-- than the surrounding blocks.
--
strictGuardLayout :: ParserV v ()
strictGuardLayout = do
  stack <- gets layoutStack
  -- traceShow ("strictGuardLayout", stack) $ pure ()
  case stack of
    At i _    -> guardIndentLevel GT i *> pure ()
    After i _ -> guardIndentLevel GT i *> pure ()
    _         -> pure ()


-- | Indentation-aware lexeme parser. Before parsing, establishes
-- whether we are in a position permitted by the layout stack.
-- After the token, consume whitespace and potentially change state.
--
lexeme' :: ParserV v () -> ParserV v a -> ParserV v a
lexeme' spacesP p = do
  after <- guardLayout
  p <* spacesP <* after

lexeme :: ParserV v a -> ParserV v a
lexeme = lexeme' spaces

-- | Indentation-aware located lexeme parser.
--
-- This is defined in such a way that it determines the actual source range
-- covered by the identifier. I.e., it consumes additional whitespace in the
-- end, but that is not part of the source range reported for the identifier.
--
locLexeme' :: ParserV v () -> ParserV v a -> ParserV v (Located a)
locLexeme' spacesP p = do
  after <- guardLayout
  l1 <- getSourcePos
  x <- p
  l2 <- getSourcePos
  spacesP <* after
  pure (Loc l1 l2 x)

locLexeme :: ParserV v a -> ParserV v (Located a)
locLexeme = locLexeme' spaces

-- | Make a parser location-aware.
--
-- This is at the cost of an imprecise span because we still
-- consume spaces in the end first.
--
located :: ParserV v a -> ParserV v (Located a)
located p = do
  l1 <- getSourcePos
  x <- p
  l2 <- getSourcePos
  pure (Loc l1 l2 x)

-- | Parse a block delimited by layout.
-- The block must be indented more than the surrounding blocks,
-- otherwise we return an empty list.
--
-- Assumes that the parser for items does not accept the empty string.
--
indentedBlock :: ParserV v a -> ParserV v [a]
indentedBlock p =
      strictGuardLayout *> setLayout *> many (p <* popLayout) <* popLayout
      -- We have to pop after every p, because the first successful
      -- token moves from 'At' to 'After'. We have to pop at the end,
      -- because we want to remove 'At'.
  <|> pure []
      -- We need to have a fallback with the empty list, because if the
      -- layout check fails, we still want to accept this as an empty block.

-- | Parse a single line that may be continued via layout.
indentedLine :: ParserV v a -> ParserV v a
indentedLine p =
  setLayout *> p <* popLayout <* popLayout
  -- We have to pop twice, because the first successful token
  -- moves from 'At' to 'After', so we have to remove both.

-- | Parse a block of items which can be delimited either via
-- layout or via explicit delimiters as specified.
--
-- Assumes that the parser for items does not accept the empty string.
--
indentedOrExplicitBlock :: ParserV v open -> ParserV v close -> ParserV v sep -> ParserV v a -> ParserV v [a]
indentedOrExplicitBlock open close sep p =
      explicitBlock open close sep p
  <|> (concat <$> indentedBlock (sepEndBy1 p sep))

-- | Parse a block of items that are delimited via explicit delimiters.
-- Layout is disabled/reset for the scope of this block.
--
explicitBlock :: ParserV v open -> ParserV v close -> ParserV v sep -> ParserV v a -> ParserV v [a]
explicitBlock open close sep p =
  resetLayout *> open *> sepEndBy p sep <* close <* popLayout

-- | Symbolic lexeme. Stands on its own.
sym :: String -> ParserV v String
sym x =
  lexeme (string x)

semi, comma, colon, dcolon, dot :: ParserV v String
semi   = sym ";"
comma  = sym ","
colon  = sym ":" -- Note: not a reserved symbol; use with care
dcolon = sym "::"<|> maybe empty sym (unicodeAlias "::") -- Note: not a reserved symbol; use with care
dot    = sym "." -- Note: not a reserved symbol; use with care

-- | Parses a block via layout or explicit braces and semicolons.
--
-- Assumes that the parser for items does not accept the empty string.
--
-- However, even in layouted mode, we are allowing semicolons to
-- separate block contents. We also allow semicolons at the beginning,
-- end, and multiple subsequent semicolons, so the resulting parser
-- provides the illusion of allowing empty items.
--
block :: ParserV v a -> ParserV v [a]
block =
  indentedOrExplicitBlock (sym "{" *> many semi) (sym "}") (some semi)

-- | Parses a block with explicit braces and commas as separator.
-- Used for record constructors in datatypes.
--
explicitCommaBlock :: ParserV v a -> ParserV v [a]
explicitCommaBlock =
  explicitBlock (sym "{") (sym "}") comma

--------------------------------------------------------------------

reservedNames :: S.HashSet String
reservedNames = S.fromList
  [ -- reserved words used in fixpoint
    "SAT"
  , "UNSAT"
  , "true"
  , "false"
  , "mod"
  , "data"
  , "Bexp"
  -- , "True"
  -- , "Int"
  , "import"
  , "if", "then", "else"
  , "func"
  , "autorewrite"
  , "rewrite"
  , "lit"

  -- reserved words used in liquid haskell
  , "forall"
  , "coerce"
  , "exists"
  , "module"
  , "spec"
  , "where"
  , "decrease"
  , "lazyvar"
  , "LIQUID"
  , "lazy"
  , "local"
  , "assert"
  , "assume"
  , "automatic-instances"
  , "autosize"
  , "axiomatize"
  , "bound"
  , "class"
  , "data"
  , "define"
  , "defineLocal"
  , "defined"
  , "embed"
  , "expression"
  , "import"
  , "include"
  , "infix"
  , "infixl"
  , "infixr"
  , "inline"
  , "instance"
  , "invariant"
  , "measure"
  , "newtype"
  , "predicate"
  , "qualif"
  , "reflect"
  , "type"
  , "using"
  , "with"
  , "in"
  ]

-- TODO: This is currently unused.
--
-- The only place where this is used in the original parsec code is in the
-- Text.Parsec.Token.operator parser.
--
_reservedOpNames :: [String]
_reservedOpNames =
  [ "+", "-", "*", "/", "\\", ":"
  , "<", ">", "<=", ">=", "=", "!=" , "/="
  , "mod", "and", "or"
  --, "is"
  , "&&", "||"
  , "~", "=>", "==>", "<=>"
  , "->"
  , ":="
  , "&", "^", "<<", ">>", "--"
  , "Bexp"
  , "'"
  , "_|_"
  , "|"
  , "<:"
  , "|-"
  , "::"
  , "."
  -- unicode aliases
  , "∷", "⇒", "→"
  ]

{-
lexer :: Monad m => Token.GenTokenParser String u m
lexer = Token.makeTokenParser languageDef
-}

-- | Consumes a line comment.
lhLineComment :: ParserV v ()
lhLineComment =
  L.skipLineComment "//"

-- | Consumes a block comment.
lhBlockComment :: ParserV v ()
lhBlockComment =
  L.skipBlockCommentNested "/*" "*/"

-- | Parser that consumes a single char within an identifier (not start of identifier).
identLetter :: ParserV v Char
identLetter =
  alphaNumChar <|> oneOf ("_" :: String)

-- | Parser that consumes a single char within an operator (not start of operator).
opLetter :: ParserV v Char
opLetter =
  oneOf (":!#$%&*+./<=>?@\\^|-~'" :: String)

-- | Parser that consumes the given reserved word.
--
-- The input token cannot be longer than the given name.
--
-- NOTE: we currently don't double-check that the reserved word is in the
-- list of reserved words.
--
reserved :: String -> ParserV v ()
reserved x =
  void $ lexeme (try (string x <* notFollowedBy identLetter))

locReserved :: String -> ParserV v (Located String)
locReserved x =
  locLexeme (try (string x <* notFollowedBy identLetter))

-- | Parser that consumes the given reserved operator.
--
-- The input token cannot be longer than the given name.
--
-- NOTE: we currently don't double-check that the reserved operator is in the
-- list of reserved operators.
--
reservedOp :: String -> ParserV v ()
reservedOp x = lexeme $ case unicodeAlias x of
  Nothing -> reservedOpSingle x
  Just y  -> reservedOpSingle x <|> reservedOpSingle y

reservedOpSingle :: String -> ParserV v ()
reservedOpSingle x = void $ try (string x <* notFollowedBy opLetter)

{-# INLINE unicodeAlias #-}
unicodeAlias :: String -> Maybe String
unicodeAlias "::" = Just "∷" -- U+2237
unicodeAlias "=>" = Just "⇒" -- U+21D2
unicodeAlias "->" = Just "→" -- U+2192
unicodeAlias _   = Nothing

-- | Parser that consumes the given symbol.
--
-- The difference with 'reservedOp' is that the given symbol is seen
-- as a token of its own, so the next character that follows does not
-- matter.
--
-- symbol :: String -> Parser String
-- symbol x =
--   L.symbol spaces (string x)

parens, brackets, angles, braces :: ParserV v a -> ParserV v a
parens   = between (sym "(") (sym ")")
brackets = between (sym "[") (sym "]")
braces   = between (sym "{") (sym "}")
angles   = between (sym "<") (sym ">")

-- | Parses a string literal as a lexeme. This is based on megaparsec's
-- 'charLiteral' parser, which claims to handle all the single-character
-- escapes defined by the Haskell grammar.
--
stringLiteral :: ParserV v String
stringLiteral =
  lexeme stringR <?> "string literal"

locStringLiteral :: ParserV v (Located String)
locStringLiteral =
  locLexeme stringR <?> "string literal"

stringR :: ParserV v String
stringR =
  char '\"' *> manyTill L.charLiteral (char '\"')

-- | Consumes a float literal lexeme.
double :: ParserV v Double
double = lexeme L.float <?> "float literal"

-- identifier :: Parser String
-- identifier = Token.identifier lexer

-- | Consumes a natural number literal lexeme, which can be
-- in decimal, octal and hexadecimal representation.
--
-- This does not parse negative integers. Unary minus is available
-- as an operator in the expression language.
--
natural :: ParserV v Integer
natural =
  lexeme naturalR <?> "nat literal"

locNatural :: ParserV v (Located Integer)
locNatural =
  locLexeme naturalR <?> "nat literal"

naturalR :: ParserV v Integer
naturalR =
      try (char '0' *> char' 'x') *> L.hexadecimal
  <|> try (char '0' *> char' 'o') *> L.octal
  <|> L.decimal

-- | Raw (non-whitespace) parser for an identifier adhering to certain conditions.
--
-- The arguments are as follows, in order:
--
-- * the parser for the initial character,
-- * a predicate indicating which subsequent characters are ok,
-- * a check for the entire identifier to be applied in the end,
-- * an error message to display if the final check fails.
--
condIdR :: ParserV v Char -> (Char -> Bool) -> (String -> Bool) -> String -> ParserV v Symbol
condIdR initial okChars condition msg = try $ do
  s <- (:) <$> initial <*> takeWhileP Nothing okChars
  if condition s
    then pure (symbol s)
    else fail (msg <> " " <> show s)

-- TODO: The use of the following parsers is unsystematic.

-- | Raw parser for an identifier starting with an uppercase letter.
--
-- See Note [symChars].
--
upperIdR :: ParserV v Symbol
upperIdR =
  condIdR upperChar (`S.member` symChars) (const True) "unexpected"

-- | Raw parser for an identifier starting with a lowercase letter.
--
-- See Note [symChars].
--
lowerIdR :: ParserV v Symbol
lowerIdR =
  condIdR (lowerChar <|> char '_') (`S.member` symChars) isNotReserved "unexpected reserved word"

-- | Raw parser for an identifier starting with any letter.
--
-- See Note [symChars].
--
symbolR :: ParserV v Symbol
symbolR =
  condIdR (letterChar <|> char '_') (`S.member` symChars) isNotReserved "unexpected reserved word"

isNotReserved :: String -> Bool
isNotReserved s = not (s `S.member` reservedNames)

-- | Predicate version to check if the characer is a valid initial
-- character for 'lowerIdR'.
--
-- TODO: What is this needed for?
--
isSmall :: Char -> Bool
isSmall c = Char.isLower c || c == '_'

-- Note [symChars].
--
-- The parser 'symChars' is very permissive. In particular, we allow
-- dots (for qualified names), and characters such as @$@ to be able
-- to refer to identifiers as they occur in e.g. GHC Core.

----------------------------------------------------------------
------------------------- Expressions --------------------------
----------------------------------------------------------------

-- | Lexeme version of 'upperIdR'.
--
upperIdP :: ParserV v Symbol
upperIdP  =
  lexeme upperIdR <?> "upperIdP"

-- | Lexeme version of 'lowerIdR'.
--
lowerIdP :: ParserV v Symbol
lowerIdP  =
  lexeme lowerIdR <?> "lowerIdP"

-- | Unconstrained identifier, lower- or uppercase.
--
-- Must not be a reserved word.
--
-- Lexeme version of 'symbolR'.
--
symbolP :: ParserV v Symbol
symbolP =
  lexeme symbolR <?> "identifier"

-- The following are located versions of the lexeme identifier parsers.

locSymbolP, locLowerIdP, locUpperIdP :: ParserV v LocSymbol
locLowerIdP = locLexeme lowerIdR
locUpperIdP = locLexeme upperIdR
locSymbolP  = locLexeme symbolR

-- | Parser for literal numeric constants: floats or integers without sign.
constantP :: ParserV v Constant
constantP =
     try (R <$> double)   -- float literal
 <|> I <$> natural        -- nat literal

-- | Parser for literal string contants.
symconstP :: ParserV v SymConst
symconstP = SL . T.pack <$> stringLiteral

-- | A class to parse symbols
--
-- liquid-fixpoint parses Symbol and LiquidHaskell instantiates this to
-- LocSymbol for more precise error messages. If liquid-fixpoint is adapted to
-- parse names as LocSymbol as well, this class can be eliminated.
class (Fixpoint v, Ord v) => ParseableV v where
  parseV :: ParserV v v
  mkSu :: [(Symbol, ExprV v)] -> KVarSubst Symbol v
  vFromString :: Located String -> v

instance ParseableV Symbol where
  parseV = symbolP
  mkSu = mkKVarSubst
  vFromString = symbol

-- | Parser for "atomic" expressions.
--
-- This parser is reused by Liquid Haskell.
--
expr0P :: ParseableV v => ParserV v (ExprV v)
expr0P =
        botP
    <|> try (reserved "not") *> fmap PNot appliableExprP -- built-in prefix not
    <|> funAppP
    <|> existP
    <|> fastIfP EIte exprP -- "if-then-else", starts with "if"
    <|> try (coerceP exprP) -- coercion, starts with "coerce"
    <|> litP
    <|> lamP -- lambda abstraction, starts with backslash
    <|> (reservedOp "&&" >> PAnd <$> predsP) -- built-in prefix and
    <|> (reservedOp "||" >> POr  <$> predsP) -- built-in prefix or

emptyListP :: Located () -> ParserV v (ExprV v)
emptyListP lx = do
  e <- gets empList
  case e of
    Nothing -> fail "No parsing support for empty lists"
    Just s  -> return $ s lx

singletonListP :: Located (ExprV v) -> ParserV v (ExprV v)
singletonListP e = do
  f <- gets singList
  case f of
    Nothing -> fail "No parsing support for singleton lists"
    Just s  -> return $ s (void e) (val e)

-- | Parser for an explicitly type-annotated expression.
exprCastP :: ParseableV v => ParserV v (ExprV v)
exprCastP
  = do e  <- exprP
       _ <- try dcolon <|> colon -- allow : or :: *and* allow following symbols
       ECst e <$> sortP

fastIfP :: ParseableV v => (ExprV v -> a -> a -> a) -> ParserV v a -> ParserV v a
fastIfP f bodyP
  = do reserved "if"
       p <- exprP
       reserved "then"
       b1 <- bodyP
       reserved "else"
       f p b1 <$> bodyP

coerceP :: ParserV v (ExprV v) -> ParserV v (ExprV v)
coerceP p = do
  reserved "coerce"
  (s, t) <- parens (pairP sortP (reservedOp "~") sortP)
  ECoerc s t <$> p

-- | Expressions

exprP :: ParseableV v => ParserV v (ExprV v)
exprP = do
    table <- gets fixityTable
    makeExprParser expr0P (flattenOpTable table)

data Assoc = AssocNone | AssocLeft | AssocRight

data Fixity v
  = FInfix   (Maybe Int) String (Maybe (Located String -> ExprV v -> ExprV v -> ExprV v)) Assoc
  | FPrefix  (Maybe Int) String (Maybe (Located String -> ExprV v -> ExprV v))
  | FPostfix (Maybe Int) String (Maybe (Located String -> ExprV v -> ExprV v))


-- | An OpTable stores operators by their fixity.
--
-- Fixity levels range from 9 (highest) to 0 (lowest).
type OpTable v = IM.IntMap [Operator (ParserV v) (ExprV v)] -- [[Operator Parser Expr]]

-- | Transform an operator table to the form expected by 'makeExprParser',
-- which wants operators sorted by decreasing priority.
--
flattenOpTable :: OpTable v -> [[Operator (ParserV v) (ExprV v)]]
flattenOpTable =
  (snd <$>) <$> IM.toDescList

-- | Add an operator to the parsing state.
addOperatorP :: ParseableV v => Fixity v -> ParserV v ()
addOperatorP op
  = modify $ \s -> s{ fixityTable = addOperator op (fixityTable s)
                    , fixityOps   = op:fixityOps s
                    }

-- | Parses any of the known infix operators.
locInfixSymbolP :: ParserV v (Located Symbol)
locInfixSymbolP = do
  ops <- gets infixOps
  choice (resX <$> ops)
  where
    infixOps st = [s | FInfix _ s _ _ <- fixityOps st]
    resX x = locReserved x >>= \ (Loc l1 l2 _) -> return (Loc l1 l2 (symbol x))

-- | Helper function that turns an associativity into the right constructor for 'Operator'.
mkInfix :: Assoc -> parser (expr -> expr -> expr) -> Operator parser expr
mkInfix AssocLeft  = InfixL
mkInfix AssocRight = InfixR
mkInfix AssocNone  = InfixN

locReservedOp :: String -> ParserV v (Located String)
locReservedOp s = (s <$) <$> located (reservedOp s)

-- | Add the given operator to the operator table.
addOperator :: ParseableV v => Fixity v -> OpTable v -> OpTable v
addOperator (FInfix p x f assoc) ops
 = insertOperator (makePrec p) (mkInfix assoc (makeInfixFun f <$> locReservedOp x)) ops
addOperator (FPrefix p x f) ops
 = insertOperator (makePrec p) (Prefix (makePrefixFun f <$> locReservedOp x)) ops
addOperator (FPostfix p x f) ops
 = insertOperator (makePrec p) (Postfix (makePrefixFun f <$> locReservedOp x)) ops

-- | Helper function for computing the priority of an operator.
--
-- If no explicit priority is given, a priority of 9 is assumed.
--
makePrec :: Maybe Int -> Int
makePrec = fromMaybe 9

makeInfixFun :: ParseableV v => Maybe (Located String -> ExprV v -> ExprV v -> ExprV v) -> Located String -> ExprV v -> ExprV v -> ExprV v
makeInfixFun = fromMaybe (\lx e1 e2 -> EApp (EApp (EVar $ vFromString lx) e1) e2)

makePrefixFun :: ParseableV v => Maybe (Located String -> ExprV v -> ExprV v) -> Located String -> ExprV v -> ExprV v
makePrefixFun = fromMaybe (EApp . EVar . vFromString)

-- | Add an operator at the given priority to the operator table.
insertOperator :: Int -> Operator (ParserV v) (ExprV v) -> OpTable v -> OpTable v
insertOperator i op = IM.alter (Just . (op :) . fromMaybe []) i

-- | The initial (empty) operator table.
initOpTable :: OpTable v
initOpTable = IM.empty

-- | Built-in operator table, extended with the given extra operators.
--
-- The division-like operators differ between front-ends, so they are passed
-- in: see 'fixpointOps' for the fixpoint CLI default.
bops :: forall v. ParseableV v => [Fixity v] -> OpTable v
bops extraOps = List.foldl' (flip addOperator) initOpTable (builtinOps ++ extraOps)
  where
    -- Built-in Haskell operators, see https://www.haskell.org/onlinereport/decls.html#fixity
    builtinOps :: [Fixity v]
    builtinOps = [ FPrefix (Just 9) "-"   (Just $ const ENeg)
                 , FInfix  (Just 7) "*"   (Just $ const $ EBin Times) AssocLeft
                 , FInfix  (Just 6) "-"   (Just $ const $ EBin Minus) AssocLeft
                 , FInfix  (Just 6) "+"   (Just $ const $ EBin Plus)  AssocLeft
                 , FInfix  (Just 9) "."   Nothing                     AssocRight
                --  --
                 , FInfix  (Just 4) "=="  (Just $ const $ PAtom Eq)  AssocNone
                 , FInfix  (Just 4) "="   (Just $ const $ PAtom Eq)  AssocNone
                 , FInfix  (Just 4) "~~"  (Just $ const $ PAtom Ueq) AssocNone
                 , FInfix  (Just 4) "!="  (Just $ const $ PAtom Ne)  AssocNone
                 , FInfix  (Just 4) "/="  (Just $ const $ PAtom Ne)  AssocNone
                 , FInfix  (Just 4) "!~"  (Just $ const $ PAtom Une) AssocNone
                 , FInfix  (Just 4) "<"   (Just $ const $ PAtom Lt)  AssocNone
                 , FInfix  (Just 4) "<="  (Just $ const $ PAtom Le)  AssocNone
                 , FInfix  (Just 4) ">"   (Just $ const $ PAtom Gt)  AssocNone
                 , FInfix  (Just 4) ">="  (Just $ const $ PAtom Ge)  AssocNone

                 , FInfix  (Just 3) "&&"  (Just $ const $ \x y -> PAnd [x,y]) AssocRight
                 , FInfix  (Just 2) "||"  (Just $ const $ \x y -> POr [x,y]) AssocRight
                 , FInfix  (Just 1) "=>"  (Just $ const PImp) AssocRight
                 , FInfix  (Just 1) "==>" (Just $ const PImp) AssocRight
                 , FInfix  (Just 1) "<=>" (Just $ const PIff) AssocRight
                 , FPrefix (Just 9) "~"   (Just $ const PNot)
                 ]

-- | Division-like operators used by the fixpoint front-end: infix @/@ is
-- integer division and infix @mod@ is modulus.
fixpointOps :: [Fixity v]
fixpointOps = [ FInfix (Just 7) "/"   (Just $ const $ EBin Div) AssocLeft
              , FInfix (Just 5) "mod" (Just $ const $ EBin Mod) AssocLeft -- Haskell gives mod 7
              ]

-- | Parser for function applications.
funAppP :: ParseableV v => ParserV v (ExprV v)
funAppP = do
    f <- appliableExprP
    foldl EApp f <$> (<|>)
      (try $ parens $ brackets $ sepBy exprP semi)  -- special form: f ([e1; e2; ...; en])
      (many appliableExprP)                   -- normal function application: f e1 e2 ... en

appliableExprP :: ParseableV v => ParserV v (ExprV v)
appliableExprP =
       trueP -- constant "true"
   <|> falseP -- constant "false"
   <|> (ESym <$> symconstP) -- string literal, starts with double-quote
   <|> (ECon <$> constantP) -- numeric literal, starts with a digit
   <|> botP
   <|> try tupleP -- tuple expressions, starts with "("
   <|> try (parens exprP) -- parenthesised expression, starts with "("
   <|> try (parens exprCastP) -- explicit type annotation, starts with "(", TODO: should be an operator rather than require parentheses?
   <|> EVar <$> parseV  -- identifier, starts with any letter or underscore
   <|> try (located (brackets (pure ())) >>= emptyListP) -- empty list, start with "["
   <|> try (located (brackets exprP) >>= singletonListP) -- singleton list, starts with "["
   <|> kvarPredP

-- | constant bottom, equivalent to "false"
botP :: ParserV v (ExprV v)
botP = reservedOp "_|_" >> return EBot

-- | Parser for tuple expressions (two or more components).
tupleP :: ParseableV v => ParserV v (ExprV v)
tupleP = do
  lp <- located $ parens ((,) <$> exprP <* comma <*> sepBy1 exprP comma) -- at least two components necessary
  let (first, rest) = val lp
      cons = vFromString $ ("(" ++ replicate (length rest) ',' ++ ")") <$ lp -- stored in prefix form
  return $ eApps (EVar cons) (first : rest)


-- | Parser for literals of all sorts.
litP :: ParserV v (ExprV v)
litP = do reserved "lit"
          l <- stringLiteral
          ECon . L (T.pack l) <$> sortP

-- | Parser for lambda abstractions.
lamP :: ParseableV v => ParserV v (ExprV v)
lamP
  = do reservedOp "\\"
       x <- symbolP
       _ <- colon -- TODO: this should probably be reservedOp instead
       t <- sortP
       reservedOp "->"
       ELam (x, t) <$> exprP
      <?> "lambda abstraction"

varSortP :: ParserV v Sort
varSortP  = FVar  <$> parens (fromInteger <$> integerP)

-- | Parser for function sorts without the "func" keyword.
funcSortP :: ParserV v Sort
funcSortP = parens $ mkFFunc <$> intP <* comma <*> sortsP

sortsP :: ParserV v [Sort]
sortsP = try (brackets (sepBy sortP semi))
      <|> brackets (sepBy sortP comma)

-- | Parser for sorts (types).
sortP    :: ParserV v Sort
sortP    = sortP' (many sortArgP)

sortArgP :: ParserV v Sort
sortArgP = sortP' (return [])

{-
sortFunP :: Parser Sort
sortFunP
   =  try (string "@" >> varSortP)
  <|> (fTyconSort <$> fTyConP)
-}

-- | Parser for sorts, parameterised over the parser for arguments.
--
-- TODO, Andres: document the parameter better.
--
sortP' :: ParserV v [Sort] -> ParserV v Sort
sortP' appArgsP
   =  parens sortP -- parenthesised sort, starts with "("
  <|> (reserved "func" >> funcSortP) -- function sort, starts with "func"
  <|> (fAppTC listFTyCon . pure <$> brackets sortP)
  <|> (fAppTC <$> fTyConP <*> appArgsP)
  <|> (fApp   <$> tvarP   <*> appArgsP)
  <|> (FNatNum <$> natural)

tvarP :: ParserV v Sort
tvarP
   =  (string "@" >> varSortP)
  <|> (FObj . symbol <$> lowerIdP)


fTyConP :: ParserV v FTycon
fTyConP
  =   (reserved "int"     >> return intFTyCon)
  <|> (reserved "Integer" >> return intFTyCon)
  <|> (reserved "Int"     >> return intFTyCon)
  <|> (reserved "real"    >> return realFTyCon)
  <|> (reserved "bool"    >> return boolFTyCon)
  <|> (reserved "num"     >> return numFTyCon)
  <|> (reserved "frac"    >> return fracFTyCon)
  <|> (reserved "Str"     >> return strFTyCon)
  <|> (mkFTycon          =<<  locUpperIdP)

mkFTycon :: LocSymbol -> ParserV v FTycon
mkFTycon locSymbol = do
  nums  <- gets numTyCons
  return (symbolNumInfoFTyCon locSymbol (val locSymbol `S.member` nums) False)


--------------------------------------------------------------------------------
-- | Predicates ----------------------------------------------------------------
--------------------------------------------------------------------------------

-- | Parser for the reserved constant "true".
trueP :: ParserV v (ExprV v)
trueP  = reserved "true"  >> return PTrue

-- | Parser for the reserved constant "false".
falseP :: ParserV v (ExprV v)
falseP = reserved "false" >> return PFalse

kvarPredP :: ParseableV v => ParserV v (ExprV v)
kvarPredP = do
  k   <- kvarP
  tsu <- tySubP
  PKVar k tsu <$> substP

kvarP :: ParserV v KVar
kvarP = KV <$> lexeme (char '$' *> symbolR)

substP :: ParseableV v => ParserV v (KVarSubst Symbol v)
substP = mkSu <$> many (brackets $ pairP symbolP aP exprP)
  where
    aP = reservedOp ":="

-- | Parses the type-variable substitution section of a PKVar expression.
-- An empty section looks like @[@]@; a non-empty one like @[\@sym:=sort;...]@.
-- Returns an empty map if neither form is found (backward compat).
tySubP :: ParserV v (M.HashMap Symbol Sort)
tySubP = try tySub <|> pure M.empty
  where
    tySub = brackets (char '@' >> (M.fromList <$> sepBy1 tyPairP (sym ";")))
    tyPairP = do
      s <- symbolP
      _ <- reservedOp ":="
      t <- sortP
      return (s, t)

-- | Parses a semicolon-separated bracketed list of predicates.
--
-- Used as the argument of the prefix-versions of conjunction and
-- disjunction.
--
predsP :: ParseableV v => ParserV v [ExprV v]
predsP = brackets $ sepBy exprP semi

-- | Parses a predicate.
--
predP  :: ParseableV v => ParserV v (ExprV v)
predP  = exprP

existP :: ParseableV v => ParserV v (ExprV v)
existP = do
    allow <- gets allowExists
    if allow then do
      reserved "exists"
      bs <- brackets $ sepBy ((,) <$> bindP <*> sortP) comma
      _ <- dot
      PExist bs <$> exprP
     else
      empty

--------------------------------------------------------------------------------
-- | BareTypes -----------------------------------------------------------------
--------------------------------------------------------------------------------

-- | Refa
refaP :: ParseableV v => ParserV v (ExprV v)
refaP =  try (PAnd <$> brackets (sepBy exprP semi))
     <|> exprP

-- bindP      = symbol    <$> (lowerIdP <* colon)
-- | Binder (lowerIdP <* colon)
bindP :: ParserV v Symbol
bindP = symbolP <* colon

--------------------------------------------------------------------------------
-- | Parsing Qualifiers --------------------------------------------------------
--------------------------------------------------------------------------------

-- | Qualifiers
qualifierP :: ParseableV v => ParserV v Sort -> ParserV v (QualifierV v)
qualifierP tP = do
  pos    <- getSourcePos
  n      <- upperIdP
  params <- parens $ sepBy1 (qualParamP tP) comma
  body   <- braces exprP
  return  $ mkQual n params body pos

qualParamP :: ParserV v Sort -> ParserV v QualParam
qualParamP tP = do
  x     <- symbolP
  pat   <- qualPatP
  _     <- colon
  QP x pat <$> tP

qualPatP :: ParserV v QualPattern
qualPatP
   =  (reserved "as" >> qualStrPatP)
  <|> return PatNone

qualStrPatP :: ParserV v QualPattern
qualStrPatP
   = (PatExact <$> symbolP)
  <|> parens (    (uncurry PatPrefix <$> pairP symbolP dot qpVarP)
              <|> (uncurry PatSuffix <$> pairP qpVarP  dot symbolP) )


qpVarP :: ParserV v Int
qpVarP = char '$' *> intP

pairP :: ParserV v a -> ParserV v z -> ParserV v b -> ParserV v (a, b)
pairP xP sepP yP = (,) <$> xP <* sepP <*> yP

---------------------------------------------------------------------
-- | Axioms for Symbolic Evaluation ---------------------------------
---------------------------------------------------------------------


intP :: ParserV v Int
intP = fromInteger <$> natural

integerP :: ParserV v Integer
integerP =
        (try (char '-') >> negate <$> natural)
    <|> natural

--------------------------------------------------------------------------------

-- | Parse via the given parser, and obtain the rest of the input
-- | Initial parser state.
initPState
  :: ParseableV v
  => PStateV v
initPState = PState { fixityTable = bops fixpointOps
                           , empList     = Nothing
                           , singList    = Nothing
                           , fixityOps   = []
                           , supply      = 0
                           , layoutStack = Empty
                           , numTyCons   = S.empty
                           , allowExists = False
                           }

-- | Obtain a fresh integer during the parsing process.
freshIntP :: ParserV v Integer
freshIntP = do n <- gets supply
               modify (\ s -> s{supply = n + 1})
               return n

