module Main where

import Test.Tasty
import Test.Tasty.Runners.AntXML

import qualified Parser
import qualified LiftedSpec

tests :: TestTree
tests =
testGroup "liquidhaskell-parser"
[ Parser.tests
, LiftedSpec.tests
]

main :: IO ()
main = defaultMainWithIngredients antXMLRunnerIngredients tests
