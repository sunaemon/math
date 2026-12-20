{-# LANGUAGE OverloadedStrings #-}

{- | Explicit realizers selected by the Polish Spaces source recognizers.
Common AST/rendering code must not decide that an index is rational, a
conditional is real-valued, or a shared source operand denotes membership.
-}
module ChapterMappingRules (
  sequenceCall,
  negateMembership,
  equivalenceRule,
  realRay,
  binaryAlphabet,
  realLp,
  rationalReal,
  rationalSingletonFamily,
  rationalUnion,
  realConditional,
  sharedMembership,
  listedComparison,
  realScalarComparison,
  radiusSection,
  extendedNumeral,
  dimensionNumeral,
  dimensionOrigin,
) where

import Data.Text (Text)
import SemanticAST (AggregationRule (..), AlphabetRule (..), ApplicationRule (..), CallParameter (..), CoercionRule (..), Comparison (..), ConditionalRule (..), LambdaRule (..), LiteralRule (..), RayRule (..), SectionRule (..), SequenceSpaceRule (..))
import SemanticTrace (SourceDerivation (..))

rationalReal :: CoercionRule
rationalReal = CoercionRule "Rat" "ℚ" "Real" "ℝ" "Rat.cast" "RatCast" "coercion:rational-real" "set:embedded-rationals"

rationalSingletonFamily :: LambdaRule
rationalSingletonFamily = LambdaRule "Rat" "Set Real"

rationalUnion :: AggregationRule
rationalUnion = AggregationRule "Rat" "iSup" "SupSet" "set:indexed-union"

realConditional :: ConditionalRule
realConditional = ConditionalRule "ℝ" "cases:real"

sharedMembership :: Int -> SourceDerivation
sharedMembership = SharedOperand "shared-membership-domain"

listedComparison :: SourceDerivation
listedComparison = ExpandedNotation "variable-list-conjunction"

realScalarComparison :: SourceDerivation
realScalarComparison = WitnessedOperation "real-scalar-comparison" "MetricDiameter"

radiusSection :: SectionRule
radiusSection = SectionRule Less "Real" "LT.lt" "predicate:<" "binder:radius" "implicit-radius" "radius-type" "radius-order" "LT" "implicit-radius-predicate"

extendedNumeral :: LiteralRule
extendedNumeral = LiteralRule "ENNReal" "literal:ennreal-numeral" "exponent-type" "exponent-numeral"

dimensionNumeral :: LiteralRule
dimensionNumeral = LiteralRule "Nat" "literal:dimension-level" "nonnegative-dimension-level-type" "dimension-level-numeral"

dimensionOrigin :: SourceDerivation
dimensionOrigin = SourceInterpretation "nonnegative-dimension-level"

realRay :: Bool -> RayRule
realRay isOpen = RayRule (if isOpen then "Set.Ioi" else "Set.Ici") "Real" "ℝ" "set:real-upper-ray"

binaryAlphabet :: Maybe Text -> AlphabetRule
binaryAlphabet = AlphabetRule "Bool" "Bool.false" "Bool.true"

realLp :: SequenceSpaceRule
realLp = SequenceSpaceRule "lp" "Nat" "Real" "ℕ" "ℝ" "NormedAddCommGroup" "space:real-lp"

-- Transparent List representation, including the alphabet implicit in a
-- cylinder, is fixed by the source operand and never by the observed head.
sequenceCall :: Text -> Maybe ApplicationRule
sequenceCall name = case name of
  "finseq" -> Just (ApplicationRule name "PolishSpaceBook.finseq" 1 [])
  "Length" -> unary "List.length" "List α"
  "cyl" -> unary "PolishSpaceBook.cyl" "List α"
  "TreeBody" -> unary "PolishSpaceBook.treeBody" "Set (List α)"
  "CylinderCode" -> unary "PolishSpaceBook.cylinderCode" "Set (List α)"
  "OpenCylinderCode" -> unary "PolishSpaceBook.openCylinderCode" "Set (ℕ → α)"
  "ClosedTreeCode" -> unary "PolishSpaceBook.closedTreeCode" "Set (ℕ → α)"
  "SeqMetric" ->
    Just
      ( ApplicationRule
          name
          "PolishSpaceBook.seqMetric"
          2
          [OperandType "alphabet" "ℕ → α", OperandInstance "alphabet-equality" "ℕ → α" "DecidableEq"]
      )
  "wordRepeat" -> binary "wordRepeat" "List α"
  "restrict" -> binary "seqPrefix" "ℕ → α"
  "concat" -> binary "concat" "List α"
  "prefixOf" -> binary "prefixOf" "List α"
  "prefixOfSeq" -> binary "prefixOfSeq" "List α"
  "notPrefixOf" -> binary "notPrefixOf" "List α"
  "notPrefixOfSeq" -> binary "notPrefixOfSeq" "List α"
  "properPrefixOf" -> binary "properPrefixOf" "List α"
  "extendsPrefix" -> binary "extendsPrefix" "List α"
  _ -> Nothing
 where
  unary target domain = Just (ApplicationRule name target 1 [OperandType "alphabet" domain])
  binary target domain = Just (ApplicationRule name ("PolishSpaceBook." <> target) 2 [OperandType "alphabet" domain])

negateMembership :: ApplicationRule
negateMembership = ApplicationRule "notin" "Not" 1 []

equivalenceRule :: ApplicationRule
equivalenceRule = ApplicationRule "Longleftrightarrow" "Iff" 2 []
