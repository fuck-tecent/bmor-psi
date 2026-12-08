import Conjectures.Erdos.P1038.Part011

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
namespace Erdos1038.HighKPlatformAffineTableChunk67
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
open Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038.HighKPlatformAffineCorrectionCertificates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem raw_067 : RawChecks (data ⟨67, by decide⟩) := by
  apply (rawChecks_iff_tuple _).2
  unfold RawCheckTuple
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · apply uniformPositive_affineCorner_of_lower_components
      (prefactorLower := prefactorLower_067)
      (qCorrectionLower := cap304CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_067)
      (sincGapLower := sincGapLower_067)
    · exact prefactor_067
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨67, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (304 / 100)) piE)
        cap304CorrectionLower
      exact cap304Correction (data ⟨67, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨67, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨67, by decide⟩)
    · exact penalty_067
    · exact sincGap_067
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_067) (rBox := rOuter_067)
    (pLower := penaltyLower_067)
    penalty_067 qEnclosed_067 rEnclosed_067
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk67
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefactorLower_068 : Rat := -2500001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_068 : UniformLower (data ⟨68, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_068 := by
  apply uniformLower_of_evalLower
  exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def penaltyLower_068 : Rat := 2109999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_068 : UniformLower (data ⟨68, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_068 := by
  apply uniformLower_penaltyQuotient_of_negCeff
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def qOuter_068 : RatInterval :=
  ⟨3014733697822 / 1000000000000,
    3029845456026 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_068 : EvalEnclosed
    (data ⟨68, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_068 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def rOuter_068 : RatInterval :=
  ⟨1577968657074 / 1000000000000,
    1655470690272 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_068 : EvalEnclosed
    (data ⟨68, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_068 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gapUpper_068 : Rat := -531529097118 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_068 : EndpointGapPrice qOuter_068 rOuter_068 gapUpper_068 := by
  decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def sincGapLower_068 : Rat := 281999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_068 : UniformLower (data ⟨68, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_068 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_068) (rOuter := rOuter_068)
      (gapUpper := gapUpper_068)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_068
  · exact rEnclosed_068
  · exact gapUpperCheck_068
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk68
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
open Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038.HighKPlatformAffineCorrectionCertificates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem raw_068 : RawChecks (data ⟨68, by decide⟩) := by
  apply (rawChecks_iff_tuple _).2
  unfold RawCheckTuple
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · apply uniformPositive_affineCorner_of_lower_components
      (prefactorLower := prefactorLower_068)
      (qCorrectionLower := cap304CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_068)
      (sincGapLower := sincGapLower_068)
    · exact prefactor_068
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨68, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (304 / 100)) piE)
        cap304CorrectionLower
      exact cap304Correction (data ⟨68, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨68, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨68, by decide⟩)
    · exact penalty_068
    · exact sincGap_068
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_068) (rBox := rOuter_068)
    (pLower := penaltyLower_068)
    penalty_068 qEnclosed_068 rEnclosed_068
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk68
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefactorLower_069 : Rat := -2490001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_069 : UniformLower (data ⟨69, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_069 := by
  apply uniformLower_of_evalLower
  exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def penaltyLower_069 : Rat := 2109999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_069 : UniformLower (data ⟨69, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_069 := by
  apply uniformLower_penaltyQuotient_of_negCeff
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def qOuter_069 : RatInterval :=
  ⟨3013808850021 / 1000000000000,
    3028911439689 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_069 : EvalEnclosed
    (data ⟨69, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_069 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def rOuter_069 : RatInterval :=
  ⟨1578518126150 / 1000000000000,
    1655567578222 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_069 : EvalEnclosed
    (data ⟨69, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_069 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gapUpper_069 : Rat := -531338183903 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_069 : EndpointGapPrice qOuter_069 rOuter_069 gapUpper_069 := by
  decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def sincGapLower_069 : Rat := 281999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_069 : UniformLower (data ⟨69, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_069 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_069) (rOuter := rOuter_069)
      (gapUpper := gapUpper_069)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_069
  · exact rEnclosed_069
  · exact gapUpperCheck_069
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk69
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
open Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038.HighKPlatformAffineCorrectionCertificates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem raw_069 : RawChecks (data ⟨69, by decide⟩) := by
  apply (rawChecks_iff_tuple _).2
  unfold RawCheckTuple
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · apply uniformPositive_affineCorner_of_lower_components
      (prefactorLower := prefactorLower_069)
      (qCorrectionLower := cap304CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_069)
      (sincGapLower := sincGapLower_069)
    · exact prefactor_069
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨69, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (304 / 100)) piE)
        cap304CorrectionLower
      exact cap304Correction (data ⟨69, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨69, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨69, by decide⟩)
    · exact penalty_069
    · exact sincGap_069
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_069) (rBox := rOuter_069)
    (pLower := penaltyLower_069)
    penalty_069 qEnclosed_069 rEnclosed_069
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk69
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefactorLower_070 : Rat := -2490001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_070 : UniformLower (data ⟨70, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_070 := by
  apply uniformLower_of_evalLower
  exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def penaltyLower_070 : Rat := 2099999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_070 : UniformLower (data ⟨70, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_070 := by
  apply uniformLower_penaltyQuotient_of_negCeff
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def qOuter_070 : RatInterval :=
  ⟨3012882132202 / 1000000000000,
    3027975537526 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_070 : EvalEnclosed
    (data ⟨70, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_070 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def rOuter_070 : RatInterval :=
  ⟨1579066052577 / 1000000000000,
    1655666741024 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_070 : EvalEnclosed
    (data ⟨70, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_070 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gapUpper_070 : Rat := -531144174863 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_070 : EndpointGapPrice qOuter_070 rOuter_070 gapUpper_070 := by
  decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def sincGapLower_070 : Rat := 281999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_070 : UniformLower (data ⟨70, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_070 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_070) (rOuter := rOuter_070)
      (gapUpper := gapUpper_070)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_070
  · exact rEnclosed_070
  · exact gapUpperCheck_070
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk70
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
open Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038.HighKPlatformAffineCorrectionCertificates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem raw_070 : RawChecks (data ⟨70, by decide⟩) := by
  apply (rawChecks_iff_tuple _).2
  unfold RawCheckTuple
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · apply uniformPositive_affineCorner_of_lower_components
      (prefactorLower := prefactorLower_070)
      (qCorrectionLower := cap304CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_070)
      (sincGapLower := sincGapLower_070)
    · exact prefactor_070
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨70, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (304 / 100)) piE)
        cap304CorrectionLower
      exact cap304Correction (data ⟨70, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨70, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨70, by decide⟩)
    · exact penalty_070
    · exact sincGap_070
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_070) (rBox := rOuter_070)
    (pLower := penaltyLower_070)
    penalty_070 qEnclosed_070 rEnclosed_070
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk70
end
section
namespace Erdos1038.HighKPlatformAffineCorrectionCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineCorrectionComponents
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def cap303CorrectionLower : Rat := 29993012287 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap303CorrectionGlobal : EvalLower correctionBoxes
    (correctionE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (303 / 100)) cap303CorrectionLower := by
  exact evalLower_of_check (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap303Correction (d : Data) : EvalLower d.boxes
    (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (.rat (303 / 100)) piE)
    cap303CorrectionLower :=
  evalLower_correctionE_of_global d cap303CorrectionGlobal
end Erdos1038.HighKPlatformAffineCorrectionCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefactorLower_071 : Rat := -2490001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_071 : UniformLower (data ⟨71, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_071 := by
  apply uniformLower_of_evalLower
  exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def penaltyLower_071 : Rat := 2099999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_071 : UniformLower (data ⟨71, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_071 := by
  apply uniformLower_penaltyQuotient_of_negCeff
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def qOuter_071 : RatInterval :=
  ⟨3011953547707 / 1000000000000,
    3027037752930 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_071 : EvalEnclosed
    (data ⟨71, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_071 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def rOuter_071 : RatInterval :=
  ⟨1579612440221 / 1000000000000,
    1655768170751 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_071 : EvalEnclosed
    (data ⟨71, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_071 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gapUpper_071 : Rat := -530947078269 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_071 : EndpointGapPrice qOuter_071 rOuter_071 gapUpper_071 := by
  decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def sincGapLower_071 : Rat := 280999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_071 : UniformLower (data ⟨71, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_071 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_071) (rOuter := rOuter_071)
      (gapUpper := gapUpper_071)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_071
  · exact rEnclosed_071
  · exact gapUpperCheck_071
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk71
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
open Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038.HighKPlatformAffineCorrectionCertificates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem raw_071 : RawChecks (data ⟨71, by decide⟩) := by
  apply (rawChecks_iff_tuple _).2
  unfold RawCheckTuple
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · apply uniformPositive_affineCorner_of_lower_components
      (prefactorLower := prefactorLower_071)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_071)
      (sincGapLower := sincGapLower_071)
    · exact prefactor_071
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨71, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨71, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨71, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨71, by decide⟩)
    · exact penalty_071
    · exact sincGap_071
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_071) (rBox := rOuter_071)
    (pLower := penaltyLower_071)
    penalty_071 qEnclosed_071 rEnclosed_071
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk71
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefactorLower_072 : Rat := -2490001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_072 : UniformLower (data ⟨72, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_072 := by
  apply uniformLower_of_evalLower
  exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def penaltyLower_072 : Rat := 2099999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_072 : UniformLower (data ⟨72, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_072 := by
  apply uniformLower_penaltyQuotient_of_negCeff
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def qOuter_072 : RatInterval :=
  ⟨3011023099885 / 1000000000000,
    3026098089299 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_072 : EvalEnclosed
    (data ⟨72, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_072 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def rOuter_072 : RatInterval :=
  ⟨1580157293424 / 1000000000000,
    1655871859090 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_072 : EvalEnclosed
    (data ⟨72, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_072 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gapUpper_072 : Rat := -530746899727 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_072 : EndpointGapPrice qOuter_072 rOuter_072 gapUpper_072 := by
  decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def sincGapLower_072 : Rat := 280999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_072 : UniformLower (data ⟨72, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_072 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_072) (rOuter := rOuter_072)
      (gapUpper := gapUpper_072)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_072
  · exact rEnclosed_072
  · exact gapUpperCheck_072
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk72
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
open Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038.HighKPlatformAffineCorrectionCertificates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem raw_072 : RawChecks (data ⟨72, by decide⟩) := by
  apply (rawChecks_iff_tuple _).2
  unfold RawCheckTuple
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · apply uniformPositive_affineCorner_of_lower_components
      (prefactorLower := prefactorLower_072)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_072)
      (sincGapLower := sincGapLower_072)
    · exact prefactor_072
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨72, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨72, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨72, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨72, by decide⟩)
    · exact penalty_072
    · exact sincGap_072
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_072) (rBox := rOuter_072)
    (pLower := penaltyLower_072)
    penalty_072 qEnclosed_072 rEnclosed_072
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk72
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefactorLower_073 : Rat := -2480001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_073 : UniformLower (data ⟨73, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_073 := by
  apply uniformLower_of_evalLower
  exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def penaltyLower_073 : Rat := 2099999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_073 : UniformLower (data ⟨73, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_073 := by
  apply uniformLower_penaltyQuotient_of_negCeff
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def qOuter_073 : RatInterval :=
  ⟨3010090792087 / 1000000000000,
    3025156550037 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_073 : EvalEnclosed
    (data ⟨73, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_073 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def rOuter_073 : RatInterval :=
  ⟨1580700616991 / 1000000000000,
    1655977797353 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_073 : EvalEnclosed
    (data ⟨73, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_073 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gapUpper_073 : Rat := -530543647544 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_073 : EndpointGapPrice qOuter_073 rOuter_073 gapUpper_073 := by
  decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def sincGapLower_073 : Rat := 280999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_073 : UniformLower (data ⟨73, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_073 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_073) (rOuter := rOuter_073)
      (gapUpper := gapUpper_073)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_073
  · exact rEnclosed_073
  · exact gapUpperCheck_073
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk73
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
open Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038.HighKPlatformAffineCorrectionCertificates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem raw_073 : RawChecks (data ⟨73, by decide⟩) := by
  apply (rawChecks_iff_tuple _).2
  unfold RawCheckTuple
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · apply uniformPositive_affineCorner_of_lower_components
      (prefactorLower := prefactorLower_073)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_073)
      (sincGapLower := sincGapLower_073)
    · exact prefactor_073
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨73, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨73, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨73, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨73, by decide⟩)
    · exact penalty_073
    · exact sincGap_073
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_073) (rBox := rOuter_073)
    (pLower := penaltyLower_073)
    penalty_073 qEnclosed_073 rEnclosed_073
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk73
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefactorLower_074 : Rat := -2480001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_074 : UniformLower (data ⟨74, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_074 := by
  apply uniformLower_of_evalLower
  exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def penaltyLower_074 : Rat := 2089999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_074 : UniformLower (data ⟨74, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_074 := by
  apply uniformLower_penaltyQuotient_of_negCeff
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def qOuter_074 : RatInterval :=
  ⟨3009156627672 / 1000000000000,
    3024213138551 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_074 : EvalEnclosed
    (data ⟨74, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_074 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def rOuter_074 : RatInterval :=
  ⟨1581242416174 / 1000000000000,
    1656085976486 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_074 : EvalEnclosed
    (data ⟨74, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_074 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gapUpper_074 : Rat := -530337329418 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_074 : EndpointGapPrice qOuter_074 rOuter_074 gapUpper_074 := by
  decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def sincGapLower_074 : Rat := 280999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_074 : UniformLower (data ⟨74, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_074 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_074) (rOuter := rOuter_074)
      (gapUpper := gapUpper_074)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_074
  · exact rEnclosed_074
  · exact gapUpperCheck_074
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk74
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
open Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038.HighKPlatformAffineCorrectionCertificates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem raw_074 : RawChecks (data ⟨74, by decide⟩) := by
  apply (rawChecks_iff_tuple _).2
  unfold RawCheckTuple
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · apply uniformPositive_affineCorner_of_lower_components
      (prefactorLower := prefactorLower_074)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_074)
      (sincGapLower := sincGapLower_074)
    · exact prefactor_074
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨74, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨74, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨74, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨74, by decide⟩)
    · exact penalty_074
    · exact sincGap_074
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_074) (rBox := rOuter_074)
    (pLower := penaltyLower_074)
    penalty_074 qEnclosed_074 rEnclosed_074
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk74
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefactorLower_075 : Rat := -2480001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_075 : UniformLower (data ⟨75, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_075 := by
  apply uniformLower_of_evalLower
  exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def penaltyLower_075 : Rat := 2089999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_075 : UniformLower (data ⟨75, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_075 := by
  apply uniformLower_penaltyQuotient_of_negCeff
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalPositive_of_check (by decide +kernel)
  · exact evalLower_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def qOuter_075 : RatInterval :=
  ⟨3008220610003 / 1000000000000,
    3023267858256 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_075 : EvalEnclosed
    (data ⟨75, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_075 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def rOuter_075 : RatInterval :=
  ⟨1581782696661 / 1000000000000,
    1656196387088 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_075 : EvalEnclosed
    (data ⟨75, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_075 := by
  exact evalEnclosed_of_check (by decide +kernel)
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gapUpper_075 : Rat := -530127954546 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_075 : EndpointGapPrice qOuter_075 rOuter_075 gapUpper_075 := by
  decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def sincGapLower_075 : Rat := 280999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_075 : UniformLower (data ⟨75, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_075 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_075) (rOuter := rOuter_075)
      (gapUpper := gapUpper_075)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_075
  · exact rEnclosed_075
  · exact gapUpperCheck_075
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk75
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
open Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038.HighKPlatformAffineCorrectionCertificates
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem raw_075 : RawChecks (data ⟨75, by decide⟩) := by
  apply (rawChecks_iff_tuple _).2
  unfold RawCheckTuple
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · apply uniformPositive_affineCorner_of_lower_components
      (prefactorLower := prefactorLower_075)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_075)
      (sincGapLower := sincGapLower_075)
    · exact prefactor_075
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨75, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨75, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨75, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨75, by decide⟩)
    · exact penalty_075
    · exact sincGap_075
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_075) (rBox := rOuter_075)
    (pLower := penaltyLower_075)
    penalty_075 qEnclosed_075 rEnclosed_075
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk75
end
