import Conjectures.Erdos.P1038.Part012A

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
namespace Erdos1038.HighKPlatformAffineCornerLeafCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def prefactorLower_076 : Rat := -2470001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_076 : UniformLower (data ⟨76, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_076 := by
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
def penaltyLower_076 : Rat := 2089999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_076 : UniformLower (data ⟨76, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_076 := by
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
def qOuter_076 : RatInterval :=
  ⟨3007282742448 / 1000000000000,
    3022320712570 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_076 : EvalEnclosed
    (data ⟨76, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_076 := by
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
def rOuter_076 : RatInterval :=
  ⟨1582321464564 / 1000000000000,
    1656309019419 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_076 : EvalEnclosed
    (data ⟨76, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_076 := by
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
def gapUpper_076 : Rat := -529915530976 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_076 : EndpointGapPrice qOuter_076 rOuter_076 gapUpper_076 := by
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
def sincGapLower_076 : Rat := 279999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_076 : UniformLower (data ⟨76, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_076 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_076) (rOuter := rOuter_076)
      (gapUpper := gapUpper_076)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_076
  · exact rEnclosed_076
  · exact gapUpperCheck_076
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk76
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
theorem raw_076 : RawChecks (data ⟨76, by decide⟩) := by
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
      (prefactorLower := prefactorLower_076)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_076)
      (sincGapLower := sincGapLower_076)
    · exact prefactor_076
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨76, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨76, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨76, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨76, by decide⟩)
    · exact penalty_076
    · exact sincGap_076
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_076) (rBox := rOuter_076)
    (pLower := penaltyLower_076)
    penalty_076 qEnclosed_076 rEnclosed_076
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk76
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
def prefactorLower_077 : Rat := -2470001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_077 : UniformLower (data ⟨77, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_077 := by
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
def penaltyLower_077 : Rat := 2079999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_077 : UniformLower (data ⟨77, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_077 := by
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
def qOuter_077 : RatInterval :=
  ⟨3006343028381 / 1000000000000,
    3021371704918 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_077 : EvalEnclosed
    (data ⟨77, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_077 := by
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
def rOuter_077 : RatInterval :=
  ⟨1582858726400 / 1000000000000,
    1656423863413 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_077 : EvalEnclosed
    (data ⟨77, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_077 := by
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
def gapUpper_077 : Rat := -529700068045 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_077 : EndpointGapPrice qOuter_077 rOuter_077 gapUpper_077 := by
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
def sincGapLower_077 : Rat := 279999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_077 : UniformLower (data ⟨77, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_077 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_077) (rOuter := rOuter_077)
      (gapUpper := gapUpper_077)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_077
  · exact rEnclosed_077
  · exact gapUpperCheck_077
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk77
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
theorem raw_077 : RawChecks (data ⟨77, by decide⟩) := by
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
      (prefactorLower := prefactorLower_077)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_077)
      (sincGapLower := sincGapLower_077)
    · exact prefactor_077
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨77, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨77, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨77, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨77, by decide⟩)
    · exact penalty_077
    · exact sincGap_077
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_077) (rBox := rOuter_077)
    (pLower := penaltyLower_077)
    penalty_077 qEnclosed_077 rEnclosed_077
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk77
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
def prefactorLower_078 : Rat := -2470001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_078 : UniformLower (data ⟨78, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_078 := by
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
def penaltyLower_078 : Rat := 2079999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_078 : UniformLower (data ⟨78, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_078 := by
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
def qOuter_078 : RatInterval :=
  ⟨3005401471181 / 1000000000000,
    3020420838729 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_078 : EvalEnclosed
    (data ⟨78, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_078 := by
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
def rOuter_078 : RatInterval :=
  ⟨1583394489085 / 1000000000000,
    1656540908694 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_078 : EvalEnclosed
    (data ⟨78, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_078 := by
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
def gapUpper_078 : Rat := -529481576203 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_078 : EndpointGapPrice qOuter_078 rOuter_078 gapUpper_078 := by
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
def sincGapLower_078 : Rat := 279999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_078 : UniformLower (data ⟨78, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_078 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_078) (rOuter := rOuter_078)
      (gapUpper := gapUpper_078)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_078
  · exact rEnclosed_078
  · exact gapUpperCheck_078
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk78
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
theorem raw_078 : RawChecks (data ⟨78, by decide⟩) := by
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
      (prefactorLower := prefactorLower_078)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_078)
      (sincGapLower := sincGapLower_078)
    · exact prefactor_078
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨78, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨78, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨78, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨78, by decide⟩)
    · exact penalty_078
    · exact sincGap_078
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_078) (rBox := rOuter_078)
    (pLower := penaltyLower_078)
    penalty_078 qEnclosed_078 rEnclosed_078
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk78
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
def prefactorLower_079 : Rat := -2470001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_079 : UniformLower (data ⟨79, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_079 := by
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
def penaltyLower_079 : Rat := 2079999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_079 : UniformLower (data ⟨79, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_079 := by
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
def qOuter_079 : RatInterval :=
  ⟨3004458074230 / 1000000000000,
    3019468117438 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_079 : EvalEnclosed
    (data ⟨79, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_079 := by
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
def rOuter_079 : RatInterval :=
  ⟨1583928759911 / 1000000000000,
    1656660144585 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_079 : EvalEnclosed
    (data ⟨79, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_079 := by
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
def gapUpper_079 : Rat := -529260065107 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_079 : EndpointGapPrice qOuter_079 rOuter_079 gapUpper_079 := by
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
def sincGapLower_079 : Rat := 279999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_079 : UniformLower (data ⟨79, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_079 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_079) (rOuter := rOuter_079)
      (gapUpper := gapUpper_079)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_079
  · exact rEnclosed_079
  · exact gapUpperCheck_079
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk79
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
theorem raw_079 : RawChecks (data ⟨79, by decide⟩) := by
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
      (prefactorLower := prefactorLower_079)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_079)
      (sincGapLower := sincGapLower_079)
    · exact prefactor_079
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨79, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨79, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨79, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨79, by decide⟩)
    · exact penalty_079
    · exact sincGap_079
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_079) (rBox := rOuter_079)
    (pLower := penaltyLower_079)
    penalty_079 qEnclosed_079 rEnclosed_079
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk79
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
def prefactorLower_080 : Rat := -2460001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_080 : UniformLower (data ⟨80, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_080 := by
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
def penaltyLower_080 : Rat := 2069999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_080 : UniformLower (data ⟨80, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_080 := by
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
def qOuter_080 : RatInterval :=
  ⟨3003512840919 / 1000000000000,
    3018513544483 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_080 : EvalEnclosed
    (data ⟨80, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_080 := by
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
def rOuter_080 : RatInterval :=
  ⟨1584461546539 / 1000000000000,
    1656781560126 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_080 : EvalEnclosed
    (data ⟨80, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_080 := by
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
def gapUpper_080 : Rat := -529035545149 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_080 : EndpointGapPrice qOuter_080 rOuter_080 gapUpper_080 := by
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
def sincGapLower_080 : Rat := 278999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_080 : UniformLower (data ⟨80, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_080 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_080) (rOuter := rOuter_080)
      (gapUpper := gapUpper_080)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_080
  · exact rEnclosed_080
  · exact gapUpperCheck_080
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk80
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
theorem raw_080 : RawChecks (data ⟨80, by decide⟩) := by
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
      (prefactorLower := prefactorLower_080)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_080)
      (sincGapLower := sincGapLower_080)
    · exact prefactor_080
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨80, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨80, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨80, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨80, by decide⟩)
    · exact penalty_080
    · exact sincGap_080
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_080) (rBox := rOuter_080)
    (pLower := penaltyLower_080)
    penalty_080 qEnclosed_080 rEnclosed_080
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk80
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
def prefactorLower_081 : Rat := -2460001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_081 : UniformLower (data ⟨81, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_081 := by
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
def penaltyLower_081 : Rat := 2069999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_081 : UniformLower (data ⟨81, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_081 := by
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
def qOuter_081 : RatInterval :=
  ⟨3002565774640 / 1000000000000,
    3017557123309 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_081 : EvalEnclosed
    (data ⟨81, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_081 := by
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
def rOuter_081 : RatInterval :=
  ⟨1584992856982 / 1000000000000,
    1656905144084 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_081 : EvalEnclosed
    (data ⟨81, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_081 := by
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
def gapUpper_081 : Rat := -528808027901 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_081 : EndpointGapPrice qOuter_081 rOuter_081 gapUpper_081 := by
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
def sincGapLower_081 : Rat := 278999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_081 : UniformLower (data ⟨81, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_081 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_081) (rOuter := rOuter_081)
      (gapUpper := gapUpper_081)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_081
  · exact rEnclosed_081
  · exact gapUpperCheck_081
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk81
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
theorem raw_081 : RawChecks (data ⟨81, by decide⟩) := by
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
      (prefactorLower := prefactorLower_081)
      (qCorrectionLower := cap303CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_081)
      (sincGapLower := sincGapLower_081)
    · exact prefactor_081
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨81, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (303 / 100)) piE)
        cap303CorrectionLower
      exact cap303Correction (data ⟨81, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨81, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨81, by decide⟩)
    · exact penalty_081
    · exact sincGap_081
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_081) (rBox := rOuter_081)
    (pLower := penaltyLower_081)
    penalty_081 qEnclosed_081 rEnclosed_081
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk81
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
def cap302CorrectionLower : Rat := 654955557 / 20000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap302CorrectionGlobal : EvalLower correctionBoxes
    (correctionE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (302 / 100)) cap302CorrectionLower := by
  exact evalLower_of_check (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap302Correction (d : Data) : EvalLower d.boxes
    (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (.rat (302 / 100)) piE)
    cap302CorrectionLower :=
  evalLower_correctionE_of_global d cap302CorrectionGlobal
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
def prefactorLower_082 : Rat := -2460001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_082 : UniformLower (data ⟨82, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_082 := by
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
def penaltyLower_082 : Rat := 2069999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_082 : UniformLower (data ⟨82, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_082 := by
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
def qOuter_082 : RatInterval :=
  ⟨3001616878792 / 1000000000000,
    3016598857367 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_082 : EvalEnclosed
    (data ⟨82, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_082 := by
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
def rOuter_082 : RatInterval :=
  ⟨1585522699592 / 1000000000000,
    1657030884965 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_082 : EvalEnclosed
    (data ⟨82, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_082 := by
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
def gapUpper_082 : Rat := -528577523985 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_082 : EndpointGapPrice qOuter_082 rOuter_082 gapUpper_082 := by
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
def sincGapLower_082 : Rat := 278999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_082 : UniformLower (data ⟨82, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_082 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_082) (rOuter := rOuter_082)
      (gapUpper := gapUpper_082)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_082
  · exact rEnclosed_082
  · exact gapUpperCheck_082
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk82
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
theorem raw_082 : RawChecks (data ⟨82, by decide⟩) := by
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
      (prefactorLower := prefactorLower_082)
      (qCorrectionLower := cap302CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_082)
      (sincGapLower := sincGapLower_082)
    · exact prefactor_082
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨82, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (302 / 100)) piE)
        cap302CorrectionLower
      exact cap302Correction (data ⟨82, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨82, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨82, by decide⟩)
    · exact penalty_082
    · exact sincGap_082
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_082) (rBox := rOuter_082)
    (pLower := penaltyLower_082)
    penalty_082 qEnclosed_082 rEnclosed_082
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk82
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
def prefactorLower_083 : Rat := -2450001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_083 : UniformLower (data ⟨83, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_083 := by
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
def penaltyLower_083 : Rat := 2059999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_083 : UniformLower (data ⟨83, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_083 := by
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
def qOuter_083 : RatInterval :=
  ⟨3000666156780 / 1000000000000,
    3015638750111 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_083 : EvalEnclosed
    (data ⟨83, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_083 := by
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
def rOuter_083 : RatInterval :=
  ⟨1586051083044 / 1000000000000,
    1657158771032 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_083 : EvalEnclosed
    (data ⟨83, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_083 := by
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
def gapUpper_083 : Rat := -528344044412 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_083 : EndpointGapPrice qOuter_083 rOuter_083 gapUpper_083 := by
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
def sincGapLower_083 : Rat := 278999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_083 : UniformLower (data ⟨83, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_083 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_083) (rOuter := rOuter_083)
      (gapUpper := gapUpper_083)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_083
  · exact rEnclosed_083
  · exact gapUpperCheck_083
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk83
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
theorem raw_083 : RawChecks (data ⟨83, by decide⟩) := by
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
      (prefactorLower := prefactorLower_083)
      (qCorrectionLower := cap302CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_083)
      (sincGapLower := sincGapLower_083)
    · exact prefactor_083
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨83, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (302 / 100)) piE)
        cap302CorrectionLower
      exact cap302Correction (data ⟨83, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨83, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨83, by decide⟩)
    · exact penalty_083
    · exact sincGap_083
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_083) (rBox := rOuter_083)
    (pLower := penaltyLower_083)
    penalty_083 qEnclosed_083 rEnclosed_083
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk83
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
def prefactorLower_084 : Rat := -2450001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_084 : UniformLower (data ⟨84, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_084 := by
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
def penaltyLower_084 : Rat := 2059999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_084 : UniformLower (data ⟨84, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_084 := by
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
def qOuter_084 : RatInterval :=
  ⟨2999713612011 / 1000000000000,
    3014676804999 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_084 : EvalEnclosed
    (data ⟨84, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_084 := by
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
def rOuter_084 : RatInterval :=
  ⟨1586578016325 / 1000000000000,
    1657288790312 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_084 : EvalEnclosed
    (data ⟨84, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_084 := by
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
def gapUpper_084 : Rat := -528107602288 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_084 : EndpointGapPrice qOuter_084 rOuter_084 gapUpper_084 := by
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
def sincGapLower_084 : Rat := 277999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_084 : UniformLower (data ⟨84, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_084 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_084) (rOuter := rOuter_084)
      (gapUpper := gapUpper_084)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_084
  · exact rEnclosed_084
  · exact gapUpperCheck_084
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk84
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
theorem raw_084 : RawChecks (data ⟨84, by decide⟩) := by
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
      (prefactorLower := prefactorLower_084)
      (qCorrectionLower := cap302CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_084)
      (sincGapLower := sincGapLower_084)
    · exact prefactor_084
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨84, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (302 / 100)) piE)
        cap302CorrectionLower
      exact cap302Correction (data ⟨84, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨84, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨84, by decide⟩)
    · exact penalty_084
    · exact sincGap_084
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_084) (rBox := rOuter_084)
    (pLower := penaltyLower_084)
    penalty_084 qEnclosed_084 rEnclosed_084
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk84
end
