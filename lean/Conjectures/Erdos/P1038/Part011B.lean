import Conjectures.Erdos.P1038.Part011A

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
def prefactorLower_049 : Rat := -2540001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_049 : UniformLower (data ⟨49, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_049 := by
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
def penaltyLower_049 : Rat := 2159999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_049 : UniformLower (data ⟨49, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_049 := by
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
def qOuter_049 : RatInterval :=
  ⟨3031946097355 / 1000000000000,
    3047228987621 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_049 : EvalEnclosed
    (data ⟨49, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_049 := by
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
def rOuter_049 : RatInterval :=
  ⟨1567234309185 / 1000000000000,
    1654069439525 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_049 : EvalEnclosed
    (data ⟨49, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_049 := by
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
def gapUpper_049 : Rat := -534563546108 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_049 : EndpointGapPrice qOuter_049 rOuter_049 gapUpper_049 := by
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
def sincGapLower_049 : Rat := 284999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_049 : UniformLower (data ⟨49, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_049 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_049) (rOuter := rOuter_049)
      (gapUpper := gapUpper_049)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_049
  · exact rEnclosed_049
  · exact gapUpperCheck_049
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk49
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
theorem raw_049 : RawChecks (data ⟨49, by decide⟩) := by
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
      (prefactorLower := prefactorLower_049)
      (qCorrectionLower := cap306CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_049)
      (sincGapLower := sincGapLower_049)
    · exact prefactor_049
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨49, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (306 / 100)) piE)
        cap306CorrectionLower
      exact cap306Correction (data ⟨49, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨49, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨49, by decide⟩)
    · exact penalty_049
    · exact sincGap_049
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_049) (rBox := rOuter_049)
    (pLower := penaltyLower_049)
    penalty_049 qEnclosed_049 rEnclosed_049
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk49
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
def cap305CorrectionLower : Rat := 190430609 / 7812500000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap305CorrectionGlobal : EvalLower correctionBoxes
    (correctionE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (305 / 100)) cap305CorrectionLower := by
  exact evalLower_of_check (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap305Correction (d : Data) : EvalLower d.boxes
    (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (.rat (305 / 100)) piE)
    cap305CorrectionLower :=
  evalLower_correctionE_of_global d cap305CorrectionGlobal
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
def prefactorLower_050 : Rat := -2540001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_050 : UniformLower (data ⟨50, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_050 := by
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
def penaltyLower_050 : Rat := 2149999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_050 : UniformLower (data ⟨50, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_050 := by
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
def qOuter_050 : RatInterval :=
  ⟨3031057407636 / 1000000000000,
    3046331439220 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_050 : EvalEnclosed
    (data ⟨50, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_050 := by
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
def rOuter_050 : RatInterval :=
  ⟨1567813122269 / 1000000000000,
    1654122177974 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_050 : EvalEnclosed
    (data ⟨50, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_050 := by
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
def gapUpper_050 : Rat := -534431968956 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_050 : EndpointGapPrice qOuter_050 rOuter_050 gapUpper_050 := by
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
def sincGapLower_050 : Rat := 284999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_050 : UniformLower (data ⟨50, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_050 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_050) (rOuter := rOuter_050)
      (gapUpper := gapUpper_050)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_050
  · exact rEnclosed_050
  · exact gapUpperCheck_050
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk50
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
theorem raw_050 : RawChecks (data ⟨50, by decide⟩) := by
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
      (prefactorLower := prefactorLower_050)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_050)
      (sincGapLower := sincGapLower_050)
    · exact prefactor_050
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨50, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨50, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨50, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨50, by decide⟩)
    · exact penalty_050
    · exact sincGap_050
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_050) (rBox := rOuter_050)
    (pLower := penaltyLower_050)
    penalty_050 qEnclosed_050 rEnclosed_050
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk50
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
def prefactorLower_051 : Rat := -2540001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_051 : UniformLower (data ⟨51, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_051 := by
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
def penaltyLower_051 : Rat := 2149999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_051 : UniformLower (data ⟨51, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_051 := by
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
def qOuter_051 : RatInterval :=
  ⟨3030166785445 / 1000000000000,
    3045431941592 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_051 : EvalEnclosed
    (data ⟨51, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_051 := by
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
def rOuter_051 : RatInterval :=
  ⟨1568390420930 / 1000000000000,
    1654177257908 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_051 : EvalEnclosed
    (data ⟨51, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_051 := by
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
def gapUpper_051 : Rat := -534297276641 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_051 : EndpointGapPrice qOuter_051 rOuter_051 gapUpper_051 := by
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
def sincGapLower_051 : Rat := 284999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_051 : UniformLower (data ⟨51, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_051 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_051) (rOuter := rOuter_051)
      (gapUpper := gapUpper_051)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_051
  · exact rEnclosed_051
  · exact gapUpperCheck_051
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk51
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
theorem raw_051 : RawChecks (data ⟨51, by decide⟩) := by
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
      (prefactorLower := prefactorLower_051)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_051)
      (sincGapLower := sincGapLower_051)
    · exact prefactor_051
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨51, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨51, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨51, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨51, by decide⟩)
    · exact penalty_051
    · exact sincGap_051
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_051) (rBox := rOuter_051)
    (pLower := penaltyLower_051)
    penalty_051 qEnclosed_051 rEnclosed_051
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk51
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
def prefactorLower_052 : Rat := -2530001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_052 : UniformLower (data ⟨52, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_052 := by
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
def penaltyLower_052 : Rat := 2149999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_052 : UniformLower (data ⟨52, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_052 := by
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
def qOuter_052 : RatInterval :=
  ⟨3029274234018 / 1000000000000,
    3044530498021 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_052 : EvalEnclosed
    (data ⟨52, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_052 := by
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
def rOuter_052 : RatInterval :=
  ⟨1568966198686 / 1000000000000,
    1654234679924 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_052 : EvalEnclosed
    (data ⟨52, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_052 := by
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
def gapUpper_052 : Rat := -534159464051 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_052 : EndpointGapPrice qOuter_052 rOuter_052 gapUpper_052 := by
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
def sincGapLower_052 : Rat := 284999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_052 : UniformLower (data ⟨52, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_052 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_052) (rOuter := rOuter_052)
      (gapUpper := gapUpper_052)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_052
  · exact rEnclosed_052
  · exact gapUpperCheck_052
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk52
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
theorem raw_052 : RawChecks (data ⟨52, by decide⟩) := by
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
      (prefactorLower := prefactorLower_052)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_052)
      (sincGapLower := sincGapLower_052)
    · exact prefactor_052
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨52, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨52, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨52, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨52, by decide⟩)
    · exact penalty_052
    · exact sincGap_052
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_052) (rBox := rOuter_052)
    (pLower := penaltyLower_052)
    penalty_052 qEnclosed_052 rEnclosed_052
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk52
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
def prefactorLower_053 : Rat := -2530001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_053 : UniformLower (data ⟨53, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_053 := by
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
def penaltyLower_053 : Rat := 2149999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_053 : UniformLower (data ⟨53, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_053 := by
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
def qOuter_053 : RatInterval :=
  ⟨3028379756596 / 1000000000000,
    3043627111799 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_053 : EvalEnclosed
    (data ⟨53, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_053 := by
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
def rOuter_053 : RatInterval :=
  ⟨1569540449586 / 1000000000000,
    1654294444191 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_053 : EvalEnclosed
    (data ⟨53, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_053 := by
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
def gapUpper_053 : Rat := -534018528854 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_053 : EndpointGapPrice qOuter_053 rOuter_053 gapUpper_053 := by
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
def sincGapLower_053 : Rat := 284999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_053 : UniformLower (data ⟨53, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_053 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_053) (rOuter := rOuter_053)
      (gapUpper := gapUpper_053)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_053
  · exact rEnclosed_053
  · exact gapUpperCheck_053
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk53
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
theorem raw_053 : RawChecks (data ⟨53, by decide⟩) := by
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
      (prefactorLower := prefactorLower_053)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_053)
      (sincGapLower := sincGapLower_053)
    · exact prefactor_053
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨53, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨53, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨53, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨53, by decide⟩)
    · exact penalty_053
    · exact sincGap_053
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_053) (rBox := rOuter_053)
    (pLower := penaltyLower_053)
    penalty_053 qEnclosed_053 rEnclosed_053
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk53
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
def prefactorLower_054 : Rat := -2530001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_054 : UniformLower (data ⟨54, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_054 := by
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
def penaltyLower_054 : Rat := 2149999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_054 : UniformLower (data ⟨54, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_054 := by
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
def qOuter_054 : RatInterval :=
  ⟨3027483356427 / 1000000000000,
    3042721786223 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_054 : EvalEnclosed
    (data ⟨54, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_054 := by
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
def rOuter_054 : RatInterval :=
  ⟨1570113168229 / 1000000000000,
    1654356550436 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_054 : EvalEnclosed
    (data ⟨54, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_054 := by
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
def gapUpper_054 : Rat := -533874467573 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_054 : EndpointGapPrice qOuter_054 rOuter_054 gapUpper_054 := by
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
def sincGapLower_054 : Rat := 284999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_054 : UniformLower (data ⟨54, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_054 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_054) (rOuter := rOuter_054)
      (gapUpper := gapUpper_054)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_054
  · exact rEnclosed_054
  · exact gapUpperCheck_054
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk54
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
theorem raw_054 : RawChecks (data ⟨54, by decide⟩) := by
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
      (prefactorLower := prefactorLower_054)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_054)
      (sincGapLower := sincGapLower_054)
    · exact prefactor_054
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨54, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨54, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨54, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨54, by decide⟩)
    · exact penalty_054
    · exact sincGap_054
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_054) (rBox := rOuter_054)
    (pLower := penaltyLower_054)
    penalty_054 qEnclosed_054 rEnclosed_054
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk54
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
def prefactorLower_055 : Rat := -2530001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_055 : UniformLower (data ⟨55, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_055 := by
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
def penaltyLower_055 : Rat := 2139999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_055 : UniformLower (data ⟨55, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_055 := by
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
def qOuter_055 : RatInterval :=
  ⟨3026585036764 / 1000000000000,
    3041814524595 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_055 : EvalEnclosed
    (data ⟨55, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_055 := by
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
def rOuter_055 : RatInterval :=
  ⟨1570684349765 / 1000000000000,
    1654420997934 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_055 : EvalEnclosed
    (data ⟨55, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_055 := by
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
def gapUpper_055 : Rat := -533727277841 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_055 : EndpointGapPrice qOuter_055 rOuter_055 gapUpper_055 := by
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
def sincGapLower_055 : Rat := 283999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_055 : UniformLower (data ⟨55, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_055 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_055) (rOuter := rOuter_055)
      (gapUpper := gapUpper_055)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_055
  · exact rEnclosed_055
  · exact gapUpperCheck_055
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk55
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
theorem raw_055 : RawChecks (data ⟨55, by decide⟩) := by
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
      (prefactorLower := prefactorLower_055)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_055)
      (sincGapLower := sincGapLower_055)
    · exact prefactor_055
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨55, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨55, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨55, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨55, by decide⟩)
    · exact penalty_055
    · exact sincGap_055
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_055) (rBox := rOuter_055)
    (pLower := penaltyLower_055)
    penalty_055 qEnclosed_055 rEnclosed_055
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk55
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
def prefactorLower_056 : Rat := -2530001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_056 : UniformLower (data ⟨56, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_056 := by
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
def penaltyLower_056 : Rat := 2139999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_056 : UniformLower (data ⟨56, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_056 := by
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
def qOuter_056 : RatInterval :=
  ⟨3025684800866 / 1000000000000,
    3040905330225 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_056 : EvalEnclosed
    (data ⟨56, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_056 := by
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
def rOuter_056 : RatInterval :=
  ⟨1571253989910 / 1000000000000,
    1654487785499 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_056 : EvalEnclosed
    (data ⟨56, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_056 := by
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
def gapUpper_056 : Rat := -533576957658 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_056 : EndpointGapPrice qOuter_056 rOuter_056 gapUpper_056 := by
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
def sincGapLower_056 : Rat := 283999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_056 : UniformLower (data ⟨56, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_056 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_056) (rOuter := rOuter_056)
      (gapUpper := gapUpper_056)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_056
  · exact rEnclosed_056
  · exact gapUpperCheck_056
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk56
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
theorem raw_056 : RawChecks (data ⟨56, by decide⟩) := by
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
      (prefactorLower := prefactorLower_056)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_056)
      (sincGapLower := sincGapLower_056)
    · exact prefactor_056
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨56, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨56, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨56, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨56, by decide⟩)
    · exact penalty_056
    · exact sincGap_056
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_056) (rBox := rOuter_056)
    (pLower := penaltyLower_056)
    penalty_056 qEnclosed_056 rEnclosed_056
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk56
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
def prefactorLower_057 : Rat := -2520001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_057 : UniformLower (data ⟨57, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_057 := by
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
def penaltyLower_057 : Rat := 2139999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_057 : UniformLower (data ⟨57, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_057 := by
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
def qOuter_057 : RatInterval :=
  ⟨3024782651998 / 1000000000000,
    3039994206426 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_057 : EvalEnclosed
    (data ⟨57, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_057 := by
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
def rOuter_057 : RatInterval :=
  ⟨1571822084943 / 1000000000000,
    1654556911480 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_057 : EvalEnclosed
    (data ⟨57, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_057 := by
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
def gapUpper_057 : Rat := -533423506499 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_057 : EndpointGapPrice qOuter_057 rOuter_057 gapUpper_057 := by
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
def sincGapLower_057 : Rat := 283999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_057 : UniformLower (data ⟨57, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_057 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_057) (rOuter := rOuter_057)
      (gapUpper := gapUpper_057)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_057
  · exact rEnclosed_057
  · exact gapUpperCheck_057
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk57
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
theorem raw_057 : RawChecks (data ⟨57, by decide⟩) := by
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
      (prefactorLower := prefactorLower_057)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_057)
      (sincGapLower := sincGapLower_057)
    · exact prefactor_057
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨57, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨57, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨57, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨57, by decide⟩)
    · exact penalty_057
    · exact sincGap_057
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_057) (rBox := rOuter_057)
    (pLower := penaltyLower_057)
    penalty_057 qEnclosed_057 rEnclosed_057
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk57
end
