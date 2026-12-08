import Conjectures.Erdos.P1038.Part018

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
namespace Erdos1038.HighKPlatformAffineCorrectionCertificates
open Erdos1038 HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineCorrectionComponents
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def cap283CorrectionLower : Rat := 19688497729 / 250000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap283CorrectionGlobal : EvalLower correctionBoxes
    (correctionE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (283 / 100)) cap283CorrectionLower := by
  exact evalLower_of_check (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap283Correction (d : Data) : EvalLower d.boxes
    (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (.rat (283 / 100)) piE)
    cap283CorrectionLower :=
  evalLower_correctionE_of_global d cap283CorrectionGlobal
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
def prefactorLower_256 : Rat := -1990001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_256 : UniformLower (data ⟨256, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_256 := by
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
def penaltyLower_256 : Rat := 1479999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_256 : UniformLower (data ⟨256, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_256 := by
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
def qOuter_256 : RatInterval :=
  ⟨2811842634896 / 1000000000000,
    2825009000677 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_256 : EvalEnclosed
    (data ⟨256, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_256 := by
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
def rOuter_256 : RatInterval :=
  ⟨1665124496952 / 1000000000000,
    1701130485513 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_256 : EvalEnclosed
    (data ⟨256, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_256 := by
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
def gapUpper_256 : Rat := -454814760887 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_256 : EndpointGapPrice qOuter_256 rOuter_256 gapUpper_256 := by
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
def sincGapLower_256 : Rat := 205999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_256 : UniformLower (data ⟨256, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_256 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_256) (rOuter := rOuter_256)
      (gapUpper := gapUpper_256)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_256
  · exact rEnclosed_256
  · exact gapUpperCheck_256
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk256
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
theorem raw_256 : RawChecks (data ⟨256, by decide⟩) := by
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
      (prefactorLower := prefactorLower_256)
      (qCorrectionLower := cap283CorrectionLower)
      (rCorrectionLower := cap172CorrectionLower)
      (penaltyLower := penaltyLower_256)
      (sincGapLower := sincGapLower_256)
    · exact prefactor_256
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨256, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (283 / 100)) piE)
        cap283CorrectionLower
      exact cap283Correction (data ⟨256, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨256, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (172 / 100)) piE)
        cap172CorrectionLower
      exact cap172Correction (data ⟨256, by decide⟩)
    · exact penalty_256
    · exact sincGap_256
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_256) (rBox := rOuter_256)
    (pLower := penaltyLower_256)
    penalty_256 qEnclosed_256 rEnclosed_256
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk256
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
def prefactorLower_257 : Rat := -1990001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_257 : UniformLower (data ⟨257, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_257 := by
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
def penaltyLower_257 : Rat := 1479999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_257 : UniformLower (data ⟨257, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_257 := by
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
def qOuter_257 : RatInterval :=
  ⟨2810629174374 / 1000000000000,
    2823784306779 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_257 : EvalEnclosed
    (data ⟨257, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_257 := by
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
def rOuter_257 : RatInterval :=
  ⟨1665554467511 / 1000000000000,
    1701467932854 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_257 : EvalEnclosed
    (data ⟨257, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_257 := by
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
def gapUpper_257 : Rat := -454250449716 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_257 : EndpointGapPrice qOuter_257 rOuter_257 gapUpper_257 := by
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
def sincGapLower_257 : Rat := 205999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_257 : UniformLower (data ⟨257, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_257 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_257) (rOuter := rOuter_257)
      (gapUpper := gapUpper_257)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_257
  · exact rEnclosed_257
  · exact gapUpperCheck_257
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk257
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
theorem raw_257 : RawChecks (data ⟨257, by decide⟩) := by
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
      (prefactorLower := prefactorLower_257)
      (qCorrectionLower := cap283CorrectionLower)
      (rCorrectionLower := cap172CorrectionLower)
      (penaltyLower := penaltyLower_257)
      (sincGapLower := sincGapLower_257)
    · exact prefactor_257
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨257, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (283 / 100)) piE)
        cap283CorrectionLower
      exact cap283Correction (data ⟨257, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨257, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (172 / 100)) piE)
        cap172CorrectionLower
      exact cap172Correction (data ⟨257, by decide⟩)
    · exact penalty_257
    · exact sincGap_257
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_257) (rBox := rOuter_257)
    (pLower := penaltyLower_257)
    penalty_257 qEnclosed_257 rEnclosed_257
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk257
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
def prefactorLower_258 : Rat := -1990001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_258 : UniformLower (data ⟨258, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_258 := by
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
def penaltyLower_258 : Rat := 1479999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_258 : UniformLower (data ⟨258, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_258 := by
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
def qOuter_258 : RatInterval :=
  ⟨2809414531444 / 1000000000000,
    2822558424333 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_258 : EvalEnclosed
    (data ⟨258, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_258 := by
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
def rOuter_258 : RatInterval :=
  ⟨1665984461667 / 1000000000000,
    1701806048937 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_258 : EvalEnclosed
    (data ⟨258, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_258 := by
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
def gapUpper_258 : Rat := -453684935040 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_258 : EndpointGapPrice qOuter_258 rOuter_258 gapUpper_258 := by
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
def sincGapLower_258 : Rat := 204999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_258 : UniformLower (data ⟨258, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_258 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_258) (rOuter := rOuter_258)
      (gapUpper := gapUpper_258)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_258
  · exact rEnclosed_258
  · exact gapUpperCheck_258
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk258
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
theorem raw_258 : RawChecks (data ⟨258, by decide⟩) := by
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
      (prefactorLower := prefactorLower_258)
      (qCorrectionLower := cap283CorrectionLower)
      (rCorrectionLower := cap172CorrectionLower)
      (penaltyLower := penaltyLower_258)
      (sincGapLower := sincGapLower_258)
    · exact prefactor_258
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨258, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (283 / 100)) piE)
        cap283CorrectionLower
      exact cap283Correction (data ⟨258, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨258, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (172 / 100)) piE)
        cap172CorrectionLower
      exact cap172Correction (data ⟨258, by decide⟩)
    · exact penalty_258
    · exact sincGap_258
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_258) (rBox := rOuter_258)
    (pLower := penaltyLower_258)
    penalty_258 qEnclosed_258 rEnclosed_258
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk258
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
def prefactorLower_259 : Rat := -1990001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_259 : UniformLower (data ⟨259, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_259 := by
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
def penaltyLower_259 : Rat := 1469999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_259 : UniformLower (data ⟨259, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_259 := by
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
def qOuter_259 : RatInterval :=
  ⟨2808198709904 / 1000000000000,
    2821331357186 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_259 : EvalEnclosed
    (data ⟨259, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_259 := by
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
def rOuter_259 : RatInterval :=
  ⟨1666414482862 / 1000000000000,
    1702144831359 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_259 : EvalEnclosed
    (data ⟨259, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_259 := by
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
def gapUpper_259 : Rat := -453118220785 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_259 : EndpointGapPrice qOuter_259 rOuter_259 gapUpper_259 := by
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
def sincGapLower_259 : Rat := 204999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_259 : UniformLower (data ⟨259, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_259 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_259) (rOuter := rOuter_259)
      (gapUpper := gapUpper_259)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_259
  · exact rEnclosed_259
  · exact gapUpperCheck_259
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk259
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
theorem raw_259 : RawChecks (data ⟨259, by decide⟩) := by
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
      (prefactorLower := prefactorLower_259)
      (qCorrectionLower := cap283CorrectionLower)
      (rCorrectionLower := cap172CorrectionLower)
      (penaltyLower := penaltyLower_259)
      (sincGapLower := sincGapLower_259)
    · exact prefactor_259
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨259, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (283 / 100)) piE)
        cap283CorrectionLower
      exact cap283Correction (data ⟨259, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨259, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (172 / 100)) piE)
        cap172CorrectionLower
      exact cap172Correction (data ⟨259, by decide⟩)
    · exact penalty_259
    · exact sincGap_259
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_259) (rBox := rOuter_259)
    (pLower := penaltyLower_259)
    penalty_259 qEnclosed_259 rEnclosed_259
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk259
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
def prefactorLower_260 : Rat := -1990001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_260 : UniformLower (data ⟨260, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_260 := by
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
def penaltyLower_260 : Rat := 1469999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_260 : UniformLower (data ⟨260, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_260 := by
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
def qOuter_260 : RatInterval :=
  ⟨2806981713551 / 1000000000000,
    2820103109185 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_260 : EvalEnclosed
    (data ⟨260, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_260 := by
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
def rOuter_260 : RatInterval :=
  ⟨1666844534506 / 1000000000000,
    1702484277752 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_260 : EvalEnclosed
    (data ⟨260, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_260 := by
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
def gapUpper_260 : Rat := -452550311205 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_260 : EndpointGapPrice qOuter_260 rOuter_260 gapUpper_260 := by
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
def sincGapLower_260 : Rat := 203999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_260 : UniformLower (data ⟨260, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_260 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_260) (rOuter := rOuter_260)
      (gapUpper := gapUpper_260)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_260
  · exact rEnclosed_260
  · exact gapUpperCheck_260
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk260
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
theorem raw_260 : RawChecks (data ⟨260, by decide⟩) := by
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
      (prefactorLower := prefactorLower_260)
      (qCorrectionLower := cap283CorrectionLower)
      (rCorrectionLower := cap172CorrectionLower)
      (penaltyLower := penaltyLower_260)
      (sincGapLower := sincGapLower_260)
    · exact prefactor_260
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨260, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (283 / 100)) piE)
        cap283CorrectionLower
      exact cap283Correction (data ⟨260, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨260, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (172 / 100)) piE)
        cap172CorrectionLower
      exact cap172Correction (data ⟨260, by decide⟩)
    · exact penalty_260
    · exact sincGap_260
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_260) (rBox := rOuter_260)
    (pLower := penaltyLower_260)
    penalty_260 qEnclosed_260 rEnclosed_260
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk260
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
def prefactorLower_261 : Rat := -1980001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_261 : UniformLower (data ⟨261, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_261 := by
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
def penaltyLower_261 : Rat := 1469999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_261 : UniformLower (data ⟨261, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_261 := by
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
def qOuter_261 : RatInterval :=
  ⟨2805763546181 / 1000000000000,
    2818873684175 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_261 : EvalEnclosed
    (data ⟨261, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_261 := by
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
def rOuter_261 : RatInterval :=
  ⟨1667274619975 / 1000000000000,
    1702824385782 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_261 : EvalEnclosed
    (data ⟨261, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_261 := by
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
def gapUpper_261 : Rat := -451981210031 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_261 : EndpointGapPrice qOuter_261 rOuter_261 gapUpper_261 := by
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
def sincGapLower_261 : Rat := 203999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_261 : UniformLower (data ⟨261, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_261 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_261) (rOuter := rOuter_261)
      (gapUpper := gapUpper_261)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_261
  · exact rEnclosed_261
  · exact gapUpperCheck_261
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk261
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
theorem raw_261 : RawChecks (data ⟨261, by decide⟩) := by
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
      (prefactorLower := prefactorLower_261)
      (qCorrectionLower := cap283CorrectionLower)
      (rCorrectionLower := cap172CorrectionLower)
      (penaltyLower := penaltyLower_261)
      (sincGapLower := sincGapLower_261)
    · exact prefactor_261
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨261, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (283 / 100)) piE)
        cap283CorrectionLower
      exact cap283Correction (data ⟨261, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨261, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (172 / 100)) piE)
        cap172CorrectionLower
      exact cap172Correction (data ⟨261, by decide⟩)
    · exact penalty_261
    · exact sincGap_261
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_261) (rBox := rOuter_261)
    (pLower := penaltyLower_261)
    penalty_261 qEnclosed_261 rEnclosed_261
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk261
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
def prefactorLower_262 : Rat := -1980001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_262 : UniformLower (data ⟨262, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_262 := by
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
def penaltyLower_262 : Rat := 1459999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_262 : UniformLower (data ⟨262, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_262 := by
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
def qOuter_262 : RatInterval :=
  ⟨2804544211592 / 1000000000000,
    2817643086004 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_262 : EvalEnclosed
    (data ⟨262, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_262 := by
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
def rOuter_262 : RatInterval :=
  ⟨1667704742615 / 1000000000000,
    1703165153150 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_262 : EvalEnclosed
    (data ⟨262, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_262 := by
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
def gapUpper_262 : Rat := -451410921669 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_262 : EndpointGapPrice qOuter_262 rOuter_262 gapUpper_262 := by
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
def sincGapLower_262 : Rat := 202999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_262 : UniformLower (data ⟨262, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_262 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_262) (rOuter := rOuter_262)
      (gapUpper := gapUpper_262)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_262
  · exact rEnclosed_262
  · exact gapUpperCheck_262
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk262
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
theorem raw_262 : RawChecks (data ⟨262, by decide⟩) := by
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
      (prefactorLower := prefactorLower_262)
      (qCorrectionLower := cap283CorrectionLower)
      (rCorrectionLower := cap172CorrectionLower)
      (penaltyLower := penaltyLower_262)
      (sincGapLower := sincGapLower_262)
    · exact prefactor_262
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨262, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (283 / 100)) piE)
        cap283CorrectionLower
      exact cap283Correction (data ⟨262, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨262, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (172 / 100)) piE)
        cap172CorrectionLower
      exact cap172Correction (data ⟨262, by decide⟩)
    · exact penalty_262
    · exact sincGap_262
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_262) (rBox := rOuter_262)
    (pLower := penaltyLower_262)
    penalty_262 qEnclosed_262 rEnclosed_262
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk262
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
def prefactorLower_263 : Rat := -1980001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_263 : UniformLower (data ⟨263, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_263 := by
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
def penaltyLower_263 : Rat := 1459999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_263 : UniformLower (data ⟨263, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_263 := by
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
def qOuter_263 : RatInterval :=
  ⟨2803323713580 / 1000000000000,
    2816411318515 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_263 : EvalEnclosed
    (data ⟨263, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_263 := by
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
def rOuter_263 : RatInterval :=
  ⟨1668134905740 / 1000000000000,
    1703506577588 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_263 : EvalEnclosed
    (data ⟨263, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_263 := by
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
def gapUpper_263 : Rat := -450839450670 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_263 : EndpointGapPrice qOuter_263 rOuter_263 gapUpper_263 := by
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
def sincGapLower_263 : Rat := 202999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_263 : UniformLower (data ⟨263, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_263 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_263) (rOuter := rOuter_263)
      (gapUpper := gapUpper_263)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_263
  · exact rEnclosed_263
  · exact gapUpperCheck_263
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk263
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
theorem raw_263 : RawChecks (data ⟨263, by decide⟩) := by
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
      (prefactorLower := prefactorLower_263)
      (qCorrectionLower := cap283CorrectionLower)
      (rCorrectionLower := cap172CorrectionLower)
      (penaltyLower := penaltyLower_263)
      (sincGapLower := sincGapLower_263)
    · exact prefactor_263
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨263, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (283 / 100)) piE)
        cap283CorrectionLower
      exact cap283Correction (data ⟨263, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨263, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (172 / 100)) piE)
        cap172CorrectionLower
      exact cap172Correction (data ⟨263, by decide⟩)
    · exact penalty_263
    · exact sincGap_263
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_263) (rBox := rOuter_263)
    (pLower := penaltyLower_263)
    penalty_263 qEnclosed_263 rEnclosed_263
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk263
end
section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
theorem platformResidualTangentBlockSum_le_exterior_of_abel_limits
    (C : ResidualConfiguration iota)
    {k a xMinus xPlus sigmaMinus sigmaPlus D pairingLimit endpointLimit : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 ≤ sigmaMinus) (hsigmaPlus : 0 ≤ sigmaPlus)
    {coefficient : ℕ → ℝ} {coefficientBound : ℝ}
    (hcoefficientBound : RealSequenceBoundedBy coefficient coefficientBound)
    (f0 : ℝ) {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda)
    (hExterior : Tendsto
      (fun n ↦ platformAbelExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient (lambda n))
      atTop (nhds D))
    (hPairing : Tendsto
      (fun n ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              coefficient (lambda n) theta))
      atTop (nhds pairingLimit))
    (hEndpoint : Tendsto
      (fun n ↦ platformAbelEndpointSeriesValue
        f0 coefficient (lambda n))
      atTop (nhds endpointLimit))
    (hEndpointNonpos : endpointLimit ≤ 0)
    (hBlockPairing :
      ∑ i, platformResidualTangentBlockTerm C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        pairingLimit) :
    ∑ i, platformResidualTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D := by
  exact hBlockPairing.trans
    (platformAdjointPairing_le_exterior_of_abel_limits
      hxMinus hxPlus ha2 hsigmaMinus hsigmaPlus hcoefficientBound f0
      hlambda hExterior hPairing hEndpoint hEndpointNonpos)
theorem platformResidualTangentBlockSum_le_exterior_of_exterior_endpoint_limits
    (C : ResidualConfiguration iota)
    {k a xMinus xPlus sigmaMinus sigmaPlus D endpointLimit : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 ≤ sigmaMinus) (hsigmaPlus : 0 ≤ sigmaPlus)
    {coefficient : ℕ → ℝ} {coefficientBound : ℝ}
    (hcoefficientBound : RealSequenceBoundedBy coefficient coefficientBound)
    (f0 : ℝ) {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda)
    (hExterior : Tendsto
      (fun n ↦ platformAbelExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient (lambda n))
      atTop (nhds D))
    (hEndpoint : Tendsto
      (fun n ↦ platformAbelEndpointSeriesValue
        f0 coefficient (lambda n))
      atTop (nhds endpointLimit))
    (hEndpointNonpos : endpointLimit ≤ 0)
    (hBlockPairing :
      ∑ i, platformResidualTangentBlockTerm C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        D + endpointAdjointGamma (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) * endpointLimit) :
    ∑ i, platformResidualTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D := by
  apply platformResidualTangentBlockSum_le_exterior_of_abel_limits
    C hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      hcoefficientBound f0 hlambda hExterior
      (tendsto_platformAdjointPairing_of_exterior_endpoint_abel_limits
        hxMinus hxPlus ha2 hcoefficientBound f0 hlambda
        hExterior hEndpoint)
      hEndpoint hEndpointNonpos
  exact hBlockPairing
theorem platformResidualTangentBlockSum_le_boundaryExterior_of_endpoint_limit
    (C : ResidualConfiguration iota)
    {k a xMinus xPlus sigmaMinus sigmaPlus endpointLimit : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 ≤ sigmaMinus) (hsigmaPlus : 0 ≤ sigmaPlus)
    {coefficient : ℕ → ℝ} {coefficientBound : ℝ}
    (hcoefficientBound : RealSequenceBoundedBy coefficient coefficientBound)
    (f0 : ℝ) {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda)
    (hEndpoint : Tendsto
      (fun n ↦ platformAbelEndpointSeriesValue
        f0 coefficient (lambda n))
      atTop (nhds endpointLimit))
    (hEndpointNonpos : endpointLimit ≤ 0)
    (hBlockPairing :
      ∑ i, platformResidualTangentBlockTerm C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        platformBoundaryExteriorVariation a xMinus xPlus
            sigmaMinus sigmaPlus f0 coefficient +
          endpointAdjointGamma (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) * endpointLimit) :
    ∑ i, platformResidualTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
      platformBoundaryExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient := by
  apply platformResidualTangentBlockSum_le_exterior_of_exterior_endpoint_limits
    C hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      hcoefficientBound f0 hlambda
      (tendsto_platformAbelExteriorVariation_boundary
        hxMinus hxPlus ha2 hcoefficientBound f0 hlambda)
      hEndpoint hEndpointNonpos
  exact hBlockPairing
theorem platformResidualTangentBlockSum_le_boundaryExterior_of_endpoint_partialSums
    (C : ResidualConfiguration iota)
    {k a xMinus xPlus sigmaMinus sigmaPlus endpointLimit : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 ≤ sigmaMinus) (hsigmaPlus : 0 ≤ sigmaPlus)
    {coefficient : ℕ → ℝ} {coefficientBound : ℝ}
    (hcoefficientBound : RealSequenceBoundedBy coefficient coefficientBound)
    (f0 : ℝ) {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda)
    (hEndpointPartialSums : Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N,
        platformAbelEndpointSequence coefficient n)
      atTop (nhds (endpointLimit - f0)))
    (hEndpointNonpos : endpointLimit ≤ 0)
    (hBlockPairing :
      ∑ i, platformResidualTangentBlockTerm C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        platformBoundaryExteriorVariation a xMinus xPlus
            sigmaMinus sigmaPlus f0 coefficient +
          endpointAdjointGamma (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) * endpointLimit) :
    ∑ i, platformResidualTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
      platformBoundaryExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient := by
  apply platformResidualTangentBlockSum_le_boundaryExterior_of_endpoint_limit
    C hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      hcoefficientBound f0 hlambda
      (tendsto_platformAbelEndpointSeriesValue_of_partialSums
        hcoefficientBound hEndpointPartialSums hlambda)
      hEndpointNonpos
  exact hBlockPairing
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
theorem normalized_platformResidualSupportingBound_of_canonicalAnalyticCertificates
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus D s : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hxMinus : xMinus < platformA) (hxPlus : xPlus < platformA)
    (hsigmaMinus : 0 ≤ sigmaMinus) (hsigmaPlus : 0 ≤ sigmaPlus)
    (hs : 0 < s)
    (hsd : ∀ n p, s <
      platformResidualRefinementReference
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold n p)
    (hpotential : ∀ n,
      0 < Real.log s +
        ∑ p,
          platformResidualRefinementAlpha
              (h.normalizedResidualConfiguration hres)
              (normalizedEndpointResidualRatio h) n p *
            Real.log
              (platformResidualRefinementReference
                  (h.normalizedResidualConfiguration hres)
                  (normalizedEndpointResidualRatio h) platformA
                  hk ha ha2 hthreshold n p - s))
    (baseLimitCoefficient baseMajorant : ℕ → ℝ)
    (hbaseMajorant : Summable baseMajorant)
    (hbaseCoefficient : ∀ j, Tendsto
      (fun n ↦ scaledLagrangeCoefficient
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (2 * j + 1)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n))
      atTop (nhds (baseLimitCoefficient j)))
    (hbaseDominated : ∀ᶠ n in atTop, ∀ j,
      ‖scaledLagrangeCoefficient
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (2 * j + 1)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)‖ ≤ baseMajorant j)
    (hbaseValue : 2 * ∑' j, baseLimitCoefficient j = xPlus - xMinus)
    (directionalLimitCoefficient directionalMajorant : ℕ → ℝ)
    (hdirectionalMajorant : Summable directionalMajorant)
    (hdirectionalCoefficient : ∀ j, Tendsto
      (fun n ↦ scaledLagrangeCoefficientDirectional
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (2 * j + 1)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget
          (h.normalizedResidualConfiguration hres) n))
      atTop (nhds (directionalLimitCoefficient j)))
    (hdirectionalDominated : ∀ᶠ n in atTop, ∀ j,
      ‖scaledLagrangeCoefficientDirectional
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (2 * j + 1)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget
          (h.normalizedResidualConfiguration hres) n)‖ ≤
        directionalMajorant j)
    (hdirectionalValue : 2 * ∑' j, directionalLimitCoefficient j = D)
    {abelCoefficient : ℕ → ℝ} {abelCoefficientBound : ℝ}
    (habelCoefficientBound :
      RealSequenceBoundedBy abelCoefficient abelCoefficientBound)
    (abelF0 : ℝ) {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda)
    {pairingLimit endpointLimit : ℝ}
    (hExterior : Tendsto
      (fun n ↦ platformAbelExteriorVariation platformA xMinus xPlus
        sigmaMinus sigmaPlus abelF0 abelCoefficient (lambda n))
      atTop (nhds D))
    (hPairing : Tendsto
      (fun n ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              platformA xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius platformA)
              abelCoefficient (lambda n) theta))
      atTop (nhds pairingLimit))
    (hEndpoint : Tendsto
      (fun n ↦ platformAbelEndpointSeriesValue
        abelF0 abelCoefficient (lambda n))
      atTop (nhds endpointLimit))
    (hEndpointNonpos : endpointLimit ≤ 0)
    (hBlockPairing :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        pairingLimit) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) (normalizedMainComponentWidth h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hbase := tendsto_inverseWidthSeries_of_dominated_coefficients_eq
    (fun n ↦ NormalizedResidualIndex h × Fin (n + 1))
    (fun n ↦ platformResidualRefinementAlpha C k n)
    (fun n ↦ platformResidualRefinementReference C k platformA
      hk ha ha2 hthreshold n)
    baseLimitCoefficient baseMajorant hbaseMajorant
    (by simpa only [C, k] using! hbaseCoefficient)
    (by simpa only [C, k] using! hbaseDominated)
    hbaseValue
  have hdirectional :=
    tendsto_inverseWidthSeriesDirectional_of_dominated_coefficients_eq
      (fun n ↦ NormalizedResidualIndex h × Fin (n + 1))
      (fun n ↦ platformResidualRefinementAlpha C k n)
      (fun n ↦ platformResidualRefinementReference C k platformA
        hk ha ha2 hthreshold n)
      (fun n ↦ platformResidualRefinementTarget C n)
      directionalLimitCoefficient directionalMajorant hdirectionalMajorant
      (by simpa only [C, k] using! hdirectionalCoefficient)
      (by simpa only [C, k] using! hdirectionalDominated)
      hdirectionalValue
  have hblocks :
      ∑ i, platformResidualTangentBlockTerm C k platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D := by
    apply platformResidualTangentBlockSum_le_exterior_of_abel_limits
      C hk ha ha2 hthreshold hxMinus hxPlus
      hsigmaMinus hsigmaPlus habelCoefficientBound abelF0 hlambda
      hExterior hPairing hEndpoint hEndpointNonpos
    simpa only [C, k] using! hBlockPairing
  apply h.normalized_platformResidualSupportingBound_of_canonicalPositivePotential
    hres hk ha ha2 hthreshold hs hsd hpotential
  · simpa only [C, k] using! hbase
  · simpa only [C, k] using! hdirectional
  · simpa only [C, k] using! hblocks
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
theorem normalized_platformResidualSupportingBound_of_canonicalEventuallyPositivePotential
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus D s : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hs : 0 < s) (hsa : s < platformA)
    (hpotential : ∀ᶠ n in atTop,
      0 < Real.log s +
        ∑ p,
          platformResidualRefinementAlpha
              (h.normalizedResidualConfiguration hres)
              (normalizedEndpointResidualRatio h) n p *
            Real.log
              (platformResidualRefinementReference
                  (h.normalizedResidualConfiguration hres)
                  (normalizedEndpointResidualRatio h) platformA
                  hk ha ha2 hthreshold n p - s))
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n))
      atTop (nhds (xPlus - xMinus)))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget
          (h.normalizedResidualConfiguration hres) n))
      atTop (nhds D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) (normalizedMainComponentWidth h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  obtain ⟨N, hN⟩ := (eventually_atTop.1 hpotential)
  let mesh : ℕ → ℕ := fun n ↦ N + n + 1
  let reference : ∀ n, NormalizedResidualIndex h × Fin (mesh n) → ℝ :=
    fun n ↦ platformResidualRefinementReference C k platformA
      hk ha ha2 hthreshold (N + n)
  have hmesh (n : ℕ) : 0 < mesh n := by
    simp only [mesh]
    omega
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have halpha (n : ℕ)
      (p : NormalizedResidualIndex h × Fin (mesh n)) :
      0 < refinedLagrangeWeight (mesh n)
        (residualLagrangeAlpha C k) p :=
    refinedLagrangeWeight_pos (hmesh n)
      (residualLagrangeAlpha_pos C hk0) p
  have href (n : ℕ) :
      reference n ∈
        positiveCoordinates (NormalizedResidualIndex h × Fin (mesh n)) := by
    simpa only [reference, mesh] using!
      platformResidualRefinementReference_mem_positiveCoordinates
        C k platformA hk ha ha2 hthreshold (N + n)
  have hweighted (n : ℕ) : Summable (fun degree : ℕ ↦
      ((degree : ℝ) + 1) *
        scaledLagrangeCoefficient
          (refinedLagrangeWeight (mesh n)
            (residualLagrangeAlpha C k)) degree (reference n)) := by
    let m := N + n
    have hpotentialM :
        0 < Real.log s +
          ∑ p,
            platformResidualRefinementAlpha C k m p *
              Real.log
                (platformResidualRefinementReference C k platformA
                  hk ha ha2 hthreshold m p - s) := by
      exact hN m (Nat.le_add_right N n)
    have hsd (p : NormalizedResidualIndex h × Fin (m + 1)) :
        s < platformResidualRefinementReference C k platformA
          hk ha ha2 hthreshold m p :=
      hsa.trans_le (platformResidualRefinementReference_mem_Icc
        C k platformA hk ha ha2 hthreshold m p).1
    have hstrict :=
      inverseMonomial_lt_div_lagrangePhiValue_of_logPotential_pos
        (platformResidualRefinementAlpha C k m)
        (platformResidualRefinementReference C k platformA
          hk ha ha2 hthreshold m)
        (platformResidualRefinementReference_mem_positiveCoordinates
          C k platformA hk ha ha2 hthreshold m)
        hs hsd hpotentialM
    simpa only [mesh, reference, m, platformResidualRefinementAlpha] using!
      summable_degreeWeight_scaledLagrangeCoefficient_of_lt_comparison
        (platformResidualRefinementAlpha C k m)
        (platformResidualRefinementReference C k platformA
          hk ha ha2 hthreshold m)
        (fun p ↦ refinedLagrangeWeight_pos (Nat.succ_pos m)
          (residualLagrangeAlpha_pos C hk0) p)
        (platformResidualRefinementReference_mem_positiveCoordinates
          C k platformA hk ha ha2 hthreshold m)
        hs hsd hstrict
  have hsumReference (n : ℕ) : Summable (fun degree : ℕ ↦
      scaledLagrangeCoefficient
        (refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
        degree (reference n)) :=
    summable_scaledLagrangeCoefficient_of_degreeWeight
      (refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
      (reference n) (halpha n) (href n) (hweighted n)
  have hsumDirectional (n : ℕ) : Summable (fun j : ℕ ↦
      scaledLagrangeCoefficientDirectional
        (refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
        (2 * j + 1) (reference n)
        (refinedCoordinates (mesh n) C.location)) := by
    apply summable_scaledLagrangeCoefficientDirectional_of_degreeWeight
      (refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
      (reference n) (refinedCoordinates (mesh n) C.location)
      (halpha n) (href n) (B := 2 / platformA)
      (div_nonneg (by norm_num) ha.le)
    · simpa only [mesh, reference, platformResidualRefinementTarget,
        platformResidualRefinementAlpha] using!
        platformResidualRefinement_relativeDisplacement_le
          C hk ha ha2 hthreshold (N + n)
    · exact hweighted n
  have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    simpa only [Nat.add_comm] using! tendsto_add_atTop_nat N
  have hbaseShift : Tendsto
      (fun n ↦ inverseWidthSeries
        (refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
        (reference n)) atTop (nhds (xPlus - xMinus)) := by
    simpa only [mesh, reference, C, k,
      platformResidualRefinementAlpha] using! hbase.comp hshift
  have hdirectionalShift : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
        (reference n) (refinedCoordinates (mesh n) C.location))
      atTop (nhds D) := by
    simpa only [mesh, reference, C, k,
      platformResidualRefinementAlpha,
      platformResidualRefinementTarget] using! hdirectional.comp hshift
  apply h.normalized_platformResidualSupportingBound_of_variableProductRefinements
    hres hk ha ha2 hthreshold mesh hmesh reference href
    hsumReference hsumDirectional hbaseShift hdirectionalShift
  simpa only [C, k] using! hblocks
theorem normalized_platformResidualSupportingBound_of_positiveContinuumPotential
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus D s : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hs : 0 < s) (hsa : s < platformA)
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold s)
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n))
      atTop (nhds (xPlus - xMinus)))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget
          (h.normalizedResidualConfiguration hres) n))
      atTop (nhds D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) (normalizedMainComponentWidth h) := by
  apply h.normalized_platformResidualSupportingBound_of_canonicalEventuallyPositivePotential
    hres hk ha ha2 hthreshold hs hsa
  · exact eventually_platformResidualRefinement_exteriorLogPotential_pos
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold hsa hlimit
  · exact hbase
  · exact hdirectional
  · exact hblocks
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
theorem normalized_platformResidualSupportingBound_of_concreteSeries
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus D s : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hs : 0 < s) (hsa : s < platformA)
    (hpotential : 0 < platformReferenceExteriorLogPotentialLimit
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold s)
    (hbaseValue :
      2 * ∑' j,
        platformReferenceScaledLagrangeCoefficientLimit
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold (2 * j + 1) = xPlus - xMinus)
    (hdirectionalValue :
      2 * ∑' j,
        platformReferenceScaledLagrangeCoefficientDirectionalLimit
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold (2 * j + 1) = D)
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) (normalizedMainComponentWidth h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hbase := tendsto_inverseWidthSeries_platformResidualRefinement
    C k platformA hk ha ha2 hthreshold hs hsa (by
      simpa only [C, k] using! hpotential)
  rw [show 2 * ∑' j,
      platformReferenceScaledLagrangeCoefficientLimit C k platformA
        hk ha ha2 hthreshold (2 * j + 1) = xPlus - xMinus by
    simpa only [C, k] using! hbaseValue] at hbase
  have hdirectional :=
    tendsto_inverseWidthSeriesDirectional_platformResidualRefinement
      C k platformA hk ha ha2 hthreshold hs hsa (by
        simpa only [C, k] using! hpotential)
  rw [show 2 * ∑' j,
      platformReferenceScaledLagrangeCoefficientDirectionalLimit
        C k platformA hk ha ha2 hthreshold (2 * j + 1) = D by
    simpa only [C, k] using! hdirectionalValue] at hdirectional
  apply h.normalized_platformResidualSupportingBound_of_positiveContinuumPotential
    hres hk ha ha2 hthreshold hs hsa hpotential
  · simpa only [C, k] using! hbase
  · simpa only [C, k] using! hdirectional
  · exact hblocks
theorem normalized_platformResidualSupportingBound_of_concreteSeries_endpoint
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus s endpointLimit : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hxMinus : xMinus < platformA) (hxPlus : xPlus < platformA)
    (hsigmaMinus : 0 ≤ sigmaMinus) (hsigmaPlus : 0 ≤ sigmaPlus)
    (hs : 0 < s) (hsa : s < platformA)
    (hpotential : 0 < platformReferenceExteriorLogPotentialLimit
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold s)
    (hbaseValue :
      2 * ∑' j,
        platformReferenceScaledLagrangeCoefficientLimit
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold (2 * j + 1) = xPlus - xMinus)
    {abelCoefficient : ℕ → ℝ} {abelCoefficientBound : ℝ}
    (habelCoefficientBound :
      RealSequenceBoundedBy abelCoefficient abelCoefficientBound)
    (abelF0 : ℝ) {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda)
    (hEndpointPartialSums : Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N,
        platformAbelEndpointSequence abelCoefficient n)
      atTop (nhds (endpointLimit - abelF0)))
    (hEndpointNonpos : endpointLimit ≤ 0)
    (hdirectionalValue :
      2 * ∑' j,
        platformReferenceScaledLagrangeCoefficientDirectionalLimit
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold (2 * j + 1) =
        platformBoundaryExteriorVariation platformA xMinus xPlus
          sigmaMinus sigmaPlus abelF0 abelCoefficient)
    (hBlockPairing :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        platformBoundaryExteriorVariation platformA xMinus xPlus
            sigmaMinus sigmaPlus abelF0 abelCoefficient +
          endpointAdjointGamma (platformRadius platformA)
            sigmaMinus sigmaPlus (platformRho platformA xMinus)
              (platformRho platformA xPlus) * endpointLimit) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) (normalizedMainComponentWidth h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hblocks :=
    platformResidualTangentBlockSum_le_boundaryExterior_of_endpoint_partialSums
      C hk ha ha2 hthreshold hxMinus hxPlus
      hsigmaMinus hsigmaPlus habelCoefficientBound abelF0 hlambda
      hEndpointPartialSums hEndpointNonpos (by
        simpa only [C, k] using! hBlockPairing)
  apply h.normalized_platformResidualSupportingBound_of_concreteSeries
    hres hk ha ha2 hthreshold hs hsa hpotential hbaseValue
    hdirectionalValue
  simpa only [C, k] using! hblocks
theorem normalized_platformResidualSupportingBound_of_crossingVelocity
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus s : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha1 : 1 ≤ platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hxPlusS : xPlus < s) (hs : 0 < s) (hsa : s < platformA)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold s)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) platformA xPlus)
    (hminusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus ≠ 0)
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        platformReferenceCrossingWidthMaterialVelocity
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold xMinus xPlus) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) (normalizedMainComponentWidth h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hlogBarrier : 0 < platformReferenceExteriorLogPotentialLimit
      C k platformA hk ha ha2 hthreshold s := by
    rw [← platformReferenceExteriorPotentialLimit_eq_logPotentialLimit
      C k platformA hk ha ha2 hthreshold hs]
    simpa only [C, k] using! hbarrier
  have hbaseValue :=
    two_mul_tsum_platformReferenceScaledLagrangeCoefficientLimit_eq_crossingWidth
      C k platformA hk ha ha1 ha2 hthreshold hxPlusS hs hsa
        (by simpa only [C, k] using! hbarrier)
        (by simpa only [C, k] using! hminus)
        (by simpa only [C, k] using! hplus)
  have hdirectionalValue :=
    two_mul_tsum_platformReferenceScaledLagrangeCoefficientDirectionalLimit_eq_crossingVelocity
      C k platformA hk ha ha1 ha2 hthreshold hxPlusS hs hsa
        (by simpa only [C, k] using! hbarrier)
        (by simpa only [C, k] using! hminus)
        (by simpa only [C, k] using! hplus)
        (by simpa only [C, k] using! hminusDerivative)
        (by simpa only [C, k] using! hplusDerivative)
  apply h.normalized_platformResidualSupportingBound_of_concreteSeries
    hres hk ha ha2 hthreshold hs hsa hlogBarrier
  · simpa only [C, k] using! hbaseValue
  · simpa only [C, k] using! hdirectionalValue
  · simpa only [C, k] using! hblocks
theorem normalized_platformResidualSupportingBound_of_crossingVelocity_endpoint
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus s endpointLimit : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha1 : 1 ≤ platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hxPlusS : xPlus < s) (hs : 0 < s) (hsa : s < platformA)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold s)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) platformA xPlus)
    (hminusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus ≠ 0)
    (hsigmaMinus : 0 ≤ sigmaMinus) (hsigmaPlus : 0 ≤ sigmaPlus)
    {abelCoefficient : ℕ → ℝ} {abelCoefficientBound : ℝ}
    (habelCoefficientBound :
      RealSequenceBoundedBy abelCoefficient abelCoefficientBound)
    (abelF0 : ℝ) {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda)
    (hEndpointPartialSums : Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N,
        platformAbelEndpointSequence abelCoefficient n)
      atTop (nhds (endpointLimit - abelF0)))
    (hEndpointNonpos : endpointLimit ≤ 0)
    (hboundaryVelocity :
      platformBoundaryExteriorVariation platformA xMinus xPlus
          sigmaMinus sigmaPlus abelF0 abelCoefficient =
        platformReferenceCrossingWidthMaterialVelocity
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold xMinus xPlus)
    (hBlockPairing :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        platformBoundaryExteriorVariation platformA xMinus xPlus
            sigmaMinus sigmaPlus abelF0 abelCoefficient +
          endpointAdjointGamma (platformRadius platformA)
            sigmaMinus sigmaPlus (platformRho platformA xMinus)
              (platformRho platformA xPlus) * endpointLimit) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) (normalizedMainComponentWidth h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hlogBarrier : 0 < platformReferenceExteriorLogPotentialLimit
      C k platformA hk ha ha2 hthreshold s := by
    rw [← platformReferenceExteriorPotentialLimit_eq_logPotentialLimit
      C k platformA hk ha ha2 hthreshold hs]
    simpa only [C, k] using! hbarrier
  have hbaseValue :=
    two_mul_tsum_platformReferenceScaledLagrangeCoefficientLimit_eq_crossingWidth
      C k platformA hk ha ha1 ha2 hthreshold hxPlusS hs hsa
        (by simpa only [C, k] using! hbarrier)
        (by simpa only [C, k] using! hminus)
        (by simpa only [C, k] using! hplus)
  have hdirectionalCrossing :=
    two_mul_tsum_platformReferenceScaledLagrangeCoefficientDirectionalLimit_eq_crossingVelocity
      C k platformA hk ha ha1 ha2 hthreshold hxPlusS hs hsa
        (by simpa only [C, k] using! hbarrier)
        (by simpa only [C, k] using! hminus)
        (by simpa only [C, k] using! hplus)
        (by simpa only [C, k] using! hminusDerivative)
        (by simpa only [C, k] using! hplusDerivative)
  have hdirectionalValue :
      2 * ∑' j,
          platformReferenceScaledLagrangeCoefficientDirectionalLimit
            C k platformA hk ha ha2 hthreshold (2 * j + 1) =
        platformBoundaryExteriorVariation platformA xMinus xPlus
          sigmaMinus sigmaPlus abelF0 abelCoefficient := by
    rw [hdirectionalCrossing]
    simpa only [C, k] using! hboundaryVelocity.symm
  apply h.normalized_platformResidualSupportingBound_of_concreteSeries_endpoint
    (platformA := platformA) (xMinus := xMinus) (xPlus := xPlus)
    (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus) (s := s)
    (endpointLimit := endpointLimit)
    (abelCoefficient := abelCoefficient)
    (abelCoefficientBound := abelCoefficientBound) (abelF0 := abelF0)
    (lambda := lambda)
    hres hk ha ha2 hthreshold (lt_trans hminus.1 ha) hplus.2.1
      hsigmaMinus hsigmaPlus hs hsa hlogBarrier
  · simpa only [C, k] using! hbaseValue
  · exact habelCoefficientBound
  · exact hlambda
  · exact hEndpointPartialSums
  · exact hEndpointNonpos
  · simpa only [C, k] using! hdirectionalValue
  · simpa only [C, k] using! hBlockPairing
theorem normalized_platformResidualSupportingBound_of_canonicalMaterialCrossingVelocity_endpoint
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus s : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha1 : 1 ≤ platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hxPlusS : xPlus < s) (hs : 0 < s) (hsa : s < platformA)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold s)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) platformA xPlus)
    (hminusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus ≠ 0)
    (hsigmaMinus : 0 ≤
      platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
    (hsigmaPlus : 0 ≤
      platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
    (hBlockPairing :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA xMinus xPlus
          (platformReferenceNegativeCrossingAdjointWeight
            (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h) platformA
            hk ha ha2 hthreshold xMinus)
          (platformReferencePositiveCrossingAdjointWeight
            (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h) platformA
            hk ha ha2 hthreshold xPlus)
          hk ha ha2 hthreshold i ≤
        platformBoundaryExteriorVariation platformA xMinus xPlus
            (platformReferenceNegativeCrossingAdjointWeight
              (h.normalizedResidualConfiguration hres)
              (normalizedEndpointResidualRatio h) platformA
              hk ha ha2 hthreshold xMinus)
            (platformReferencePositiveCrossingAdjointWeight
              (h.normalizedResidualConfiguration hres)
              (normalizedEndpointResidualRatio h) platformA
              hk ha ha2 hthreshold xPlus)
            (platformResidualMaterialMean
              (h.normalizedResidualConfiguration hres)
              (normalizedEndpointResidualRatio h) platformA
              hk ha ha2 hthreshold)
            (platformResidualMaterialCosineCoefficient
              (h.normalizedResidualConfiguration hres)
              (normalizedEndpointResidualRatio h) platformA
              hk ha ha2 hthreshold) +
          endpointAdjointGamma (platformRadius platformA)
              (platformReferenceNegativeCrossingAdjointWeight
                (h.normalizedResidualConfiguration hres)
                (normalizedEndpointResidualRatio h) platformA
                hk ha ha2 hthreshold xMinus)
              (platformReferencePositiveCrossingAdjointWeight
                (h.normalizedResidualConfiguration hres)
                (normalizedEndpointResidualRatio h) platformA
                hk ha ha2 hthreshold xPlus)
              (platformRho platformA xMinus) (platformRho platformA xPlus) *
            platformResidualMaterialField
              (h.normalizedResidualConfiguration hres)
              (normalizedEndpointResidualRatio h) platformA
              hk ha ha2 hthreshold Real.pi) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
      hk ha ha2 hthreshold (xPlus - xMinus)
      (normalizedMainComponentWidth h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  let sigmaMinus := platformReferenceNegativeCrossingAdjointWeight
    C k platformA hk ha ha2 hthreshold xMinus
  let sigmaPlus := platformReferencePositiveCrossingAdjointWeight
    C k platformA hk ha ha2 hthreshold xPlus
  let coefficient := platformResidualMaterialCosineCoefficient
    C k platformA hk ha ha2 hthreshold
  let f0 := platformResidualMaterialMean C k platformA
    hk ha ha2 hthreshold
  let endpointLimit := platformResidualMaterialField C k platformA
    hk ha ha2 hthreshold Real.pi
  have hblocksBoundary :=
    platformResidualTangentBlockSum_le_boundaryExterior_of_endpoint_limit
      C hk ha ha2 hthreshold (lt_trans hminus.1 ha) hplus.2.1
      (by simpa only [C, k, sigmaMinus] using! hsigmaMinus)
      (by simpa only [C, k, sigmaPlus] using! hsigmaPlus)
      (platformResidualMaterialCosineCoefficient_bounded
        C k platformA hk ha ha2 hthreshold)
      f0 canonicalAbelParameter_isInteriorApproach
      (by
        simpa only [coefficient, f0, endpointLimit] using!
          tendsto_platformResidualMaterialAbelEndpoint_canonical
            C k platformA hk ha ha2 hthreshold)
      (by
        simpa only [endpointLimit] using!
          platformResidualMaterialField_pi_nonpos
            C k platformA hk ha ha2 hthreshold)
      (by simpa only [C, k, sigmaMinus, sigmaPlus, coefficient, f0,
        endpointLimit] using! hBlockPairing)
  have hboundaryVelocity :=
    platformBoundaryExteriorVariation_material_eq_crossingWidthMaterialVelocity
      C k platformA hk ha ha2 hthreshold (lt_trans hminus.1 ha) hplus.2.1
      (by simpa only [C, k] using! hminusDerivative)
      (by simpa only [C, k] using! hplusDerivative)
  have hblocksVelocity :
      ∑ i, platformResidualTangentBlockTerm C k platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
        platformReferenceCrossingWidthMaterialVelocity C k platformA
          hk ha ha2 hthreshold xMinus xPlus := by
    rw [← hboundaryVelocity]
    simpa only [coefficient, f0] using! hblocksBoundary
  apply h.normalized_platformResidualSupportingBound_of_crossingVelocity
    hres hk ha ha1 ha2 hthreshold hxPlusS hs hsa hbarrier
      hminus hplus hminusDerivative hplusDerivative
  simpa only [C, k, sigmaMinus, sigmaPlus] using! hblocksVelocity
end EndpointNormalizationHypotheses
end
end Erdos1038
end
