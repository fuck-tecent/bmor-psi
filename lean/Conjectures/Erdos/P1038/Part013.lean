import Conjectures.Erdos.P1038.Part013B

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
def prefactorLower_112 : Rat := -2370001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_112 : UniformLower (data ⟨112, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_112 := by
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
def penaltyLower_112 : Rat := 1959999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_112 : UniformLower (data ⟨112, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_112 := by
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
def qOuter_112 : RatInterval :=
  ⟨2972316306902 / 1000000000000,
    2987010368230 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_112 : EvalEnclosed
    (data ⟨112, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_112 := by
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
def rOuter_112 : RatInterval :=
  ⟨1600787027360 / 1000000000000,
    1661741895062 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_112 : EvalEnclosed
    (data ⟨112, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_112 := by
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
def gapUpper_112 : Rat := -520339464717 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_112 : EndpointGapPrice qOuter_112 rOuter_112 gapUpper_112 := by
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
def sincGapLower_112 : Rat := 269999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_112 : UniformLower (data ⟨112, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_112 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_112) (rOuter := rOuter_112)
      (gapUpper := gapUpper_112)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_112
  · exact rEnclosed_112
  · exact gapUpperCheck_112
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk112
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
theorem raw_112 : RawChecks (data ⟨112, by decide⟩) := by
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
      (prefactorLower := prefactorLower_112)
      (qCorrectionLower := cap300CorrectionLower)
      (rCorrectionLower := cap168CorrectionLower)
      (penaltyLower := penaltyLower_112)
      (sincGapLower := sincGapLower_112)
    · exact prefactor_112
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨112, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (300 / 100)) piE)
        cap300CorrectionLower
      exact cap300Correction (data ⟨112, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨112, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (168 / 100)) piE)
        cap168CorrectionLower
      exact cap168Correction (data ⟨112, by decide⟩)
    · exact penalty_112
    · exact sincGap_112
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_112) (rBox := rOuter_112)
    (pLower := penaltyLower_112)
    penalty_112 qEnclosed_112 rEnclosed_112
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk112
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
def cap299CorrectionLower : Rat := 40796834061 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap299CorrectionGlobal : EvalLower correctionBoxes
    (correctionE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (299 / 100)) cap299CorrectionLower := by
  exact evalLower_of_check (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap299Correction (d : Data) : EvalLower d.boxes
    (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (.rat (299 / 100)) piE)
    cap299CorrectionLower :=
  evalLower_correctionE_of_global d cap299CorrectionGlobal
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
def prefactorLower_113 : Rat := -2360001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_113 : UniformLower (data ⟨113, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_113 := by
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
def penaltyLower_113 : Rat := 1959999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_113 : UniformLower (data ⟨113, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_113 := by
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
def qOuter_113 : RatInterval :=
  ⟨2971312405940 / 1000000000000,
    2985996651381 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_113 : EvalEnclosed
    (data ⟨113, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_113 := by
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
def rOuter_113 : RatInterval :=
  ⟨1601276754840 / 1000000000000,
    1661927944155 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_113 : EvalEnclosed
    (data ⟨113, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_113 := by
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
def gapUpper_113 : Rat := -520023177857 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_113 : EndpointGapPrice qOuter_113 rOuter_113 gapUpper_113 := by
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
def sincGapLower_113 : Rat := 269999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_113 : UniformLower (data ⟨113, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_113 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_113) (rOuter := rOuter_113)
      (gapUpper := gapUpper_113)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_113
  · exact rEnclosed_113
  · exact gapUpperCheck_113
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk113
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
theorem raw_113 : RawChecks (data ⟨113, by decide⟩) := by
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
      (prefactorLower := prefactorLower_113)
      (qCorrectionLower := cap299CorrectionLower)
      (rCorrectionLower := cap168CorrectionLower)
      (penaltyLower := penaltyLower_113)
      (sincGapLower := sincGapLower_113)
    · exact prefactor_113
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨113, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (299 / 100)) piE)
        cap299CorrectionLower
      exact cap299Correction (data ⟨113, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨113, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (168 / 100)) piE)
        cap168CorrectionLower
      exact cap168Correction (data ⟨113, by decide⟩)
    · exact penalty_113
    · exact sincGap_113
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_113) (rBox := rOuter_113)
    (pLower := penaltyLower_113)
    penalty_113 qEnclosed_113 rEnclosed_113
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk113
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
def prefactorLower_114 : Rat := -2360001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_114 : UniformLower (data ⟨114, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_114 := by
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
def penaltyLower_114 : Rat := 1949999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_114 : UniformLower (data ⟨114, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_114 := by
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
def qOuter_114 : RatInterval :=
  ⟨2970306786613 / 1000000000000,
    2984981202612 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_114 : EvalEnclosed
    (data ⟨114, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_114 := by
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
def rOuter_114 : RatInterval :=
  ⟨1601765385378 / 1000000000000,
    1662115714998 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_114 : EvalEnclosed
    (data ⟨114, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_114 := by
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
def gapUpper_114 : Rat := -519704364535 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_114 : EndpointGapPrice qOuter_114 rOuter_114 gapUpper_114 := by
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
def sincGapLower_114 : Rat := 269999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_114 : UniformLower (data ⟨114, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_114 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_114) (rOuter := rOuter_114)
      (gapUpper := gapUpper_114)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_114
  · exact rEnclosed_114
  · exact gapUpperCheck_114
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk114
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
theorem raw_114 : RawChecks (data ⟨114, by decide⟩) := by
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
      (prefactorLower := prefactorLower_114)
      (qCorrectionLower := cap299CorrectionLower)
      (rCorrectionLower := cap168CorrectionLower)
      (penaltyLower := penaltyLower_114)
      (sincGapLower := sincGapLower_114)
    · exact prefactor_114
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨114, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (299 / 100)) piE)
        cap299CorrectionLower
      exact cap299Correction (data ⟨114, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨114, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (168 / 100)) piE)
        cap168CorrectionLower
      exact cap168Correction (data ⟨114, by decide⟩)
    · exact penalty_114
    · exact sincGap_114
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_114) (rBox := rOuter_114)
    (pLower := penaltyLower_114)
    penalty_114 qEnclosed_114 rEnclosed_114
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk114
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
def prefactorLower_115 : Rat := -2360001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_115 : UniformLower (data ⟨115, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_115 := by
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
def penaltyLower_115 : Rat := 1949999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_115 : UniformLower (data ⟨115, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_115 := by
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
def qOuter_115 : RatInterval :=
  ⟨2969299452467 / 1000000000000,
    2983964025521 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_115 : EvalEnclosed
    (data ⟨115, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_115 := by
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
def rOuter_115 : RatInterval :=
  ⟨1602252931876 / 1000000000000,
    1662305193634 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_115 : EvalEnclosed
    (data ⟨115, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_115 := by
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
def gapUpper_115 : Rat := -519383040094 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_115 : EndpointGapPrice qOuter_115 rOuter_115 gapUpper_115 := by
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
def sincGapLower_115 : Rat := 268999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_115 : UniformLower (data ⟨115, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_115 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_115) (rOuter := rOuter_115)
      (gapUpper := gapUpper_115)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_115
  · exact rEnclosed_115
  · exact gapUpperCheck_115
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk115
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
theorem raw_115 : RawChecks (data ⟨115, by decide⟩) := by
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
      (prefactorLower := prefactorLower_115)
      (qCorrectionLower := cap299CorrectionLower)
      (rCorrectionLower := cap168CorrectionLower)
      (penaltyLower := penaltyLower_115)
      (sincGapLower := sincGapLower_115)
    · exact prefactor_115
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨115, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (299 / 100)) piE)
        cap299CorrectionLower
      exact cap299Correction (data ⟨115, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨115, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (168 / 100)) piE)
        cap168CorrectionLower
      exact cap168Correction (data ⟨115, by decide⟩)
    · exact penalty_115
    · exact sincGap_115
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_115) (rBox := rOuter_115)
    (pLower := penaltyLower_115)
    penalty_115 qEnclosed_115 rEnclosed_115
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk115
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
def prefactorLower_116 : Rat := -2360001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_116 : UniformLower (data ⟨116, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_116 := by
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
def penaltyLower_116 : Rat := 1949999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_116 : UniformLower (data ⟨116, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_116 := by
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
def qOuter_116 : RatInterval :=
  ⟨2968290407051 / 1000000000000,
    2982945123708 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_116 : EvalEnclosed
    (data ⟨116, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_116 := by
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
def rOuter_116 : RatInterval :=
  ⟨1602739407225 / 1000000000000,
    1662496366160 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_116 : EvalEnclosed
    (data ⟨116, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_116 := by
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
def gapUpper_116 : Rat := -519059220775 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_116 : EndpointGapPrice qOuter_116 rOuter_116 gapUpper_116 := by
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
def sincGapLower_116 : Rat := 268999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_116 : UniformLower (data ⟨116, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_116 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_116) (rOuter := rOuter_116)
      (gapUpper := gapUpper_116)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_116
  · exact rEnclosed_116
  · exact gapUpperCheck_116
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk116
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
theorem raw_116 : RawChecks (data ⟨116, by decide⟩) := by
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
      (prefactorLower := prefactorLower_116)
      (qCorrectionLower := cap299CorrectionLower)
      (rCorrectionLower := cap168CorrectionLower)
      (penaltyLower := penaltyLower_116)
      (sincGapLower := sincGapLower_116)
    · exact prefactor_116
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨116, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (299 / 100)) piE)
        cap299CorrectionLower
      exact cap299Correction (data ⟨116, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨116, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (168 / 100)) piE)
        cap168CorrectionLower
      exact cap168Correction (data ⟨116, by decide⟩)
    · exact penalty_116
    · exact sincGap_116
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_116) (rBox := rOuter_116)
    (pLower := penaltyLower_116)
    penalty_116 qEnclosed_116 rEnclosed_116
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk116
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
def prefactorLower_117 : Rat := -2350001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_117 : UniformLower (data ⟨117, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_117 := by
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
def penaltyLower_117 : Rat := 1939999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_117 : UniformLower (data ⟨117, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_117 := by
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
def qOuter_117 : RatInterval :=
  ⟨2967279653919 / 1000000000000,
    2981924500779 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_117 : EvalEnclosed
    (data ⟨117, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_117 := by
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
def rOuter_117 : RatInterval :=
  ⟨1603224824303 / 1000000000000,
    1662689218737 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_117 : EvalEnclosed
    (data ⟨117, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_117 := by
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
def gapUpper_117 : Rat := -518732921139 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_117 : EndpointGapPrice qOuter_117 rOuter_117 gapUpper_117 := by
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
def sincGapLower_117 : Rat := 268999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_117 : UniformLower (data ⟨117, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_117 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_117) (rOuter := rOuter_117)
      (gapUpper := gapUpper_117)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_117
  · exact rEnclosed_117
  · exact gapUpperCheck_117
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk117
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
theorem raw_117 : RawChecks (data ⟨117, by decide⟩) := by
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
      (prefactorLower := prefactorLower_117)
      (qCorrectionLower := cap299CorrectionLower)
      (rCorrectionLower := cap168CorrectionLower)
      (penaltyLower := penaltyLower_117)
      (sincGapLower := sincGapLower_117)
    · exact prefactor_117
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨117, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (299 / 100)) piE)
        cap299CorrectionLower
      exact cap299Correction (data ⟨117, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨117, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (168 / 100)) piE)
        cap168CorrectionLower
      exact cap168Correction (data ⟨117, by decide⟩)
    · exact penalty_117
    · exact sincGap_117
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_117) (rBox := rOuter_117)
    (pLower := penaltyLower_117)
    penalty_117 qEnclosed_117 rEnclosed_117
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk117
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
def prefactorLower_118 : Rat := -2350001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_118 : UniformLower (data ⟨118, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_118 := by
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
def penaltyLower_118 : Rat := 1939999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_118 : UniformLower (data ⟨118, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_118 := by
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
def qOuter_118 : RatInterval :=
  ⟨2966267196628 / 1000000000000,
    2980902160344 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_118 : EvalEnclosed
    (data ⟨118, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_118 := by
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
def rOuter_118 : RatInterval :=
  ⟨1603709195967 / 1000000000000,
    1662883737588 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_118 : EvalEnclosed
    (data ⟨118, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_118 := by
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
def gapUpper_118 : Rat := -518404157359 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_118 : EndpointGapPrice qOuter_118 rOuter_118 gapUpper_118 := by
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
def sincGapLower_118 : Rat := 267999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_118 : UniformLower (data ⟨118, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_118 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_118) (rOuter := rOuter_118)
      (gapUpper := gapUpper_118)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_118
  · exact rEnclosed_118
  · exact gapUpperCheck_118
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk118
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
theorem raw_118 : RawChecks (data ⟨118, by decide⟩) := by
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
      (prefactorLower := prefactorLower_118)
      (qCorrectionLower := cap299CorrectionLower)
      (rCorrectionLower := cap168CorrectionLower)
      (penaltyLower := penaltyLower_118)
      (sincGapLower := sincGapLower_118)
    · exact prefactor_118
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨118, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (299 / 100)) piE)
        cap299CorrectionLower
      exact cap299Correction (data ⟨118, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨118, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (168 / 100)) piE)
        cap168CorrectionLower
      exact cap168Correction (data ⟨118, by decide⟩)
    · exact penalty_118
    · exact sincGap_118
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_118) (rBox := rOuter_118)
    (pLower := penaltyLower_118)
    penalty_118 qEnclosed_118 rEnclosed_118
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk118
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
def prefactorLower_119 : Rat := -2350001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_119 : UniformLower (data ⟨119, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_119 := by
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
def penaltyLower_119 : Rat := 1939999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_119 : UniformLower (data ⟨119, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_119 := by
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
def qOuter_119 : RatInterval :=
  ⟨2965253038739 / 1000000000000,
    2979878106016 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_119 : EvalEnclosed
    (data ⟨119, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_119 := by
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
def rOuter_119 : RatInterval :=
  ⟨1604192535049 / 1000000000000,
    1663079909008 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_119 : EvalEnclosed
    (data ⟨119, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_119 := by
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
def gapUpper_119 : Rat := -518072944411 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_119 : EndpointGapPrice qOuter_119 rOuter_119 gapUpper_119 := by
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
def sincGapLower_119 : Rat := 267999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_119 : UniformLower (data ⟨119, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_119 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_119) (rOuter := rOuter_119)
      (gapUpper := gapUpper_119)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_119
  · exact rEnclosed_119
  · exact gapUpperCheck_119
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk119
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
theorem raw_119 : RawChecks (data ⟨119, by decide⟩) := by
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
      (prefactorLower := prefactorLower_119)
      (qCorrectionLower := cap299CorrectionLower)
      (rCorrectionLower := cap168CorrectionLower)
      (penaltyLower := penaltyLower_119)
      (sincGapLower := sincGapLower_119)
    · exact prefactor_119
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨119, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (299 / 100)) piE)
        cap299CorrectionLower
      exact cap299Correction (data ⟨119, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨119, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (168 / 100)) piE)
        cap168CorrectionLower
      exact cap168Correction (data ⟨119, by decide⟩)
    · exact penalty_119
    · exact sincGap_119
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_119) (rBox := rOuter_119)
    (pLower := penaltyLower_119)
    penalty_119 qEnclosed_119 rEnclosed_119
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk119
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
def prefactorLower_120 : Rat := -2340001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_120 : UniformLower (data ⟨120, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_120 := by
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
def penaltyLower_120 : Rat := 1929999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_120 : UniformLower (data ⟨120, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_120 := by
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
def qOuter_120 : RatInterval :=
  ⟨2964237183817 / 1000000000000,
    2978852341410 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_120 : EvalEnclosed
    (data ⟨120, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_120 := by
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
def rOuter_120 : RatInterval :=
  ⟨1604674854351 / 1000000000000,
    1663277719364 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_120 : EvalEnclosed
    (data ⟨120, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_120 := by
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
def gapUpper_120 : Rat := -517739297468 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_120 : EndpointGapPrice qOuter_120 rOuter_120 gapUpper_120 := by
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
def sincGapLower_120 : Rat := 267999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_120 : UniformLower (data ⟨120, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_120 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_120) (rOuter := rOuter_120)
      (gapUpper := gapUpper_120)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_120
  · exact rEnclosed_120
  · exact gapUpperCheck_120
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk120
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
theorem raw_120 : RawChecks (data ⟨120, by decide⟩) := by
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
      (prefactorLower := prefactorLower_120)
      (qCorrectionLower := cap299CorrectionLower)
      (rCorrectionLower := cap168CorrectionLower)
      (penaltyLower := penaltyLower_120)
      (sincGapLower := sincGapLower_120)
    · exact prefactor_120
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨120, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (299 / 100)) piE)
        cap299CorrectionLower
      exact cap299Correction (data ⟨120, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨120, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (168 / 100)) piE)
        cap168CorrectionLower
      exact cap168Correction (data ⟨120, by decide⟩)
    · exact penalty_120
    · exact sincGap_120
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_120) (rBox := rOuter_120)
    (pLower := penaltyLower_120)
    penalty_120 qEnclosed_120 rEnclosed_120
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk120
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
def prefactorLower_121 : Rat := -2340001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_121 : UniformLower (data ⟨121, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_121 := by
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
def penaltyLower_121 : Rat := 1929999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_121 : UniformLower (data ⟨121, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_121 := by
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
def qOuter_121 : RatInterval :=
  ⟨2963219635431 / 1000000000000,
    2977824870149 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_121 : EvalEnclosed
    (data ⟨121, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_121 := by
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
def rOuter_121 : RatInterval :=
  ⟨1605156166642 / 1000000000000,
    1663477155101 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_121 : EvalEnclosed
    (data ⟨121, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_121 := by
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
def gapUpper_121 : Rat := -517403231416 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_121 : EndpointGapPrice qOuter_121 rOuter_121 gapUpper_121 := by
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
def sincGapLower_121 : Rat := 266999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_121 : UniformLower (data ⟨121, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_121 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_121) (rOuter := rOuter_121)
      (gapUpper := gapUpper_121)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_121
  · exact rEnclosed_121
  · exact gapUpperCheck_121
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
