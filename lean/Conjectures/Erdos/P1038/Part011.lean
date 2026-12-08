import Conjectures.Erdos.P1038.Part011B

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
def prefactorLower_058 : Rat := -2520001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_058 : UniformLower (data ⟨58, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_058 := by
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
def penaltyLower_058 : Rat := 2139999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_058 : UniformLower (data ⟨58, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_058 := by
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
def qOuter_058 : RatInterval :=
  ⟨3023878593430 / 1000000000000,
    3039081156518 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_058 : EvalEnclosed
    (data ⟨58, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_058 := by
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
def rOuter_058 : RatInterval :=
  ⟨1572388631716 / 1000000000000,
    1654628373756 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_058 : EvalEnclosed
    (data ⟨58, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_058 := by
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
def gapUpper_058 : Rat := -533266923167 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_058 : EndpointGapPrice qOuter_058 rOuter_058 gapUpper_058 := by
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
def sincGapLower_058 : Rat := 283999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_058 : UniformLower (data ⟨58, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_058 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_058) (rOuter := rOuter_058)
      (gapUpper := gapUpper_058)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_058
  · exact rEnclosed_058
  · exact gapUpperCheck_058
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk58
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
theorem raw_058 : RawChecks (data ⟨58, by decide⟩) := by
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
      (prefactorLower := prefactorLower_058)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_058)
      (sincGapLower := sincGapLower_058)
    · exact prefactor_058
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨58, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨58, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨58, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨58, by decide⟩)
    · exact penalty_058
    · exact sincGap_058
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_058) (rBox := rOuter_058)
    (pLower := penaltyLower_058)
    penalty_058 qEnclosed_058 rEnclosed_058
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk58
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
def prefactorLower_059 : Rat := -2520001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_059 : UniformLower (data ⟨59, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_059 := by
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
def penaltyLower_059 : Rat := 2139999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_059 : UniformLower (data ⟨59, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_059 := by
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
def qOuter_059 : RatInterval :=
  ⟨3022972628439 / 1000000000000,
    3038166183829 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_059 : EvalEnclosed
    (data ⟨59, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_059 := by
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
def rOuter_059 : RatInterval :=
  ⟨1572953627648 / 1000000000000,
    1654702169732 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_059 : EvalEnclosed
    (data ⟨59, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_059 := by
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
def gapUpper_059 : Rat := -533107207536 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_059 : EndpointGapPrice qOuter_059 rOuter_059 gapUpper_059 := by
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
def sincGapLower_059 : Rat := 283999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_059 : UniformLower (data ⟨59, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_059 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_059) (rOuter := rOuter_059)
      (gapUpper := gapUpper_059)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_059
  · exact rEnclosed_059
  · exact gapUpperCheck_059
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk59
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
theorem raw_059 : RawChecks (data ⟨59, by decide⟩) := by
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
      (prefactorLower := prefactorLower_059)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_059)
      (sincGapLower := sincGapLower_059)
    · exact prefactor_059
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨59, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨59, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨59, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨59, by decide⟩)
    · exact penalty_059
    · exact sincGap_059
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_059) (rBox := rOuter_059)
    (pLower := penaltyLower_059)
    penalty_059 qEnclosed_059 rEnclosed_059
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk59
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
def prefactorLower_060 : Rat := -2520001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_060 : UniformLower (data ⟨60, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_060 := by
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
def penaltyLower_060 : Rat := 2129999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_060 : UniformLower (data ⟨60, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_060 := by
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
def qOuter_060 : RatInterval :=
  ⟨3022064760306 / 1000000000000,
    3037249291689 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_060 : EvalEnclosed
    (data ⟨60, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_060 := by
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
def rOuter_060 : RatInterval :=
  ⟨1573517070732 / 1000000000000,
    1654778296343 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_060 : EvalEnclosed
    (data ⟨60, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_060 := by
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
def gapUpper_060 : Rat := -532944360436 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_060 : EndpointGapPrice qOuter_060 rOuter_060 gapUpper_060 := by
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
def sincGapLower_060 : Rat := 283999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_060 : UniformLower (data ⟨60, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_060 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_060) (rOuter := rOuter_060)
      (gapUpper := gapUpper_060)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_060
  · exact rEnclosed_060
  · exact gapUpperCheck_060
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk60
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
theorem raw_060 : RawChecks (data ⟨60, by decide⟩) := by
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
      (prefactorLower := prefactorLower_060)
      (qCorrectionLower := cap305CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_060)
      (sincGapLower := sincGapLower_060)
    · exact prefactor_060
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨60, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (305 / 100)) piE)
        cap305CorrectionLower
      exact cap305Correction (data ⟨60, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨60, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨60, by decide⟩)
    · exact penalty_060
    · exact sincGap_060
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_060) (rBox := rOuter_060)
    (pLower := penaltyLower_060)
    penalty_060 qEnclosed_060 rEnclosed_060
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk60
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
def cap304CorrectionLower : Rat := 27202136591 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap304CorrectionGlobal : EvalLower correctionBoxes
    (correctionE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (304 / 100)) cap304CorrectionLower := by
  exact evalLower_of_check (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cap304Correction (d : Data) : EvalLower d.boxes
    (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
      scalarFourierTerms (.rat (304 / 100)) piE)
    cap304CorrectionLower :=
  evalLower_correctionE_of_global d cap304CorrectionGlobal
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
def prefactorLower_061 : Rat := -2510001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_061 : UniformLower (data ⟨61, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_061 := by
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
def penaltyLower_061 : Rat := 2129999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_061 : UniformLower (data ⟨61, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_061 := by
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
def qOuter_061 : RatInterval :=
  ⟨3021154992320 / 1000000000000,
    3036330483436 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_061 : EvalEnclosed
    (data ⟨61, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_061 := by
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
def rOuter_061 : RatInterval :=
  ⟨1574078959527 / 1000000000000,
    1654856750050 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_061 : EvalEnclosed
    (data ⟨61, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_061 := by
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
def gapUpper_061 : Rat := -532778382191 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_061 : EndpointGapPrice qOuter_061 rOuter_061 gapUpper_061 := by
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
def sincGapLower_061 : Rat := 282999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_061 : UniformLower (data ⟨61, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_061 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_061) (rOuter := rOuter_061)
      (gapUpper := gapUpper_061)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_061
  · exact rEnclosed_061
  · exact gapUpperCheck_061
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk61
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
theorem raw_061 : RawChecks (data ⟨61, by decide⟩) := by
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
      (prefactorLower := prefactorLower_061)
      (qCorrectionLower := cap304CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_061)
      (sincGapLower := sincGapLower_061)
    · exact prefactor_061
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨61, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (304 / 100)) piE)
        cap304CorrectionLower
      exact cap304Correction (data ⟨61, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨61, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨61, by decide⟩)
    · exact penalty_061
    · exact sincGap_061
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_061) (rBox := rOuter_061)
    (pLower := penaltyLower_061)
    penalty_061 qEnclosed_061 rEnclosed_061
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk61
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
def prefactorLower_062 : Rat := -2510001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_062 : UniformLower (data ⟨62, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_062 := by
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
def penaltyLower_062 : Rat := 2129999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_062 : UniformLower (data ⟨62, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_062 := by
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
def qOuter_062 : RatInterval :=
  ⟨3020243327772 / 1000000000000,
    3035409762414 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_062 : EvalEnclosed
    (data ⟨62, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_062 := by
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
def rOuter_062 : RatInterval :=
  ⟨1574639293156 / 1000000000000,
    1654937526847 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_062 : EvalEnclosed
    (data ⟨62, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_062 := by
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
def gapUpper_062 : Rat := -532609275517 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_062 : EndpointGapPrice qOuter_062 rOuter_062 gapUpper_062 := by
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
def sincGapLower_062 : Rat := 282999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_062 : UniformLower (data ⟨62, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_062 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_062) (rOuter := rOuter_062)
      (gapUpper := gapUpper_062)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_062
  · exact rEnclosed_062
  · exact gapUpperCheck_062
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk62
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
theorem raw_062 : RawChecks (data ⟨62, by decide⟩) := by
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
      (prefactorLower := prefactorLower_062)
      (qCorrectionLower := cap304CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_062)
      (sincGapLower := sincGapLower_062)
    · exact prefactor_062
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨62, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (304 / 100)) piE)
        cap304CorrectionLower
      exact cap304Correction (data ⟨62, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨62, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨62, by decide⟩)
    · exact penalty_062
    · exact sincGap_062
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_062) (rBox := rOuter_062)
    (pLower := penaltyLower_062)
    penalty_062 qEnclosed_062 rEnclosed_062
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk62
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
def prefactorLower_063 : Rat := -2510001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_063 : UniformLower (data ⟨63, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_063 := by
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
def penaltyLower_063 : Rat := 2119999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_063 : UniformLower (data ⟨63, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_063 := by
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
def qOuter_063 : RatInterval :=
  ⟨3019329769962 / 1000000000000,
    3034487131970 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_063 : EvalEnclosed
    (data ⟨63, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_063 := by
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
def rOuter_063 : RatInterval :=
  ⟨1575198071302 / 1000000000000,
    1655020622261 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_063 : EvalEnclosed
    (data ⟨63, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_063 := by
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
def gapUpper_063 : Rat := -532437042222 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_063 : EndpointGapPrice qOuter_063 rOuter_063 gapUpper_063 := by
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
def sincGapLower_063 : Rat := 282999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_063 : UniformLower (data ⟨63, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_063 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_063) (rOuter := rOuter_063)
      (gapUpper := gapUpper_063)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_063
  · exact rEnclosed_063
  · exact gapUpperCheck_063
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk63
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
theorem raw_063 : RawChecks (data ⟨63, by decide⟩) := by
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
      (prefactorLower := prefactorLower_063)
      (qCorrectionLower := cap304CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_063)
      (sincGapLower := sincGapLower_063)
    · exact prefactor_063
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨63, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (304 / 100)) piE)
        cap304CorrectionLower
      exact cap304Correction (data ⟨63, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨63, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨63, by decide⟩)
    · exact penalty_063
    · exact sincGap_063
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_063) (rBox := rOuter_063)
    (pLower := penaltyLower_063)
    penalty_063 qEnclosed_063 rEnclosed_063
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk63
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
def prefactorLower_064 : Rat := -2510001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_064 : UniformLower (data ⟨64, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_064 := by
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
def penaltyLower_064 : Rat := 2119999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_064 : UniformLower (data ⟨64, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_064 := by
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
def qOuter_064 : RatInterval :=
  ⟨3018414322195 / 1000000000000,
    3033562595459 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_064 : EvalEnclosed
    (data ⟨64, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_064 := by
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
def rOuter_064 : RatInterval :=
  ⟨1575755294204 / 1000000000000,
    1655106031362 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_064 : EvalEnclosed
    (data ⟨64, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_064 := by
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
def gapUpper_064 : Rat := -532261685208 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_064 : EndpointGapPrice qOuter_064 rOuter_064 gapUpper_064 := by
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
def sincGapLower_064 : Rat := 282999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_064 : UniformLower (data ⟨64, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_064 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_064) (rOuter := rOuter_064)
      (gapUpper := gapUpper_064)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_064
  · exact rEnclosed_064
  · exact gapUpperCheck_064
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk64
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
theorem raw_064 : RawChecks (data ⟨64, by decide⟩) := by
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
      (prefactorLower := prefactorLower_064)
      (qCorrectionLower := cap304CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_064)
      (sincGapLower := sincGapLower_064)
    · exact prefactor_064
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨64, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (304 / 100)) piE)
        cap304CorrectionLower
      exact cap304Correction (data ⟨64, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨64, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨64, by decide⟩)
    · exact penalty_064
    · exact sincGap_064
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_064) (rBox := rOuter_064)
    (pLower := penaltyLower_064)
    penalty_064 qEnclosed_064 rEnclosed_064
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk64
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
def prefactorLower_065 : Rat := -2500001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_065 : UniformLower (data ⟨65, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_065 := by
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
def penaltyLower_065 : Rat := 2119999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_065 : UniformLower (data ⟨65, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_065 := by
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
def qOuter_065 : RatInterval :=
  ⟨3017496987779 / 1000000000000,
    3032636156241 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_065 : EvalEnclosed
    (data ⟨65, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_065 := by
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
def rOuter_065 : RatInterval :=
  ⟨1576310962646 / 1000000000000,
    1655193748763 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_065 : EvalEnclosed
    (data ⟨65, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_065 := by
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
def gapUpper_065 : Rat := -532083207978 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_065 : EndpointGapPrice qOuter_065 rOuter_065 gapUpper_065 := by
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
def sincGapLower_065 : Rat := 282999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_065 : UniformLower (data ⟨65, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_065 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_065) (rOuter := rOuter_065)
      (gapUpper := gapUpper_065)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_065
  · exact rEnclosed_065
  · exact gapUpperCheck_065
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk65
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
theorem raw_065 : RawChecks (data ⟨65, by decide⟩) := by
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
      (prefactorLower := prefactorLower_065)
      (qCorrectionLower := cap304CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_065)
      (sincGapLower := sincGapLower_065)
    · exact prefactor_065
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨65, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (304 / 100)) piE)
        cap304CorrectionLower
      exact cap304Correction (data ⟨65, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨65, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨65, by decide⟩)
    · exact penalty_065
    · exact sincGap_065
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_065) (rBox := rOuter_065)
    (pLower := penaltyLower_065)
    penalty_065 qEnclosed_065 rEnclosed_065
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk65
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
def prefactorLower_066 : Rat := -2500001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_066 : UniformLower (data ⟨66, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_066 := by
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
def penaltyLower_066 : Rat := 2119999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_066 : UniformLower (data ⟨66, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_066 := by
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
def qOuter_066 : RatInterval :=
  ⟨3016577770030 / 1000000000000,
    3031707817681 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_066 : EvalEnclosed
    (data ⟨66, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_066 := by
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
def rOuter_066 : RatInterval :=
  ⟨1576865077950 / 1000000000000,
    1655283768634 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_066 : EvalEnclosed
    (data ⟨66, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_066 := by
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
def gapUpper_066 : Rat := -531901614387 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_066 : EndpointGapPrice qOuter_066 rOuter_066 gapUpper_066 := by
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
def sincGapLower_066 : Rat := 281999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_066 : UniformLower (data ⟨66, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_066 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_066) (rOuter := rOuter_066)
      (gapUpper := gapUpper_066)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_066
  · exact rEnclosed_066
  · exact gapUpperCheck_066
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
section
namespace Erdos1038.HighKPlatformAffineTableChunk66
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
theorem raw_066 : RawChecks (data ⟨66, by decide⟩) := by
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
      (prefactorLower := prefactorLower_066)
      (qCorrectionLower := cap304CorrectionLower)
      (rCorrectionLower := cap167CorrectionLower)
      (penaltyLower := penaltyLower_066)
      (sincGapLower := sincGapLower_066)
    · exact prefactor_066
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨66, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (304 / 100)) piE)
        cap304CorrectionLower
      exact cap304Correction (data ⟨66, by decide⟩)
    · apply uniformLower_of_evalLower
      change EvalLower (data ⟨66, by decide⟩).boxes
        (circleCorrectionLowerE scalarLogTerms scalarTrigDoubles
          scalarFourierTerms (.rat (167 / 100)) piE)
        cap167CorrectionLower
      exact cap167Correction (data ⟨66, by decide⟩)
    · exact penalty_066
    · exact sincGap_066
    · decide +kernel
  exact uniformPenaltyProduct_of_components
    (qBox := qOuter_066) (rBox := rOuter_066)
    (pLower := penaltyLower_066)
    penalty_066 qEnclosed_066 rEnclosed_066
    (by decide +kernel)
end Erdos1038.HighKPlatformAffineTableChunk66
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
def prefactorLower_067 : Rat := -2500001 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem prefactor_067 : UniformLower (data ⟨67, by decide⟩).boxes
    (prefactorE scalarLogTerms scalarSqrtSteps .affine)
    prefactorLower_067 := by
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
def penaltyLower_067 : Rat := 2109999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem penalty_067 : UniformLower (data ⟨67, by decide⟩).boxes
    (penaltyQuotientE scalarLogTerms scalarSqrtSteps .affine)
    penaltyLower_067 := by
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
def qOuter_067 : RatInterval :=
  ⟨3015656672269 / 1000000000000,
    3030777583151 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem qEnclosed_067 : EvalEnclosed
    (data ⟨67, by decide⟩).boxes
    (qmaxE scalarSqrtSteps .affine) qOuter_067 := by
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
def rOuter_067 : RatInterval :=
  ⟨1577417641968 / 1000000000000,
    1655376084703 / 1000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rEnclosed_067 : EvalEnclosed
    (data ⟨67, by decide⟩).boxes
    (rmaxE scalarSqrtSteps .affine) rOuter_067 := by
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
def gapUpper_067 : Rat := -531716908882 / 1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem gapUpperCheck_067 : EndpointGapPrice qOuter_067 rOuter_067 gapUpper_067 := by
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
def sincGapLower_067 : Rat := 281999 / 1000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sincGap_067 : UniformLower (data ⟨67, by decide⟩).boxes
    (sincGapSquareE scalarSqrtSteps scalarTrigDoubles .affine)
    sincGapLower_067 := by
  apply uniformSincGapLower_of_endpoint_conditions
      (qOuter := qOuter_067) (rOuter := rOuter_067)
      (gapUpper := gapUpper_067)
  · decide +kernel
  · decide +kernel
  · exact qEnclosed_067
  · exact rEnclosed_067
  · exact gapUpperCheck_067
  · decide +kernel
  · decide +kernel
end Erdos1038.HighKPlatformAffineCornerLeafCertificates
end
