import Conjectures.Goldbach.Lindemann1882TranscendenceOfPi
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part040Analytic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part114HoffmanBasis
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part001IntegerHeight
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part026LogarithmIndependence
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part027ComparisonPower
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part029SinglePlace
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part040Spec
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part041Minkowski
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part043Global
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part044Results
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part050Spec
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part051Path
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part052Algebraic
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part054Integral
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part064Proof
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part065BoxCount
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part066Integer
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part072Arc
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part074Transfer
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part077Rank
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part078Proof
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part087Intensity
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part091Game
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part092Proof
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part097Assembly
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part098Main
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part100Jump
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part104Trim
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part114Capture

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation
section

/-! # Polynomial Approximation -/

section

theorem OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{u, v} :
    OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.{u, v} :=
  @OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assemblyStep.{u, v}

theorem OAI.NumberTheory.Transcendence.Curves.IteratedComparison.assembled :
    OAI.NumberTheory.Transcendence.Curves.IteratedComparison :=
  @OAI.NumberTheory.Transcendence.Curves.IteratedComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.CurveConn.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveConn :=
  @OAI.NumberTheory.Transcendence.Curves.CurveConn.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.LoopCapture.assembled :
    OAI.NumberTheory.Transcendence.Curves.LoopCapture :=
  @OAI.NumberTheory.Transcendence.Curves.LoopCapture.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveConn.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.IteratedComparison.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RealCore.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RealCore :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RealCore.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.ListsCore.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.ListsCore :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.ListsCore.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.PolygonTheorem.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.PolygonTheorem :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.PolygonTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})

theorem OAI.NumberTheory.Transcendence.CurvePeriods.AdelicBoxTheorem.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.AdelicBoxTheorem :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.AdelicBoxTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})
    (@OAI.NumberTheory.Transcendence.CurvePeriods.PolygonTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.IntegerEquivalence.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.IntegerEquivalence :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.IntegerEquivalence.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.IntegralBoxTheorem.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.IntegralBoxTheorem :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.IntegralBoxTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.AdelicBoxTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.IntegerEquivalence.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RankCore.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RankCore :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RankCore.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.IntegralBoxTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveConn.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.LoopCapture.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.assembled.{u} :
    OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.{u} :=
  @OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.assemblyStep.{u}

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.assembled.{0})

theorem OAI.NumberTheory.Transcendence.CurvePeriods.JetEstimate.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.JetEstimate :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.JetEstimate.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Results.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Results :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Results.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.JetEstimate.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Results.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Results :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Results.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Results.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Results.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Reduction :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})

theorem OAI.NumberTheory.Transcendence.CurvePeriods.FrameTransfer.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.FrameTransfer :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.FrameTransfer.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.FrameTransfer.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.RPInteger.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.RPInteger :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.RPInteger.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.IQReal.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.IQReal :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.IQReal.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.RPInteger.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRank.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRank :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRank.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RankCore.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.IQReal.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodLists.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodLists :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodLists.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.ListsCore.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRank.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRealLaw.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRealLaw :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRealLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.RealCore.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodLists.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiPeriod.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiPeriod :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiPeriod.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental :=
  Conjectures.Goldbach.Lindemann1882TranscendenceOfPi

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiHeadline.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiHeadline :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiHeadline.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PeriodRealLaw.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiPeriod.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled)

end
end
