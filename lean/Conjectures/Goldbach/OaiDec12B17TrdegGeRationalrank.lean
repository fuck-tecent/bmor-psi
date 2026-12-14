import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part041Minkowski
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part113Theorems
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part119Proof
import Mathlib
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part015ReflectionProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part027Reduction
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part028CalibratedStageProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part029TensorSpanning
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part041TangentDimension
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part044Concentration
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part046ProductFormulaCouplings
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part057ReadingConstruction
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part060CommonLaurentCost
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part061VolumeComparison
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part062JointWeights
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part070AlgebraicApproximation
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part073UniformBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part074ConcentratedShifts
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part075CoupledComparisonProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part077ScalarGeneratorBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part079JetRealizationProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part081CauchyBoundsProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part082MarkingComparison
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part083ExponentialLift
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part085Midpoint
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part086ComparisonLimit
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part087TwoPlaceSamplingProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part091DiskExcursionProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part095SimultaneousMarkingProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part096ComparisonProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part098LengthObstruction
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part100RaisingOperatorsProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part101ChainConstruction
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part102ResidueRankProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part103BidirectionalTransport
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part104TransportAvailabilityProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part105MeasurementInequality
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part106FourierFrameBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part107Realization

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Theorem
section

/-!
# The p-adic Schanuel theorem

The finite-dimensional estimates rule out a counterexample. Together with the
p-adic logarithm independence theorem, they give the transcendence degree
bound and the exact rank of the exponential discrepancies.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

private theorem Kummer.Packets.holds :
    Kummer.Packets :=
  @Kummer.Packets.of_contact_and_concentration
    (@Approximation.HasApproximationFamilies.holds)
    (@ProductFormula.PacketConcentration.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Orbit.Separation.holds)
    (@PolynomialContact.holds)
    (@LocalWeights.ComplexPadicIsomorphism.holds)

private theorem LocalWeights.JointArchimedeanPadicPrices.holds :
    LocalWeights.JointArchimedeanPadicPrices :=
  @LocalWeights.JointArchimedeanPadicPrices.exists_of_heightObstruction
    (@OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.BridgeBound.holds)
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.assemblyStep.{0})
    (@OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay.Principle.assembled)
    (@LocalWeights.ComplexPadicIsomorphism.holds)

private theorem PlaceComparison.TensorSpanning.holds :
    PlaceComparison.TensorSpanning :=
  @PlaceComparison.TensorSpanning.of_transferLaws
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)

private theorem PlaceComparison.GlobalCouplingExistence.holds :
    PlaceComparison.GlobalCouplingExistence :=
  @PlaceComparison.GlobalCouplingExistence.of_tensor_spanning
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@LocalWeights.JointArchimedeanPadicPrices.holds)
    (@PlaceComparison.TensorSpanning.holds)
    (@LocalWeights.NonarchimedeanPriceExtension.holds)

private theorem RankEstimates.ResidueRankEstimates.holds :
    RankEstimates.ResidueRankEstimates :=
  @RankEstimates.ResidueRankEstimates.of_jetRealization
    (@Encoding.JetRealization.holds)

private theorem KummerComparison.RaisingOperators.holds :
    KummerComparison.RaisingOperators :=
  @KummerComparison.RaisingOperators.of_kummerCovers
    (@MatrixModels.hasMatrixPermutationModels)
    (@OAI.NumberTheory.Transcendence.Schanuel.Leakage.ShearLaws.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Leakage.CauchyBound.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCalibration.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.CylinderReturns.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.TransportEstimates.holds.{0})
    (@OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.HeightEstimates.holds.{0})

private theorem KummerComparison.TateChainInitialization.holds :
    KummerComparison.TateChainInitialization :=
  @KummerComparison.TateChainInitialization.of_raisingOperators
    (@KummerComparison.RaisingOperators.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Swap.RecoveryCriterion.holds)
    (@MatrixModels.hasMatrixPermutationModels)
    (@OAI.NumberTheory.Transcendence.Schanuel.DigitScale.Facts.holds)

private theorem KummerComparison.SplitTateInitialization.holds :
    KummerComparison.SplitTateInitialization :=
  @KummerComparison.SplitTateInitialization.of_chain
    (@MatrixModels.hasMatrixPermutationModels)
    (@KummerComparison.TateChainInitialization.holds)

private theorem Sampling.HasTwoPlaceBounds.holds :
    Sampling.HasTwoPlaceBounds :=
  @Sampling.HasTwoPlaceBounds.of_commonLaurentCost
    (@Sampling.HasCommonLaurentCost.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.Uniform.holds)
    (@UniformVolumeTheory.holds)

private theorem Sampling.CoupledSelections.holds :
    Sampling.CoupledSelections :=
  @Sampling.CoupledSelections.of_phaseSelection_and_twoPlaceBounds
    (@OAI.NumberTheory.Transcendence.Schanuel.GHZ.Select.holds)
    (@Sampling.HasTwoPlaceBounds.holds)

private theorem MetricComparison.DistanceComparisonExistence.holds :
    MetricComparison.DistanceComparisonExistence :=
  @MetricComparison.DistanceComparisonExistence.of_dyadic_pairing
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sound.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.HasCellAction.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stabilize.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.Schanuel.Disk.HasSystem.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Presentation.HasInterchange.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.MidpointBound.holds)

private theorem LatticeGeometry.HasExpressionDistanceComparison.holds :
    LatticeGeometry.HasExpressionDistanceComparison :=
  @LatticeGeometry.HasExpressionDistanceComparison.of_valuedLatticeTheory
    (@ValuedLatticeTheory.holds)

private theorem CalibratedStageExistence.holds :
    CalibratedStageExistence :=
  @CalibratedStageExistence.of_filtration
    (@OAI.NumberTheory.Transcendence.Schanuel.TransmissionLaw.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.GridData.FiltrationExists.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.MeasurementExistence.holds)

private theorem FlagConstruction.holds :
    FlagConstruction :=
  @FlagConstruction.of_disk_excursions
    (@OAI.NumberTheory.Transcendence.Schanuel.Leakage.CauchyBound.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.Leakage.ShearLaws.holds)
    (@MatrixModels.hasMatrixPermutationModels)
    (@FourierFrames.CauchyTransportEstimates.holds)
    (@Polylogarithm.MarkedDisk.of_estimates)

private theorem HeightBounds.ScalarFrameBound.holds :
    HeightBounds.ScalarFrameBound :=
  @HeightBounds.ScalarFrameBound.of_generatorBounds
    (@HeightBounds.GeneratorBoundsExist.holds)

private theorem Calibration.FrameCost.holds :
    Calibration.FrameCost :=
  @Calibration.FrameCost.of_scalarFrameBound
    (@HeightBounds.ScalarFrameBound.holds)

private theorem Calibration.HasPathTransport.holds :
    Calibration.HasPathTransport :=
  @Calibration.HasPathTransport.of_frameCost
    (@Calibration.FrameCost.holds)

private theorem ModelComparison.ApproximationImpliesBalance.holds :
    ModelComparison.ApproximationImpliesBalance :=
  @ModelComparison.ApproximationImpliesBalance.of_submoduleCharts
    (@MatrixModels.hasSubmoduleCharts)

private theorem ModelComparison.ComparisonRealization.holds :
    ModelComparison.ComparisonRealization :=
  @ModelComparison.ComparisonRealization.of_approximationLimit
    (@OAI.NumberTheory.Transcendence.Schanuel.Recenter.Laws.holds)
    (@MatrixModels.hasMatrixPermutationModels)
    (@MatrixModels.hasSubmoduleCharts)
    (@KummerComparison.SplitTateInitialization.holds)
    (@Sampling.CoupledSelections.holds)
    (@MetricComparison.DistanceComparisonExistence.holds)
    (@LatticeGeometry.HasExpressionDistanceComparison.holds)
    (@CalibratedStageExistence.holds)
    (@Calibration.HasSimultaneousMarkings.holds)
    (@FlagConstruction.holds)
    (@Calibration.HasPathTransport.holds)
    (@ModelComparison.ApproximationImpliesBalance.holds)

private theorem MergeBounds.MergeBoundFromBalance.holds :
    MergeBounds.MergeBoundFromBalance :=
  @MergeBounds.MergeBoundFromBalance.of_submoduleCharts
    (@MatrixModels.hasSubmoduleCharts)

private theorem RankObstructionSetup.holds :
    RankObstructionSetup :=
  @rankObstructionSetup_of_comparison
    (@MatrixModels.hasMatrixPermutationModels)
    (@MatrixModels.hasSubmoduleCharts)
    (@ModelComparison.ComparisonRealization.holds)
    (@MergeBounds.MergeBoundFromBalance.holds)

private theorem RankBounds.Obstruction.holds :
    RankBounds.Obstruction :=
  @RankBounds.Obstruction.of_submoduleCharts
    (@MatrixModels.hasSubmoduleCharts)

private theorem NoScaledCounterexample.holds :
    NoScaledCounterexample :=
  @NoScaledCounterexample.of_rank_obstruction
    (@OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Facts.holds)
    (@ArithmeticArcs.HasControlledArcs.holds)
    (@Kummer.Packets.holds)
    (@PlaceComparison.GlobalCouplingExistence.holds)
    (@RankBounds.ExistsSeparatedDegrees.holds)
    (@RankEstimates.ResidueRankEstimates.holds)
    (@RankObstructionSetup.holds)
    (@RankBounds.Obstruction.holds)

/-- The full p-adic Schanuel statement, including convergence and the rank of the
exponential discrepancies. -/
theorem padicSchanuel :
    Conjecture :=
  @Conjecture.of_noScaledCounterexample
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled)
    (@NoScaledCounterexample.holds)

open PadicComplex NormedSpace KaehlerDifferential

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p])

end OAI.NumberTheory.Transcendence.PadicSchanuel

end

theorem Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]), ∀ (hz : ∀ i, ‖z i‖ < ((p : ℝ) ^ (-1 / ((p : ℝ) - 1)))), (Module.finrank ℚ (Submodule.span ℚ (Set.range z)) : Cardinal) ≤ Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (NormedSpace.exp ∘ z)))) := by
  classical
  intro p inst n z hz
  exact (OAI.NumberTheory.Transcendence.PadicSchanuel.padicSchanuel p n z hz).2.1
