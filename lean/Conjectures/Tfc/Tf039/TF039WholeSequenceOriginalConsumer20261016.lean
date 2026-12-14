import Conjectures.Tfc.Tf039.TF039WholeSequence20261016

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.



noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.TF039WholeSequenceOriginalConsumer20261016

open CriticalAlphaZeroFullM1FinitePart20261013

theorem original_all_choice_whole_sequence_exact_consumer
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ rhoStar : Profile N,
      CriticalProfile.CenteredRadial rhoStar ∧
      FullUnitDensity rhoStar ∧
      fullFinitePart rhoStar = (fullSupremum N : WithBot ℝ) ∧
      (∀ rho : Profile N,
        CriticalProfile.CenteredRadial rho →
        FullUnitDensity rho →
        fullFinitePart rho = (fullSupremum N : WithBot ℝ) →
        rho =ᵐ[lebesgue N] rhoStar) ∧
      ∀ (alpha : ℕ → ℝ) (u : ℕ → Profile N) (a : ℕ → Space N),
        (∀ n, 0 < alpha n ∧ alpha n < (N : ℝ)) →
        Filter.Tendsto alpha Filter.atTop (nhds (0 : ℝ)) →
        (∀ n, IsGroundState
          (AlphaZero.zeroParameters N 2 4 (alpha n)) (u n)) →
        (∀ n, Nonempty (RadialBoundary.WeakRadialWitness
          (TfcTf000.translate (-(a n)) (u n)))) →
        Filter.Tendsto (fun n => localLq 1
          (TF039LegitimateCenter20261016.centeredOriginalDensity
            (alpha n) (u n) (a n) - rhoStar))
          Filter.atTop (nhds (0 : ℝ)) ∧
        Filter.Tendsto (fun n => eLpNorm
          (TF039LegitimateCenter20261016.centeredOriginalDensity
            (alpha n) (u n) (a n) - rhoStar)
          2 (lebesgue N)) Filter.atTop (nhds (0 : ℝ≥0∞)) ∧
        Filter.Tendsto (fun n => eLpNorm
          (TF039LegitimateCenter20261016.centeredOriginalRoot
            (alpha n) (u n) (a n) - CriticalProfile.densityRoot 2 rhoStar)
          2 (lebesgue N)) Filter.atTop (nhds (0 : ℝ≥0∞)) ∧
        Filter.Tendsto (fun n => eLpNorm
          (TF039LegitimateCenter20261016.centeredOriginalRoot
            (alpha n) (u n) (a n) - CriticalProfile.densityRoot 2 rhoStar)
          4 (lebesgue N)) Filter.atTop (nhds (0 : ℝ≥0∞)) := by
  exact TF039RoughEnergy20261016.original_all_choice_whole_sequence hN


end TfcTf000.TF039WholeSequenceOriginalConsumer20261016
