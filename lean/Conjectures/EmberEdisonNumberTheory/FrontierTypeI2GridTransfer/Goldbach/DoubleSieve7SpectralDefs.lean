import Main
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow

namespace Goldbach.DS7

open Finset MeasureTheory DS5Plan

noncomputable section

def spectralTypeI2Circle : Prop :=
  PublishedKloostermanBoundWith (1 / 2) → DirichletLZerosOnLine →
    ∀ (a σ ρ level K : ℝ) (family : ℕ → Set TwoSmoothBox),
      0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 0 < level → 1 ≤ K →
      HasMaskedTwists family →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ sr2Eventually fun X =>
        ∀ (A : Finset ℕ) (b : TwoSmoothBox) (arc : ℝ → ArcData),
          A ⊆ Icc X (Y X) → x X ^ a ≤ m A →
          b ∈ family X → FixedBox X b K → b.short ≤ x X ^ (1 / 4 - σ) →
          (∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α)) →
          MeasurableSet (spectrum X A level (x X ^ ρ) arc) →
          (∫ α in spectrum X A level (x X ^ ρ) arc, ‖boxSum X b α‖ ^ 2) ≤ C * x X ^ (1 - δ)

def spectralTypeI2Grid : Prop :=
  PublishedKloostermanBoundWith (1 / 2) → DirichletLZerosOnLine →
    ∀ (a σ ρ K : ℝ) (family : ℕ → Set TwoSmoothBox),
      0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 1 ≤ K →
      HasMaskedTwists family →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ sr2Eventually fun X =>
        ∀ (A : Finset ℕ) (b : TwoSmoothBox),
          A ⊆ Icc X (Y X) → x X ^ a ≤ m A →
          b ∈ family X → FixedBox X b K → b.short ≤ x X ^ (1 / 4 - σ) →
          gridMean (P X) (srUpper X A (x X ^ ρ)) (boxSum X b) ≤ C * x X ^ (1 - δ)

end

end Goldbach.DS7
