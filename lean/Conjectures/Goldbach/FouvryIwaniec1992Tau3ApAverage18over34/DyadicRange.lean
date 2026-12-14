import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.HardRange

/-! The central range with a dyadic restriction only on the shortest interval. -/
noncomputable section
open Finset
namespace Dwork.Tau.Mean

def DyadicHardRange (a : ℤ) (ε δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X Q u U v V w W : ℕ, 3 ≤ X → 1 ≤ Q →
    (Q : ℝ) ≤ (X : ℝ) ^ (9 / 17 - ε) → CoreBox X u U v V w W → U / 2 ≤ u →
    (∑ q ∈ band a X Q, err a q u U v V w W) ≤ C * (X : ℝ) ^ (1 - δ)

end Dwork.Tau.Mean
