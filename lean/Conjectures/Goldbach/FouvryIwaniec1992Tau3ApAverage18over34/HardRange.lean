import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanDefs

/-! The remaining range after the pointwise divisor estimates. -/
noncomputable section
open Finset
namespace Dwork.Tau.Mean

def band (a : ℤ) (X Q : ℕ) : Finset ℕ :=
  (mods a Q).filter (fun q => (X : ℝ) ^ (51 / 100 : ℝ) < q)

def CoreBox (X u U v V w W : ℕ) : Prop :=
  u < U ∧ v < V ∧ w < W ∧ U ≤ V ∧ V ≤ W ∧ U * V * W ≤ X ∧
    (X : ℝ) ^ (7 / 34 : ℝ) ≤ U ∧ (X : ℝ) ^ (7 / 17 : ℝ) ≤ W ∧
    (W : ℝ) ≤ (X : ℝ) ^ (25 / 51 : ℝ)

def HardRange (a : ℤ) (ε δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X Q u U v V w W : ℕ, 3 ≤ X → 1 ≤ Q →
    (Q : ℝ) ≤ (X : ℝ) ^ (9 / 17 - ε) → CoreBox X u U v V w W →
    (∑ q ∈ band a X Q, err a q u U v V w W) ≤ C * (X : ℝ) ^ (1 - δ)

end Dwork.Tau.Mean
