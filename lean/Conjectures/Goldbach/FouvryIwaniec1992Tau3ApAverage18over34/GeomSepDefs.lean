import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDefs

/-! A separated majorant for the exchange of levels. -/

noncomputable section
open MeasureTheory ComplexConjugate
namespace Dwork.Tau.Mean.Geom

def LevelCut (ω : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ ω x ∧ ω x ≤ 1) ∧
  (∀ x : ℝ, 1 ≤ x → x ≤ 2 → ω x = 1) ∧
  (∀ x : ℝ, ω x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 3)

def LevelSplit (ω : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 →
    ∃ (ι : Type) (_ : Countable ι) (c : ι → ℂ) (p q : ι → Beta) (w : ι → ℝ → ℂ),
      Summable (fun i => ‖c i‖) ∧ (∑' i, ‖c i‖) ≤ C ∧
      (∀ i, Measurable (p i) ∧ Measurable (q i)) ∧
      (∀ i t, ‖p i t‖ ≤ 1 ∧ ‖q i t‖ ≤ 1) ∧
      (∀ i ζ, 1 ≤ ζ → ζ ≤ 2 → ‖w i ζ‖ ≤ 1) ∧
      ∀ x y x' y' ζ : ℝ,
        1 / 8 ≤ x → x ≤ 8 → |y| ≤ 1000 →
        1 / 8 ≤ x' → x' ≤ 8 → |y'| ≤ 1000 →
        1 ≤ ζ → ζ ≤ 2 →
        HasSum (fun i => c i * w i ζ * (p i (x,y) * conj (q i (x',y'))))
          (ω (κ * |x*x'*(y-y')| / ζ) : ℂ)

end Dwork.Tau.Mean.Geom
