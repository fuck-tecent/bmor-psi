import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDefs

/-! Coordinates of the mixed orbital integral before and after unfolding translations. -/
noncomputable section
open MeasureTheory ComplexConjugate
namespace Dwork.Tau.Mean.Geom

def clip (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 ≤ x ∧ x < 1 then φ x else 0

def mixed (β₁ β₂ : Beta) (φ₁ φ₂ : ℝ → ℂ) (v : ℝ) (x x' : ℝ → ℝ → ℝ) : ℂ :=
  ∫ u : ℝ, ∫ u' : ℝ, ∫ y : ℝ, β₁ (u, y) * conj (β₂ (u', y - v / (u * u'))) *
    (φ₁ (x u u') * conj (φ₂ (x' u u')))

theorem clip_measurable {φ : ℝ → ℂ} (hφ : Measurable φ) : Measurable (clip φ) := by
  have h : clip φ = (Set.Ico (0:ℝ) 1).indicator φ := by
    funext x
    simp only [clip, Set.indicator, Set.mem_Ico]
  rw [h]
  exact hφ.indicator measurableSet_Ico

theorem norm_clip_le (φ : ℝ → ℂ) (x : ℝ) : ‖clip φ x‖ ≤ ‖φ x‖ := by
  unfold clip
  split
  · exact le_rfl
  · simp

end Dwork.Tau.Mean.Geom
