import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Shift
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Height

/-!
# Positivity of the smoothed quadratic average

The translates move the box by a small fraction of its radius, so
at least one half of the lower bound survives the translation.
A second factor of two accounts for the smoothing in the parameter.
-/
open NumberField CMGold Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {δ ε : ℝ}

lemma quad_re (f : Profile) (X Y : ℕ) (h : Fr K) :
    (quad f X Y h).re =
      (∑ a ∈ square Y, smooth X a * (wave h (shift f a)).re) / #(square Y) := by
  simp only [quad,Complex.div_natCast_re,Complex.re_sum,Complex.re_ofReal_mul]

theorem positive_quad (hx : 0 < X) (hp : 10*X ≤ P)
    (hε : 0 < ε) (he : ε ≤ 1) (hd : 18*ε ≤ δ) (hs : Short f X Y ε)
    (hb : δ * volume P X ≤ ∑ t ∈ band P Q X, ‖uSum c X t‖^2) :
    δ/4 * volume P X ≤
      ∑ t ∈ band P Q X, ‖uSum c X t‖^2 * (quad f X Y t).re := by
  simp only [quad_re,← mul_div_assoc,mul_sum]
  rw [← sum_div,sum_comm,le_div_iff₀ (Nat.cast_pos.mpr (square_pos Y)),mul_comm]
  have hvol := volume_pos hx hp
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  obtain ⟨hz,hb'⟩ := hs a ha
  have hov := band_overlap c hx hp hε he hz hb
  have h₁ : 0 ≤ δ-9*ε := by linarith
  have h₂ : δ/4 ≤ (1/2)*(δ-9*ε) := by linarith
  calc
    _ ≤ 1/2 * ((δ-9*ε)*volume P X) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ hvol.le
    _ ≤ smooth X a * ∑ t ∈ band P Q X, ‖uSum c X t‖^2 * (wave t (shift f a)).re :=
      mul_le_mul hb' hov (mul_nonneg h₁ hvol.le) (by linarith)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      ring

end SLEis
end
