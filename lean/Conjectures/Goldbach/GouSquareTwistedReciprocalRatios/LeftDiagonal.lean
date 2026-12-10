import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Basic
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.RiemannZetaPoleAndBounds

noncomputable section

namespace GoldbachSquareRatios

open AnalyticNumberTheory.RiemannZeta

theorem diagonal_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, η ≤ s.re → ‖diagonal s‖ ≤ C := by
  refine ⟨(1 + 1 / η) * 2, by positivity, ?_⟩
  intro s hs
  let u : ℂ := 1 + s
  let v : ℂ := 2 + 2*s
  have hu : u.re = 1 + s.re := by simp [u]
  have hv : v.re = 2 + 2*s.re := by simp [v, Complex.mul_re]
  have hu1 : 1 < u.re := by linarith
  have hv1 : 1 < v.re := by linarith
  have hnum := norm_riemannZeta_le_of_one_lt_re hu1 u.im
  have hden := inv_norm_riemannZeta_le_of_one_lt_re hv1 v.im
  rw [Complex.re_add_im] at hnum hden
  have hnum' : ‖riemannZeta u‖ ≤ 1 + 1/η := by
    calc
      _ ≤ u.re / (u.re - 1) := hnum
      _ = 1 + 1 / (u.re - 1) := by field_simp; ring
      _ ≤ 1 + 1 / η := by
        apply add_le_add le_rfl
        exact one_div_le_one_div_of_le hη (by linarith)
  have hden' : ‖riemannZeta v‖⁻¹ ≤ 2 := hden.trans (by
    rw [div_le_iff₀ (by linarith : 0 < v.re - 1)]; linarith)
  change ‖riemannZeta u / riemannZeta v‖ ≤ (1 + 1/η) * 2
  rw [norm_div, div_eq_mul_inv]
  exact mul_le_mul hnum' hden' (by positivity) (by positivity)

end GoldbachSquareRatios
