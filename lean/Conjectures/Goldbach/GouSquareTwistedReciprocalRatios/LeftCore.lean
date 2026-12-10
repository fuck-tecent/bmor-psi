import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Basic
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.RiemannZetaRiemannHypothesis

noncomputable section

namespace GoldbachSquareRatios

open AnalyticNumberTheory.RiemannZeta

@[simp] theorem invZeta_one : invZeta 1 = 0 := by
  simp [invZeta]

theorem invZeta_of_ne_one {s : ℂ} (h : s ≠ 1) : invZeta s = (riemannZeta s)⁻¹ := by
  simp [invZeta, h]

theorem invZeta_analytic_of_RH (hRH : RiemannHypothesis) :
    AnalyticOnNhd ℂ invZeta {s : ℂ | 1 / 2 < s.re} :=
  riemannHypothesisProp_iff_analyticOnNhd_riemannZetaInv.mp
    (riemannHypothesisProp_iff_mathlib.mpr hRH)

theorem invZeta_bound_of_RH (hRH : RiemannHypothesis) (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + d ≤ s.re →
      ‖invZeta s‖ ≤ C * (1 + |s.im|) ^ ε := by
  obtain ⟨C, hC, hbound⟩ := riemannZetaInv_bound_of_riemannHypothesisProp
    (riemannHypothesisProp_iff_mathlib.mpr hRH) (show 1 / 2 < 1 / 2 + d by linarith) hε
  refine ⟨C * (2 : ℝ) ^ ε, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro s hs
  have hs' := hbound (σ := s.re) (t := s.im) hs
  rw [Complex.re_add_im] at hs'
  change ‖riemannZetaInv s‖ ≤ _
  calc
    ‖riemannZetaInv s‖ ≤ C * (|s.im| + 2) ^ ε := hs'
    _ ≤ C * (2 * (1 + |s.im|)) ^ ε := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      linarith [abs_nonneg s.im]
    _ = (C * (2 : ℝ) ^ ε) * (1 + |s.im|) ^ ε := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      ring

end GoldbachSquareRatios
