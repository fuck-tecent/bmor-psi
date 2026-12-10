import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
namespace GouLogDerivBound
open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression
open scoped Topology Interval
/- Adapted from the accepted WindowOneEighteenth log-derivative strip estimate. -/
/-- constant for the logarithmic derivative at distance `η` from the critical line -/
noncomputable def ldC (η : ℝ) : ℝ := (1440 + (1440 * Real.log 48 + 1 / η) / Real.log (47/46)) * 11 + 8

theorem ldC_pos {η : ℝ} (hη : 0 < η) : 0 < ldC η := by
  have h1 : 0 < Real.log (47/46) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
  unfold ldC; positivity

theorem logDeriv_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) {s : ℂ} (hs₀ : 1/2 + η ≤ s.re) (hs₁ : s.re ≤ 2) (hs : 1/4 ≤ ‖s - 1‖) :
    ‖logDeriv χ.LFunction s‖ ≤ ldC η * Real.log ((q:ℝ) * (2 + |s.im|)) := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hl2 : Real.log 2 ≤ Real.log ((q:ℝ) * (2 + |s.im|)) := by
    apply Real.log_le_log (by norm_num)
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_mul_of_one_le_left (by positivity) hq)
  have hl : (1/2:ℝ) ≤ Real.log ((q:ℝ) * (2 + |s.im|)) := by linarith [Real.log_two_gt_d9]
  have hA : 0 ≤ 1440 + (1440 * Real.log 48 + 1 / η) / Real.log (47/46) := by
    have h1 : 0 < Real.log (47/46) := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
    positivity
  have hdist (ρ : ℂ) (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1) (hL : χ.LFunction ρ = 0) : η ≤ ‖s - ρ‖ := by
    have h := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hGRH ρ h₀ h₁ hL] at h
    exact (by linarith : η ≤ s.re - 1/2).trans ((le_abs_self _).trans h)
  by_cases hχ : χ = 1
  · subst χ
    have hc : (1 : DirichletCharacter ℂ q).conductor = q := hprim
    have hq1 : q = 1 := by simpa only [DirichletCharacter.conductor_one] using hc.symm
    subst q
    simp only [DirichletCharacter.LFunction_modOne_eq, Nat.cast_one, one_mul] at *
    have hne : s ≠ 1 := by intro h; norm_num [h] at hs
    have h := zeta_logDeriv_of_zero_separation s (by linarith) hs₁ hne hη hdist
    have hi : ‖s-1‖⁻¹ ≤ 4 := by
      have := inv_anti₀ (by norm_num : (0:ℝ) < 1/4) hs
      norm_num at this ⊢
      exact this
    unfold ldC
    linarith only [h, hi, hl]
  · have h := nonprincipal_strip_logDeriv_of_separation χ hχ s (by linarith) hs₁ hη hdist
    apply h.trans
    unfold ldC
    nlinarith only [mul_nonneg hA (by linarith : 0 ≤ Real.log ((q:ℝ) * (2 + |s.im|))), hl]


end GouLogDerivBound
