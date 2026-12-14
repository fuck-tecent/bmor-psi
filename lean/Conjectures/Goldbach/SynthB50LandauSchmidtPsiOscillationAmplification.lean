import Mathlib

theorem Conjectures.Goldbach.SynthB50LandauSchmidtPsiOscillationAmplification : (letI := Classical.propDecidable;
∀ (x psi_x beta eps c0 M : ℝ),
  1 ≤ x → (1 : ℝ) / 2 < beta → 0 < eps → eps < beta - (1 : ℝ) / 2 → 0 < c0 → 0 < M →
  (c0 * x ^ (beta - eps) ≤ |psi_x - x|) →
  (c0 * x ^ (beta - (1 : ℝ) / 2 - eps) ≤ |psi_x - x| / Real.sqrt x) ∧
  (((M / c0) ^ (1 / (beta - (1 : ℝ) / 2 - eps)) < x) → M * Real.sqrt x < |psi_x - x|)) := by
  intro x psi beta eps c0 M hx hb he he2 hc hM h
  have hx0 : 0 < x := by linarith
  have ha : 0 < beta - 1 / 2 - eps := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsplit : x ^ (beta - eps) = x ^ (beta - 1 / 2 - eps) * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    congr 1
    ring
  have h1 : c0 * x ^ (beta - 1 / 2 - eps) * Real.sqrt x ≤ |psi - x| := by
    rw [mul_assoc, ← hsplit]
    exact h
  refine ⟨?_, fun hlt => ?_⟩
  · rw [le_div_iff₀ hs]
    exact h1
  · have hMc : 0 < M / c0 := div_pos hM hc
    have hk : M / c0 < x ^ (beta - 1 / 2 - eps) := by
      have h2 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hMc _).le hlt ha
      rwa [← Real.rpow_mul hMc.le, one_div_mul_cancel ha.ne', Real.rpow_one] at h2
    have hk2 : M < c0 * x ^ (beta - 1 / 2 - eps) := by
      rwa [div_lt_iff₀ hc, mul_comm] at hk
    calc M * Real.sqrt x < c0 * x ^ (beta - 1 / 2 - eps) * Real.sqrt x :=
          mul_lt_mul_of_pos_right hk2 hs
      _ ≤ |psi - x| := h1
