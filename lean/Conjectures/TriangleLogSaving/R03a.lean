import Mathlib

theorem Conjectures.TriangleLogSaving.R03a : (∀ (θp : ℝ) (a1 eNeg ePos f fstar C0 : ℂ),
  10 ≤ Real.exp θp →
  ‖a1‖ = 1 →
  ‖eNeg‖ = Real.exp (3 * θp / 2) →
  ‖ePos‖ = Real.exp (θp / 2) →
  ‖f‖ ≤ 1 →
  ‖fstar - starRingEnd ℂ a1‖ ≤ 645 / 1000 →
  ‖C0‖ ≤ (1 / 100 : ℝ) * Real.exp (3 * θp / 2) →
  let F : ℂ := eNeg * fstar + ePos * f + C0
  (1 / 5 : ℝ) * Real.exp (3 * θp / 2) ≤ ‖F‖ ∧
  ‖F / (eNeg * starRingEnd ℂ a1) - 1‖ ≤ 4 / 5) := by
  intro t a b c f g h ht ha hb hc hf hg hh F
  let z := b * starRingEnd ℂ a
  let E := Real.exp (3*t/2)
  have hp : 0 < E := Real.exp_pos _
  have hz : ‖z‖ = E := by
    unfold z
    rw [norm_mul, Complex.norm_conj, ha, mul_one, hb]
  have hs : ‖c‖ * 10 ≤ E := by
    unfold E
    rw [hc, show 3*t/2 = t/2 + t by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
  have he : ‖F-z‖ ≤ 4/5 * E := by
    rw [show F-z = b * (g - starRingEnd ℂ a) + c*f + h by unfold F z; ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    rw [norm_mul, norm_mul, hb]
    unfold E
    linarith [mul_le_mul_of_nonneg_left hg (Real.exp_pos (3*t/2)).le,
      mul_le_mul_of_nonneg_left hf (norm_nonneg c)]
  constructor
  · have hh' : ‖z‖ ≤ ‖F‖ + ‖F-z‖ := by
      rw [← norm_sub_rev]
      exact le_trans (le_of_eq (by congr 1; abel : ‖z‖ = ‖F+(z-F)‖)) (norm_add_le _ _)
    change 1/5 * E ≤ _
    linarith
  · have hne : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hp)
    change ‖F/z-1‖ ≤ _
    rw [div_sub_one hne, norm_div, hz, div_le_iff₀ hp]
    exact he
