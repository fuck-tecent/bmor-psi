import Mathlib

namespace TijdemanApproximation
open Filter Real

theorem bounded_by_log_estimates (K : ℝ) (hK : 1 ≤ K) :
    ∃ N : ℕ, ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      let S := 1 + log (p : ℝ) + log (q : ℝ)
      (min p q : ℕ) ≤ K * S^3 →
      (max p q : ℕ) ≤ K * (min p q : ℕ) * S^2 → p ≤ N ∧ q ≤ N := by
  let C := K^2 * (4:ℝ)^5
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := 5)).bound (show 0 < 1/(2*C) by positivity))
  obtain ⟨N,hN⟩ := exists_nat_ge R
  refine ⟨N, fun p q hp hq h₁ h₂ => ?_⟩
  let m := max p q
  let S := 1 + log (p : ℝ) + log (q : ℝ)
  have hp₁ : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq₁ : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast (hp.trans (le_max_left p q))
  have hm₁ : 0 < (m:ℝ) := by linarith
  have hmLog := Real.log_le_log (by norm_num : (0:ℝ)<2) hm₂
  have hpt := Real.log_le_log hp₁ (show (p:ℝ) ≤ m by exact_mod_cast le_max_left p q)
  have hqt := Real.log_le_log hq₁ (show (q:ℝ) ≤ m by exact_mod_cast le_max_right p q)
  have hS : 0 ≤ S := by
    dsimp [S]
    have hpl := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p) : (1:ℝ) ≤ p)
    have hql := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1:ℝ) ≤ q)
    linarith
  have hSL : S ≤ 4 * log (m:ℝ) := by dsimp [S]; linarith [Real.log_two_gt_d9]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K by linarith)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg S)
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS hSL 5) (sq_nonneg K)
  change (m:ℝ) ≤ K * (min p q : ℕ) * S^2 at h₂
  change K * (min p q : ℕ) * S^2 ≤ K * (K * S^3) * S^2 at h₄
  have hfinal : (m:ℝ) ≤ C * log (m:ℝ)^5 := by dsimp [C]; linarith only [h₂,h₄,h₅]
  suffices hm : m ≤ N from ⟨(le_max_left p q).trans hm, (le_max_right p q).trans hm⟩
  by_contra! hlt
  have hmR : R ≤ (m:ℝ) := hN.trans (by exact_mod_cast hlt.le)
  have hbound := hR (m:ℝ) hmR
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hm₁.le,
    abs_of_nonneg (pow_nonneg (by linarith [Real.log_two_gt_d9] : 0 ≤ log (m:ℝ)) 5)] at hbound
  have h := mul_le_mul_of_nonneg_left hbound hC.le
  have hc : C * (1/(2*C)*(m:ℝ)) = m/2 := by field_simp
  rw [hc] at h
  linarith

end TijdemanApproximation
