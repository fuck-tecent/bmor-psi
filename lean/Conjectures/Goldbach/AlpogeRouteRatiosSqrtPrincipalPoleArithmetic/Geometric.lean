import Mathlib

namespace SqrtPole

theorem geometric_grid {F : ℝ → ℝ} {δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E)
    (hF : ∀ u > 0, F u ≤ E*Real.exp (-u))
    (hs : Summable (fun k : ℕ => F (((k:ℝ)+1)*δ))) :
    (∑' k : ℕ, F (((k:ℝ)+1)*δ)) ≤ E/δ := by
  let q := Real.exp (-δ)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := (Real.exp_lt_one_iff).2 (by linarith)
  have hg := (hasSum_geometric_of_lt_one hq.le hq1).mul_left (E*q)
  have he (k : ℕ) : Real.exp (-(((k:ℝ)+1)*δ)) = q*q^k := by
    dsimp [q]
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  have hqδ : q*δ ≤ 1-q := by
    have h := Real.add_one_le_exp δ
    have hm := mul_le_mul_of_nonneg_left h hq.le
    have hcancel : q*Real.exp δ = 1 := by dsimp [q]; rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    rw [hcancel] at hm
    linarith
  calc
    _ ≤ ∑' k : ℕ, (E*q)*q^k := by
      apply hs.tsum_le_tsum _ hg.summable
      intro k
      exact (hF _ (by positivity)).trans_eq (by rw [he]; ring)
    _ = (E*q)*(1-q)⁻¹ := hg.tsum_eq
    _ ≤ _ := by
      rw [← div_eq_mul_inv,div_le_div_iff₀ (sub_pos.mpr hq1) hδ]
      nlinarith only [mul_le_mul_of_nonneg_left hqδ hE]
end SqrtPole
