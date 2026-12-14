import Mathlib

/-! Recovering a nonnegative coefficient from a bounded exponential sum.
We use a finite Cesàro sum, keeping its error bounded independently of its length. -/
namespace AP

open Finset

private theorem oscillation_lower (a q : ℂ) (hq : ‖q‖ = 1) (hne : q ≠ 1) (m : ℕ) :
    -(‖a‖ * (2 / ‖q-1‖)) ≤ (∑ n ∈ range m, a * q^n).re := by
  refine le_trans ?_ (abs_le.mp (Complex.abs_re_le_norm _)).1
  rw [neg_le_neg_iff, ← mul_sum, geom_sum_eq hne, norm_mul, norm_div]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
    (norm_nonneg _)
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow, hq, one_pow, norm_one, one_add_one_eq_two])

theorem torus_mean {α : Type} [Fintype α] (c : α → ℝ) (z w : α → ℂ)
    (hc : ∀ i, 0 ≤ c i) (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (h : ∀ i j, z i = z j → w i = w j) (N : ℕ) (B : ℝ)
    (hB : ∀ n : ℕ, N ≤ n → ‖∑ i, (c i : ℂ) * (z i ^ n / w i)‖ ≤ B)
    (j : α) : c j ≤ B := by
  classical
  let q (i : α) := z i / z j
  let a (i : α) := (c i : ℂ) * (w j / w i) * q i ^ N
  let K (i : α) := ‖a i‖ * (2 / ‖q i - 1‖)
  have hzj : z j ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hwj : w j ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hq (i : α) : ‖q i‖ = 1 := by unfold q; rw [norm_div,hz,hz,div_one]
  have upper (n : ℕ) : (∑ i, a i * q i ^ n).re ≤ B := by
    have he : ∑ i, a i * q i ^ n =
        (∑ i, (c i : ℂ) * (z i ^ (N+n) / w i)) * (w j / z j ^ (N+n)) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [a,q]
      rw [mul_assoc, ← pow_add, div_pow]
      simp only [div_eq_mul_inv]
      ring
    rw [he]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_div,hw,norm_pow,hz,one_pow,div_one,mul_one]
    exact hB (N+n) (Nat.le_add_right N n)
  have lower (m : ℕ) (i : α) :
      (if i = j then (m:ℝ)*c j else 0) - K i ≤ (∑ n ∈ range m, a i * q i ^ n).re := by
    by_cases he : z i = z j
    · have hq1 : q i = 1 := by unfold q; rw [he,div_self hzj]
      have ha : a i = (c i : ℂ) := by simp [a,h i j he,div_self hwj,hq1]
      simp only [K,hq1,sub_self,norm_zero,div_zero,mul_zero,sub_zero,ha,one_pow,mul_one,
        sum_const,card_range,nsmul_eq_mul,Complex.mul_re,Complex.natCast_re,
        Complex.ofReal_re,Complex.natCast_im,zero_mul]
      split
      · next hi => rw [hi]
      · exact mul_nonneg (Nat.cast_nonneg _) (hc i)
    · have hij : i ≠ j := fun e => he (congrArg z e)
      have hq1 : q i ≠ 1 := fun e => he ((div_eq_one_iff_eq hzj).mp e)
      rw [ite_eq_right hij,zero_sub]
      exact oscillation_lower (a i) (q i) (hq i) hq1 m
  have bound (m : ℕ) : (m:ℝ)*c j - ∑ i, K i ≤ (m:ℝ)*B := by
    have h₁ := sum_le_sum (s := univ) (fun i _ => lower m i)
    have h₂ := sum_le_sum (s := range m) (fun n _ => upper n)
    rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ j),← Complex.re_sum,sum_comm] at h₁
    rw [← Complex.re_sum,sum_const,card_range,nsmul_eq_mul] at h₂
    exact h₁.trans h₂
  by_contra! hlt
  obtain ⟨m,hm⟩ := exists_nat_gt ((∑ i, K i) / (c j - B))
  linarith only [bound m, (div_lt_iff₀ (sub_pos.mpr hlt)).mp hm]

end AP
