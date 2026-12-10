import Mathlib

/-!
Elementary analytic estimates for sums of `x^(-a)` (P6, basic part): initial sums,
block lower bounds and the convolution bound (Lemma 2.3 of Pliego).
-/

namespace PliegoAnalytic

open Finset Real

/-- One step of the integral comparison: `(1-a) y^(-a) ≤ y^(1-a) - (y-1)^(1-a)` for `y ≥ 1`. -/
lemma step_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (y : ℝ) (hy : 1 ≤ y) :
    (1 - a) * y ^ (-a) ≤ y ^ (1 - a) - (y - 1) ^ (1 - a) := by
  have hy0 : 0 < y := by linarith
  have hb0 : 0 ≤ 1 - a := by linarith
  have hb1 : 1 - a ≤ 1 := by linarith
  have hs : -1 ≤ -(1 / y) := by
    rw [neg_le_neg_iff, div_le_one hy0]; exact hy
  have hB := rpow_one_add_le_one_add_mul_self hs hb0 hb1
  have hfac : y - 1 = y * (1 + -(1 / y)) := by field_simp; ring
  have hnn : 0 ≤ 1 + -(1 / y) := by linarith
  rw [hfac, mul_rpow hy0.le hnn]
  have hyb : 0 ≤ y ^ (1 - a) := rpow_nonneg hy0.le _
  have hmul := mul_le_mul_of_nonneg_left hB hyb
  have hpow : y ^ (1 - a) * (1 / y) = y ^ (-a) := by
    rw [show -a = (1 - a) - 1 by ring, rpow_sub_one hy0.ne']
    ring
  have : y ^ (1 - a) * (1 + (1 - a) * -(1 / y)) = y ^ (1 - a) - (1 - a) * y ^ (-a) := by
    rw [← hpow]; ring
  linarith

/-- Initial sums: `Σ_{x=1}^X x^(-a) ≤ X^(1-a)/(1-a)` for `0 ≤ a < 1`. -/
theorem sum_rpow_neg_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (X : ℕ) :
    ∑ x ∈ Icc 1 X, ((x : ℕ) : ℝ) ^ (-a) ≤ (X : ℝ) ^ (1 - a) / (1 - a) := by
  have hb : 0 < 1 - a := by linarith
  induction X with
  | zero =>
    simp only [Nat.cast_zero, zero_rpow hb.ne', zero_div]
    simp
  | succ X ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hst := step_le a ha0 ha1 ((X + 1 : ℕ) : ℝ) (by norm_num)
    have hc : ((X + 1 : ℕ) : ℝ) - 1 = (X : ℝ) := by push_cast; ring
    rw [hc] at hst
    rw [le_div_iff₀ hb] at ih ⊢
    nlinarith

/-- Initial sums over any interval starting at `1`-or-later, with real upper endpoint. -/
theorem sum_Icc_rpow_neg_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (u X : ℕ) (hu : 1 ≤ u) :
    ∑ x ∈ Icc u X, ((x : ℕ) : ℝ) ^ (-a) ≤ (X : ℝ) ^ (1 - a) / (1 - a) := by
  refine le_trans ?_ (sum_rpow_neg_le a ha0 ha1 X)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  · intro x _ _; exact rpow_nonneg (Nat.cast_nonneg _) _

/-- Lower bound on a block: every term is at least `v^(-a)`. -/
theorem sum_Icc_rpow_neg_ge (a : ℝ) (ha0 : 0 ≤ a) (u v : ℕ) (hu : 1 ≤ u) :
    ((Icc u v).card : ℝ) * (v : ℝ) ^ (-a) ≤ ∑ x ∈ Icc u v, ((x : ℕ) : ℝ) ^ (-a) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x hx
  rw [Finset.mem_Icc] at hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  exact rpow_le_rpow_of_nonpos hx0 (by exact_mod_cast hx.2) (by linarith)

/-- Monotonicity of `x ↦ x^(-a)` on positive reals, in the form used repeatedly. -/
lemma rpow_neg_le_of_le (a : ℝ) (ha0 : 0 ≤ a) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y ^ (-a) ≤ x ^ (-a) :=
  rpow_le_rpow_of_nonpos hx hxy (by linarith)

/-- **Convolution bound** (Lemma 2.3): for `0 ≤ a, b < 1` and `m ≥ 1`,
`Σ_{0<x<m} x^(-a) (m-x)^(-b) ≤ (m/2)^(1-a-b) (1/(1-a) + 1/(1-b))`. -/
theorem conv_le (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) (m : ℕ)
    (hm : 1 ≤ m) :
    ∑ x ∈ Ioo 0 m, ((x : ℕ) : ℝ) ^ (-a) * (((m - x : ℕ) : ℕ) : ℝ) ^ (-b) ≤
      ((m : ℝ) / 2) ^ (1 - a - b) * (1 / (1 - a) + 1 / (1 - b)) := by
  have ha' : 0 < 1 - a := by linarith
  have hb' : 0 < 1 - b := by linarith
  have hm2 : (0 : ℝ) < (m : ℝ) / 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set h := (m : ℝ) / 2 with hh
  -- split according to `2x ≤ m`
  rw [← Finset.sum_filter_add_sum_filter_not (Ioo 0 m) (fun x => 2 * x ≤ m)]
  have hhalf : ((m / 2 : ℕ) : ℝ) ≤ h := by
    rw [hh, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : (m / 2) * 2 ≤ m := Nat.div_mul_le_self m 2
    exact_mod_cast this
  -- first part
  have P1 : ∑ x ∈ (Ioo 0 m).filter (fun x => 2 * x ≤ m),
      ((x : ℕ) : ℝ) ^ (-a) * (((m - x : ℕ) : ℕ) : ℝ) ^ (-b) ≤ h ^ (1 - a - b) / (1 - a) := by
    calc _ ≤ ∑ x ∈ (Ioo 0 m).filter (fun x => 2 * x ≤ m), ((x : ℕ) : ℝ) ^ (-a) * h ^ (-b) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_filter, Finset.mem_Ioo] at hx
          apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (Nat.cast_nonneg _) _)
          apply rpow_neg_le_of_le b hb0 hm2
          rw [hh, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have : m ≤ (m - x) * 2 := by omega
          have h2 : ((m : ℕ) : ℝ) ≤ ((m - x : ℕ) : ℝ) * 2 := by exact_mod_cast this
          exact h2
      _ ≤ ∑ x ∈ Icc 1 (m / 2), ((x : ℕ) : ℝ) ^ (-a) * h ^ (-b) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            rw [Finset.mem_filter, Finset.mem_Ioo] at hx
            rw [Finset.mem_Icc]; omega
          · intro x _ _
            exact mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg hm2.le _)
      _ = (∑ x ∈ Icc 1 (m / 2), ((x : ℕ) : ℝ) ^ (-a)) * h ^ (-b) := by rw [Finset.sum_mul]
      _ ≤ (h ^ (1 - a) / (1 - a)) * h ^ (-b) := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hm2.le _)
          refine (sum_rpow_neg_le a ha0 ha1 (m / 2)).trans ?_
          apply div_le_div_of_nonneg_right _ ha'.le
          exact rpow_le_rpow (Nat.cast_nonneg _) hhalf ha'.le
      _ = h ^ (1 - a - b) / (1 - a) := by
          rw [div_mul_eq_mul_div, ← rpow_add hm2]; ring_nf
  -- second part
  have P2 : ∑ x ∈ (Ioo 0 m).filter (fun x => ¬ 2 * x ≤ m),
      ((x : ℕ) : ℝ) ^ (-a) * (((m - x : ℕ) : ℕ) : ℝ) ^ (-b) ≤ h ^ (1 - a - b) / (1 - b) := by
    calc _ ≤ ∑ x ∈ (Ioo 0 m).filter (fun x => ¬ 2 * x ≤ m),
            h ^ (-a) * (((m - x : ℕ) : ℕ) : ℝ) ^ (-b) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_filter, Finset.mem_Ioo] at hx
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (Nat.cast_nonneg _) _)
          apply rpow_neg_le_of_le a ha0 hm2
          rw [hh, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have : m ≤ x * 2 := by omega
          exact_mod_cast this
      _ = h ^ (-a) * ∑ x ∈ (Ioo 0 m).filter (fun x => ¬ 2 * x ≤ m),
            (((m - x : ℕ) : ℕ) : ℝ) ^ (-b) := by rw [Finset.mul_sum]
      _ ≤ h ^ (-a) * ∑ y ∈ Icc 1 (m / 2), ((y : ℕ) : ℝ) ^ (-b) := by
          apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hm2.le _)
          rw [← Finset.sum_image (f := fun y : ℕ => ((y : ℕ) : ℝ) ^ (-b)) (g := fun x => m - x)]
          · apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro y hy
              rw [Finset.mem_image] at hy
              obtain ⟨x, hx, rfl⟩ := hy
              rw [Finset.mem_filter, Finset.mem_Ioo] at hx
              rw [Finset.mem_Icc]; omega
            · intro y _ _; exact rpow_nonneg (Nat.cast_nonneg _) _
          · intro x hx y hy hxy
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hx hy
            simp only at hxy
            omega
      _ ≤ h ^ (-a) * (h ^ (1 - b) / (1 - b)) := by
          apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hm2.le _)
          refine (sum_rpow_neg_le b hb0 hb1 (m / 2)).trans ?_
          apply div_le_div_of_nonneg_right _ hb'.le
          exact rpow_le_rpow (Nat.cast_nonneg _) hhalf hb'.le
      _ = h ^ (1 - a - b) / (1 - b) := by
          rw [mul_div_assoc', ← rpow_add hm2]; ring_nf
  calc _ ≤ h ^ (1 - a - b) / (1 - a) + h ^ (1 - a - b) / (1 - b) := add_le_add P1 P2
    _ = _ := by ring

end PliegoAnalytic
