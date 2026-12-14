import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigChar
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigNormBasic

namespace TFI.Rig
open Finset

variable {q : ℕ} [Fact q.Prime]

/- Squaring the character convolution produces a diagonal of size q and
a negative rank-one term. -/
private theorem shift_energy (g : ZMod q → ℝ)
    (hc : ∀ u v : ZMod q, (∑ x, χ (u-x) * χ (v-x)) =
      (if u = v then (q:ℝ) else 0) - 1) :
    (∑ x, (∑ u, g u * χ (u-x)) ^ 2) = (q:ℝ) * ∑ u, g u ^ 2 - (∑ u, g u) ^ 2 := by
  calc
    _ = ∑ x, ∑ u, ∑ v, g u * g v * (χ (u-x) * χ (v-x)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    _ = ∑ u, ∑ v, g u * g v * ((if u = v then (q:ℝ) else 0) - 1) := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [← mul_sum, hc]
    _ = _ := by
      simp only [mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq,
        mem_univ, ite_true, ← mul_sum, ← sum_mul]
      simp only [sq, mul_comm]

private theorem quad_reindex (a : ZMod q) (g : ZMod q → ℝ) :
    (∑ h, χ (a-h) * A g h) = ∑ z, g z * ∑ u, g u * χ (u - (z-a)) := by
  simp only [A, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  refine Fintype.sum_equiv (Equiv.subLeft z) _ _ fun h => ?_
  change χ (a-h) * (g z * g (z-h)) = g z * (g (z-h) * χ (z-h - (z-a)))
  rw [show z-h - (z-a) = a-h by abel]
  ring

private theorem quad_full (a : ZMod q) (g : ZMod q → ℝ) :
    (∑ h, Y a h * A g h) = 2 * ∑ z, g z * ∑ u, g u * χ (u - (z-a)) := by
  have he (h : ZMod q) : A g (-h) = A g h := by
    unfold A
    refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun z => ?_
    change g z * g (z - -h) = g (z+h) * g (z+h-h)
    rw [add_sub_cancel_right, sub_neg_eq_add, mul_comm]
  have hp : (∑ h, χ (a+h) * A g h) = ∑ h, χ (a-h) * A g h := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun h => ?_
    change χ (a+h) * A g h = χ (a - -h) * A g (-h)
    rw [sub_neg_eq_add, he]
  simp only [Y, add_mul, sum_add_distrib, hp, two_mul, quad_reindex]

theorem weighted_quad (h8 : q % 8 = 3) (a : ZMod q) (g : ZMod q → ℝ) :
    |∑ h, Y a h * A g h| ≤ 2 * Real.sqrt q * nrm g ^ 2 := by
  have hc (u v : ZMod q) : (∑ x, χ (u-x) * χ (v-x)) =
      (if u = v then (q:ℝ) else 0) - 1 := by
    refine Eq.trans ?_ (χ_shift h8 u v)
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
    change χ (u-x) * χ (v-x) = χ (-x+u) * χ (-x+v)
    rw [sub_eq_add_neg, sub_eq_add_neg, add_comm u, add_comm v]
  let F (x : ZMod q) := ∑ u, g u * χ (u - x)
  have hen : (∑ z, F (z-a) ^ 2) ≤ (q:ℝ) * ∑ u, g u ^ 2 := by
    have e : (∑ z, F (z-a) ^ 2) = ∑ z, F z ^ 2 :=
      (Equiv.subRight a).sum_comp (fun z => F z ^ 2)
    rw [e, show (∑ z, F z ^ 2) = _ from shift_energy g hc]
    exact sub_le_self _ (sq_nonneg _)
  have hb : |∑ z, g z * F (z-a)| ≤ Real.sqrt q * nrm g ^ 2 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    refine (sum_mul_sq_le_sq_mul_sq univ g (fun z => F (z-a))).trans ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), nrm_sq]
    exact (mul_le_mul_of_nonneg_left hen (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by ring)
  rw [quad_full, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/- On the square support, twice the indicator is bounded by the function
1 + χ, whose squared norm is at most 2q. -/
theorem weighted_linear (h8 : q % 8 = 3) (a : ZMod q) {g : ZMod q → ℝ}
    (hs : supp g) :
    4 * |∑ z, g z * χ (2*a-z)| ≤ 3 * Real.sqrt q * nrm g := by
  let f (z : ZMod q) := (1 + χ z) * χ (2*a-z)
  have he : (∑ z, g z * f z) = 2 * ∑ z, g z * χ (2*a-z) := by
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : χ z = 1
    · simp only [f, hz]
      ring
    · simp [hs z hz]
  have hn : nrm f ^ 2 ≤ 2 * (q:ℝ) := by
    rw [nrm_sq]
    calc
      _ ≤ ∑ z : ZMod q, (2 + 2*χ z) := by
        refine sum_le_sum fun z _ => ?_
        have hsq (u : ZMod q) : χ u ^ 2 ≤ 1 := by
          rw [χ_sq]; split <;> norm_num
        unfold f
        rw [mul_pow]
        exact (mul_le_of_le_one_right (sq_nonneg _) (hsq _)).trans
          (by nlinarith only [hsq z])
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, χ_sum h8, sum_const]
        simp [ZMod.card, mul_comm]
  have hb : 2 * nrm f ≤ 3 * Real.sqrt q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hn, Nat.cast_nonneg (α := ℝ) q]
  have h := dot_le g f
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith only [h,mul_le_mul_of_nonneg_right hb (nrm_nonneg g)]

end TFI.Rig
