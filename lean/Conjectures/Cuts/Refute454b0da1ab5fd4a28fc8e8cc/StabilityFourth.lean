import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.LowerDefs

/-! The sum of squared errors with the three omitted lines restored. -/

noncomputable section

namespace TFI.Stability

open Finset
open scoped ComplexConjugate

variable {q : ℕ} [Fact q.Prime]

theorem A_nonneg (v : ZMod q → ℂ) : 0 ≤ A v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem point_le (v : ZMod q → ℂ) (a : ZMod q) : ‖v a‖ ≤ Real.sqrt (A v) :=
  Real.le_sqrt_of_sq_le (single_le_sum (f := fun b => ‖v b‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ a))

private theorem diagonal (hq : 11 ≤ q) (v h : ZMod q → ℂ) :
    ∑ a, ‖v a * v a - h (a+a)‖ ^ 2 ≤
      (∑ a, ‖v a‖ ^ 4) + A h + 2 * A v * Real.sqrt (A h) := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hd : ∑ a, ‖h (a+a)‖ ^ 2 = A h := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod q) h2) _ _ fun a => ?_
    change ‖h (a+a)‖ ^ 2 = ‖h (2*a)‖ ^ 2
    rw [two_mul]
  calc
    _ ≤ ∑ a, (‖v a‖ ^ 4 + ‖h (a+a)‖ ^ 2 + 2 * ‖v a‖ ^ 2 * Real.sqrt (A h)) := by
      refine sum_le_sum fun a _ => ?_
      have hn := sq_le_sq₀ (norm_nonneg (v a * v a - h (a+a))) (by positivity : 0 ≤ ‖v a * v a‖ + ‖h (a+a)‖)
      have he := hn.mpr (norm_sub_le _ _)
      rw [norm_mul] at he
      linarith only [he, mul_le_mul_of_nonneg_left (point_le h (a+a)) (sq_nonneg ‖v a‖)]
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, hd, ← sum_mul, ← mul_sum]; rfl

private theorem full_le (hq : 11 ≤ q) (v h : ZMod q → ℂ) (hv : v 0 = 0) :
    ∑ a, ∑ b, ‖v a * v b - h (a+b)‖ ^ 2 ≤
      V v h + 3 * A h + (∑ a, ‖v a‖ ^ 4) + 2 * A v * Real.sqrt (A h) := by
  have hb : (∑ a, ∑ b, ‖v a * v b - h (a+b)‖ ^ 2) ≤
      ∑ a, ∑ b,
        ((if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then ‖v a * v b - h (a+b)‖ ^ 2 else 0) +
          (if a = 0 then ‖h b‖ ^ 2 else 0) +
          (if b = 0 then ‖h a‖ ^ 2 else 0) +
          (if b = a then ‖v a * v a - h (a+a)‖ ^ 2 else 0)) := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases ha : a = 0
    · subst a
      simp only [hv, zero_mul, zero_add, zero_sub, norm_neg, ne_eq, not_true_eq_false,
        false_and, ite_false, ite_true]
      split <;> linarith [sq_nonneg ‖h 0‖]
    by_cases hb : b = 0
    · subst b
      simp [hv, ha, Ne.symm ha]
    by_cases hne : a = b
    · subst b
      simp [ha]
    simp [ha, hb, hne, Ne.symm hne]
  simp only [sum_add_distrib] at hb
  have h1 : (∑ a : ZMod q, ∑ b, if a = 0 then ‖h b‖ ^ 2 else 0) = A h := by
    rw [sum_comm]; simp [A]
  have h2 : (∑ a, ∑ b : ZMod q, if b = 0 then ‖h a‖ ^ 2 else 0) = A h := by
    simp [A]
  have h3 : (∑ a, ∑ b, if b = a then ‖v a * v a - h (a+a)‖ ^ 2 else 0) =
      ∑ a, ‖v a * v a - h (a+a)‖ ^ 2 := by simp
  rw [h1, h2, h3] at hb
  unfold V
  linarith only [hb, diagonal hq v h]

private theorem inner_le (v h : ZMod q → ℂ) :
    (∑ a, ∑ b, (v a * v b * conj (h (a+b))).re) ≤
      Real.sqrt (A (fun s => ∑ a, v a * v (s-a))) * Real.sqrt (A h) := by
  have he (a : ZMod q) : (∑ b, (v a * v b * conj (h (a+b))).re) =
      ∑ s, (v a * v (s-a) * conj (h s)).re := by
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => ?_
    change _ = (v a * v (a+b-a) * conj (h (a+b))).re
    rw [add_sub_cancel_left]
  simp_rw [he]
  rw [sum_comm]
  apply le_trans _ (Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun s => ‖∑ a, v a * v (s-a)‖) (fun s => ‖h s‖))
  refine sum_le_sum fun s _ => ?_
  rw [← Complex.re_sum, ← sum_mul]
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])

theorem fourth (hq : 11 ≤ q) (v h : ZMod q → ℂ) (hv : v 0 = 0) :
    A v ^ 2 + (q : ℝ) * A h -
        2 * Real.sqrt (A (fun s => ∑ a, v a * v (s-a))) * Real.sqrt (A h) ≤
      V v h + 3 * A h + (∑ a, ‖v a‖ ^ 4) + 2 * A v * Real.sqrt (A h) := by
  apply le_trans _ (full_le hq v h hv)
  have hs (z w : ℂ) : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * conj w).re := by
    simp only [Complex.sq_norm, Complex.normSq_sub]
  have hh (a : ZMod q) : (∑ b, ‖h (a+b)‖ ^ 2) = A h :=
    Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl
  have hh' : (∑ a, ∑ b, ‖h (a+b)‖ ^ 2) = (q : ℝ) * A h := by
    simp only [hh, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hv' : (∑ a, ∑ b, ‖v a * v b‖ ^ 2) = A v ^ 2 := by
    simp only [A, norm_mul, mul_pow, ← mul_sum, ← sum_mul]
    rw [sq (∑ a, ‖v a‖ ^ 2)]
  simp only [hs, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hh', hv']
  linarith only [inner_le v h]

end TFI.Stability
