import Conjectures.Goldbach.RedSparsePrimeBasisMod357.Base
namespace Sparse
open Finset
noncomputable section
lemma shift_bound {n : ℕ} [NeZero n] (c : ZMod n → ℝ) (L : ℝ)
    (j : ZMod n) (hj : j ≠ 0) :
    ‖∑ i, (c i : ℂ)*ch j i‖ ≤ ∑ i, |c i - L| := by
  have h : (∑ i, (c i : ℂ)*ch j i) = ∑ i, ((c i - L:ℝ):ℂ)*ch j i := by
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,← mul_sum,orth' hj,mul_zero,sub_zero]
  rw [h]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
    rw [norm_mul,nc,Complex.norm_real,Real.norm_eq_abs,mul_one])

lemma mod5_bound (B : Finset ℕ) (t : ℝ) (ht : ∀ a, t ≤ C B a)
    (j : ZMod 5) (hj : j ≠ 0) : ‖X B j 0‖^2 ≤ (B.card:ℝ)^2 - 5*t := by
  rw [← norm_pow,sq0]
  refine (shift_bound (C B) t j hj).trans ?_
  simp only [abs_of_nonneg (sub_nonneg.mpr (ht _)),sum_sub_distrib,mass,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul]
  norm_num

lemma sq_trace (B : Finset ℕ) : (∑ j, X B j 0 ^ 2) = 5*(C B 0:ℂ) := by
  simp_rw [sq0]
  rw [sum_comm]
  simp only [← mul_sum,orth]
  simp [mul_ite,mul_comm]

lemma re_aux (x : ℂ) (s t : ℝ) (h : ‖x‖^2 ≤ s^2 - 5*t) :
    5*t - (9/8)*s^2 ≤ (x^2).re + s*x.re := by
  have hh : (x^2).re = 2*x.re^2 - ‖x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re]
    ring
  rw [hh]
  nlinarith only [h, sq_nonneg (x.re + s/4)]
theorem five (B : Finset ℕ) (hb : ∀ p ∈ B, (p : ZMod 5) ≠ 0 ∧ (p : ZMod 7) ≠ 0)
    (t : ℝ) (ht : ∀ a, t ≤ C B a) :
    4*t - (B.card:ℝ)^2/2 ≤ C B 0 := by
  let s : ℝ := B.card
  let f (j : ZMod 5) := (X B j 0 ^ 2).re + s*(X B j 0).re
  have h : ∀ j : ZMod 5, j ≠ 0 → 5*t - (9/8)*s^2 ≤ f j :=
    fun j hj => re_aux _ _ _ (mod5_bound B t ht j hj)
  have hsum : (∑ j, f j) = 5*C B 0 := by
    simp only [f,sum_add_distrib,← mul_sum,← Complex.re_sum,sq_trace,xrow B hb]
    simp
  have he := sum_le_sum (s := (univ : Finset (ZMod 5)).erase 0)
    (fun j hj => h j (mem_erase.mp hj).1)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,nsmul_eq_mul,
    sum_erase_eq_sub (mem_univ _),hsum] at he
  have h0 : f 0 = 2*s^2 := by
    simp [f,xzero,s,pow_two,Complex.mul_re]
    ring
  rw [h0] at he
  norm_num at he
  change 4*t-s^2/2 ≤ C B 0
  linarith
end
end Sparse
