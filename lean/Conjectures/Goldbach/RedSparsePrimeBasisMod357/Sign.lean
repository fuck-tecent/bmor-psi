import Mathlib

/- The odd-sign argument was suggested by F1Justin in section 1 of
https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10099
This file gives a direct proof using the count of the nearer roots. -/
namespace Sparse
open Finset
noncomputable section

lemma coeff_ge (n : ℕ) : 1 ≤ ‖(5 : ℂ) - 2*(n:ℂ)‖ := by
  have h : (5:ℂ)-2*(n:ℂ) = ((5-2*(n:ℝ) : ℝ):ℂ) := by push_cast; rfl
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt n 2 with h|h
  · have hh : (n:ℝ) ≤ 2 := by exact_mod_cast h
    exact le_trans (by linarith : (1:ℝ) ≤ 5-2*n) (le_abs_self _)
  · have hh : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    exact le_trans (by linarith : (1:ℝ) ≤ -(5-2*n)) (neg_le_abs _)

def near (x z : ℂ) : Prop := ‖x-z‖ ≤ ‖x+z‖

lemma nearest (x z : ℂ) [Decidable (near x z)] :
    ‖x*z+z^2-2*(if near x z then (1:ℂ) else 0)*z^2‖ ≤ ‖x^2-z^2‖ := by
  have hh : 2*‖z‖ ≤ ‖x-z‖ + ‖x+z‖ := by
    have h := norm_sub_le (x+z) (x-z)
    rw [show x+z-(x-z)=2*z by ring,norm_mul] at h
    norm_num at h
    linarith
  rw [sq_sub_sq,norm_mul]
  by_cases h : near x z
  · rw [if_pos h,show x*z+z^2-2*1*z^2=(x-z)*z by ring,norm_mul,mul_comm]
    unfold near at h
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · rw [if_neg h,show x*z+z^2-2*0*z^2=(x+z)*z by ring,norm_mul]
    unfold near at h
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

theorem odd_five (x : ZMod 5 → ℂ) (q : ℂ) (e : ℝ)
    (hx : ∑ j, x j = 0) (he : ∀ j, ‖x j ^ 2 - q‖ ≤ e) :
    ‖x 0‖ ^ 2 ≤ 6*e := by
  classical
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq q (by decide : (0:ℕ)<2)
  subst q
  let S := univ.filter (fun j => near (x j) z)
  let f (j : ZMod 5) : ℂ := x j*z + z^2 - 2*(if near (x j) z then 1 else 0)*z^2
  have hnorm : ‖∑ j, f j‖ ≤ 5*e := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : ZMod 5, e := sum_le_sum fun j _ => (nearest _ _).trans (he j)
      _ = _ := by simp [ZMod.card,nsmul_eq_mul]
  have hsum : (∑ j, f j) = (5 - 2*(S.card : ℂ))*z^2 := by
    simp only [f,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,hx,sum_const,
      card_univ,ZMod.card,nsmul_eq_mul,sum_boole,S]
    push_cast
    ring
  rw [hsum,norm_mul] at hnorm
  have hq : ‖z^2‖ ≤ 5*e :=
    (le_mul_of_one_le_left (norm_nonneg _) (coeff_ge S.card)).trans hnorm
  have h := norm_sub_le (x 0 ^ 2-z^2) (-z^2)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_pow] at h
  linarith [he 0]
end
end Sparse
