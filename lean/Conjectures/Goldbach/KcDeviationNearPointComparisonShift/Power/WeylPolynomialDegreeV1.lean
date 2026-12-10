import Mathlib

open Polynomial

noncomputable section
namespace KcNpcShift

def polyForwardDiff (P : Polynomial ℝ) (h : ℝ) : Polynomial ℝ :=
  Polynomial.taylor h P - P

theorem polyForwardDiff_eval (P : Polynomial ℝ) (h x : ℝ) :
    (polyForwardDiff P h).eval x = P.eval (x + h) - P.eval x := by
  simp only [polyForwardDiff, Polynomial.eval_sub, Polynomial.taylor_apply,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

theorem taylor_coeff_top (P : Polynomial ℝ) (d : ℕ) (hP : P.natDegree ≤ d) (h : ℝ) :
    (Polynomial.taylor h P).coeff d = P.coeff d := by
  by_cases he : P.natDegree = d
  · rw [← he, Polynomial.coeff_taylor_natDegree, Polynomial.coeff_natDegree]
  · have hlt : P.natDegree < d := by omega
    have hlt' : (Polynomial.taylor h P).natDegree < d := by
      simpa only [Polynomial.natDegree_taylor] using hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt',
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

theorem polyForwardDiff_natDegree (P : Polynomial ℝ) (d : ℕ)
    (hP : P.natDegree ≤ d) (h : ℝ) :
    (polyForwardDiff P h).natDegree ≤ d - 1 := by
  have hpre : (polyForwardDiff P h).natDegree ≤ d := by
    unfold polyForwardDiff
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_taylor]
    exact max_le hP hP
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases he : j = d
  · subst j
    rw [polyForwardDiff, Polynomial.coeff_sub, taylor_coeff_top P d hP h, sub_self]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hpre.trans_lt (by omega))

theorem polyForwardDiff_leading_slot (P : Polynomial ℝ) (d : ℕ)
    (hd : 1 ≤ d) (hP : P.natDegree ≤ d) (h : ℝ) :
    (polyForwardDiff P h).coeff (d - 1) = (d : ℝ) * h * P.coeff d := by
  have hHD : (Polynomial.hasseDeriv (d - 1) P).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_hasseDeriv_le P (d - 1)).trans ?_
    omega
  have hd' : 1 + (d - 1) = d := by omega
  have hc : d.choose (d - 1) = d := by
    cases d with
    | zero => omega
    | succ k => simpa using Nat.choose_succ_self_right k
  have heval : (Polynomial.hasseDeriv (d - 1) P).eval h =
      ((d : ℝ) * P.coeff d) * h + P.coeff (d - 1) := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hHD]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.hasseDeriv_coeff, hd', hc, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul]
  rw [polyForwardDiff, Polynomial.coeff_sub, Polynomial.taylor_coeff, heval]
  ring

theorem polyForwardDiff_nat_eval (P : Polynomial ℝ) (h n : ℕ) :
    (polyForwardDiff P (h : ℝ)).eval (n : ℝ) =
      P.eval ((n + h : ℕ) : ℝ) - P.eval (n : ℝ) := by
  simpa only [Nat.cast_add] using polyForwardDiff_eval P (h : ℝ) (n : ℝ)

theorem polyForwardDiff_int_eval (P : Polynomial ℝ) (h n : ℤ) :
    (polyForwardDiff P (h : ℝ)).eval (n : ℝ) =
      P.eval ((n + h : ℤ) : ℝ) - P.eval (n : ℝ) := by
  simpa only [Int.cast_add] using polyForwardDiff_eval P (h : ℝ) (n : ℝ)

end KcNpcShift
