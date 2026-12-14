import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases

namespace DegreeWindow

open MvPolynomial

variable {k : Type*} [Field k]

private theorem rectangle_pow_degree (R : MvPolynomial (Fin 2) k)
    (hR : R ≠ 0) (i : ℕ) : (R^i).totalDegree = i * R.totalDegree := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hR) hR, ih, Nat.succ_mul]

/-- Termwise degree calculation, following the private term_degree argument
    in Conjectures.PlanarJacobian.FourLayerInverseDirectionCriterion. -/
theorem rectangle_term_degree (F : Fin 2 → MvPolynomial (Fin 2) k)
    (h0 : F 0 ≠ 0) (h1 : F 1 ≠ 0) (e : Fin 2 →₀ ℕ) {c : k} (hc : c ≠ 0) :
    (bind₁ F (monomial e c)).totalDegree =
      e 0 * (F 0).totalDegree + e 1 * (F 1).totalDegree := by
  classical
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, bind₁_X_right, bind₁_C_right]
  rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hc)
        (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)),
      totalDegree_C, zero_add, totalDegree_mul_of_isDomain (pow_ne_zero _ h0) (pow_ne_zero _ h1),
      rectangle_pow_degree _ h0, rectangle_pow_degree _ h1]

/-- The occupied upper right corner is the unique maximal term for every
    strictly positive weight vector. Its image cannot be cancelled. -/
theorem rectangle_degree (P : MvPolynomial (Fin 2) k) (a b : ℕ)
    (h : ∀ e ∈ P.support, e 0 ≤ a ∧ e 1 ≤ b)
    (htop : ∃ e ∈ P.support, e 0 = a ∧ e 1 = b)
    (F : Fin 2 → MvPolynomial (Fin 2) k)
    (h0 : 0 < (F 0).totalDegree) (h1 : 0 < (F 1).totalDegree) :
    (bind₁ F P).totalDegree = a * (F 0).totalDegree + b * (F 1).totalDegree := by
  classical
  have hn0 : F 0 ≠ 0 := by
    intro hz
    simp [hz] at h0
  have hn1 : F 1 ≠ 0 := by
    intro hz
    simp [hz] at h1
  let term (e : Fin 2 →₀ ℕ) := bind₁ F (monomial e (P.coeff e))
  have hterm (e) (he : e ∈ P.support) :
      (term e).totalDegree = e 0 * (F 0).totalDegree + e 1 * (F 1).totalDegree :=
    rectangle_term_degree F hn0 hn1 e (mem_support_iff.mp he)
  let w := a * (F 0).totalDegree + b * (F 1).totalDegree
  by_cases hw : 0 < w
  · obtain ⟨d, hd, hd0, hd1⟩ := htop
    have eq : bind₁ F P = term d + ∑ e ∈ P.support.erase d, term e := by
      conv_lhs => rw [P.as_sum, map_sum]
      exact (Finset.add_sum_erase _ _ hd).symm
    have high : (term d).totalDegree = w := by rw [hterm d hd, hd0, hd1]
    have low : (∑ e ∈ P.support.erase d, term e).totalDegree < w := by
      apply lt_of_le_of_lt (totalDegree_finsetSum ..)
      apply (Finset.sup_lt_iff hw).mpr
      intro e he
      obtain ⟨hne, hem⟩ := Finset.mem_erase.mp he
      obtain ⟨hx, hy⟩ := h e hem
      rw [hterm e hem]
      rcases hx.eq_or_lt with heq | hlt
      · have hlt : e 1 < b := by
          apply lt_of_le_of_ne hy
          intro heq'
          apply hne
          apply Finsupp.ext
          intro i
          fin_cases i
          · exact heq.trans hd0.symm
          · exact heq'.trans hd1.symm
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hx)
          (Nat.mul_lt_mul_of_pos_right hlt h1)
      · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt h0)
          (Nat.mul_le_mul_right _ hy)
    rw [eq, totalDegree_add_eq_left_of_totalDegree_lt (low.trans_eq high.symm), high]
  · have upper : (bind₁ F P).totalDegree ≤ w := by
      conv_lhs => rw [P.as_sum, map_sum]
      apply totalDegree_finsetSum_le
      intro e he
      obtain ⟨hx, hy⟩ := h e he
      exact (hterm e he).trans_le
        (Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy))
    change (bind₁ F P).totalDegree = w
    omega

end DegreeWindow
