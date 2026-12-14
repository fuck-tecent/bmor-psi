import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Primitive.lean
-/

open MvPolynomial

namespace RationalFibre

variable {K : Type*} [Field K]

 

 
theorem totalDegree_aeval_poly {H : Poly2 K} (hH : 0 < H.totalDegree) (h : Polynomial K) :
    (Polynomial.aeval H h).totalDegree = h.natDegree * H.totalDegree := by
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  have hpow : ∀ n : ℕ, (H ^ n).totalDegree = n * H.totalDegree := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero n hH0) hH0, ih]; ring
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn]
      simp
    · have hne : h ≠ 0 := by rintro rfl; simp at hn; exact hn0 hn.symm
      have hlead : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      
      have hsplit : h = h.eraseLead + Polynomial.C h.leadingCoeff * Polynomial.X ^ n := by
        rw [← hn, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff]
      have htop : (Polynomial.aeval H (Polynomial.C h.leadingCoeff * Polynomial.X ^ n)).totalDegree
          = n * H.totalDegree := by
        simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        rw [MvPolynomial.algebraMap_eq,
          totalDegree_mul_of_isDomain (by simpa using hlead) (pow_ne_zero n hH0), totalDegree_C, hpow]
        ring
      have hlow : (Polynomial.aeval H h.eraseLead).totalDegree < n * H.totalDegree := by
        by_cases he : h.eraseLead = 0
        · rw [he]; simp only [map_zero, totalDegree_zero]
          exact Nat.mul_pos (Nat.pos_of_ne_zero hn0) hH
        · have hlt : h.eraseLead.natDegree < n := by
            rw [← hn]; exact Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero h |>.resolve_right he
          rw [ih _ hlt _ rfl]
          exact Nat.mul_lt_mul_of_pos_right hlt hH
      rw [hsplit, map_add, add_comm, totalDegree_add_eq_left_of_totalDegree_lt (by rw [htop]; exact hlow),
        htop]

 




 
theorem natDegree_eq_one_of_isKeller [CharZero K] {F G H : Poly2 K} {h : Polynomial K}
    (hK : IsKeller F G) (hF : F = Polynomial.aeval H h) : h.natDegree = 1 := by
  have hJ : jac F G = Polynomial.aeval H (Polynomial.derivative h) * jac H G := by
    rw [hF, jac_aeval_poly_left]
  have hu : IsUnit (Polynomial.aeval H (Polynomial.derivative h)) := by
    have : IsUnit (Polynomial.aeval H (Polynomial.derivative h) * jac H G) := hJ ▸ hK
    exact isUnit_of_mul_isUnit_left this
  have hHpos : 0 < H.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply jac_ne_zero_of_isKeller hK
    rw [hJ, h0, jac_C_left, mul_zero]
  have hdeg : (Polynomial.aeval H (Polynomial.derivative h)).totalDegree = 0 :=
    ((isUnit_iff_totalDegree_of_isReduced).mp hu).2
  rw [totalDegree_aeval_poly hHpos] at hdeg
  have hd0 : (Polynomial.derivative h).natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hdeg with h1 | h1
    · exact h1
    · omega
  have hFpos := totalDegree_pos_left_of_isKeller hK
  rw [hF, totalDegree_aeval_poly hHpos] at hFpos
  have hpos : 0 < h.natDegree := Nat.pos_of_mul_pos_right hFpos
  have hd := Polynomial.natDegree_derivative h
  omega

 

 
lemma totalDegree_pderiv_lt (i : Fin 2) {P : Poly2 K} (hP : 0 < P.totalDegree) :
    (pderiv i P).totalDegree < P.totalDegree := by
  rw [totalDegree, Finset.sup_lt_iff hP]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hm' : P.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm
  have := le_totalDegree (mem_support_iff.mpr hm')
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  omega

 
lemma eq_C_of_pderiv_eq_zero [CharZero K] {P : Poly2 K} (h : ∀ i, pderiv i P = 0) :
    P = C (P.coeff 0) := by
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [hm]
  · have : ∃ i, m i ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hm (Finsupp.ext fun i => by rw [hcon i]; rfl).symm
    obtain ⟨i, hi⟩ := this
    have hm2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have hc : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [h i]; simp
    rw [coeff_pderiv, hm2] at hc
    rcases mul_eq_zero.mp hc with h1 | h1
    · exact h1
    · exfalso
      have h2 : (((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 : ℕ) : K) = 0 := by
        push_cast; exact h1
      exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.mp h2)


 
theorem polyMap_injective_of_isKeller [CharZero K] {F G : Poly2 K} (hK : IsKeller F G) :
    Function.Injective (polyMap F G) := by
  rw [injective_iff_map_eq_zero]
  intro P
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    intro hP
    have hder : ∀ j, polyMap F G (pderiv j P) = 0 := by
      have h0 := congrArg (pderiv (0 : Fin 2)) hP
      have h1 := congrArg (pderiv (1 : Fin 2)) hP
      simp only [polyMap, pderiv_aeval, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hA : polyMap F G (pderiv 0 P) * jac F G = 0 := by
        simp only [polyMap, jac]
        linear_combination (pderiv 1 G) * h0 - (pderiv 0 G) * h1
      have hB : polyMap F G (pderiv 1 P) * jac F G = 0 := by
        simp only [polyMap, jac]
        linear_combination (pderiv 0 F) * h1 - (pderiv 1 F) * h0
      intro j
      fin_cases j
      · exact (mul_eq_zero.mp hA).resolve_right (jac_ne_zero_of_isKeller hK)
      · exact (mul_eq_zero.mp hB).resolve_right (jac_ne_zero_of_isKeller hK)
    have hzero : ∀ j, pderiv j P = 0 := by
      intro j
      by_cases hn0 : n = 0
      · subst hn0
        rw [totalDegree_eq_zero_iff_eq_C] at hn
        rw [hn, pderiv_C]
      · have hlt : (pderiv j P).totalDegree < n := by
          rw [← hn]; exact totalDegree_pderiv_lt j (by omega)
        exact ih _ hlt _ rfl (hder j)
    have hC := eq_C_of_pderiv_eq_zero hzero
    rw [hC] at hP ⊢
    simp only [polyMap, aeval_C, MvPolynomial.algebraMap_eq] at hP
    exact hP

 
theorem algebraicIndependent_of_isKeller [CharZero K] {F G : Poly2 K} (hK : IsKeller F G) :
    AlgebraicIndependent K ![F, G] := by
  rw [algebraicIndependent_iff_injective_aeval]
  exact polyMap_injective_of_isKeller hK

end RationalFibre
