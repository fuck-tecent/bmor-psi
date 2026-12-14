import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Zeta
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Polynomial.EraseLead

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/Residue.lean
-/

open Polynomial

namespace RationalFibre.ThreeP

variable {k : Type*} [Field k] {E : Type*} [Field E] [Algebra k E] {u t : E}

lemma ev_monomial (b : k[X]) (n : ℕ) : ev k u t (monomial n b) = evT k t b * u ^ n := by
  rw [ev, coe_eval₂RingHom, eval₂_monomial]

 
lemma zeta_eraseLead_gt (h : IsPureTwo k u t) (R : k[X][X]) :
    ((-(R.natDegree : ℚ) : ℚ) : WithTop ℚ) < zeta h (ev k u t R.eraseLead) := by
  by_cases h0 : R.eraseLead = 0
  · rw [h0, map_zero, AddValuation.map_zero]; exact WithTop.coe_lt_top _
  · have hlt := (eraseLead_natDegree_lt_or_eraseLead_eq_zero R).resolve_right h0
    rw [zeta_ev h h0, WithTop.coe_lt_coe]
    have : (R.eraseLead.natDegree : ℚ) < R.natDegree := by exact_mod_cast hlt
    linarith

 
theorem residue_rep (h : IsPureTwo k u t) {z : E} (hz : z ≠ 0) {d : ℕ}
    (hzd : zeta h z = ((-(d : ℚ) : ℚ) : WithTop ℚ)) :
    ∃ A B : k[X], A ≠ 0 ∧ B ≠ 0 ∧ IsCoprime A B ∧
      ((-(d : ℚ) : ℚ) : WithTop ℚ) < zeta h (z * evT k t B - u ^ d * evT k t A) := by
  classical
  obtain ⟨P, Q, hQ, hzPQ⟩ := h.gen z
  have hP : P ≠ 0 := by
    rintro rfl; rw [map_zero] at hzPQ; exact mul_ne_zero hz (ev_ne_zero h.inj hQ) hzPQ
  have hdeg : (P.natDegree : ℚ) = Q.natDegree + d := by
    have := zeta_eq h hz hQ hzPQ
    rw [hzd, WithTop.coe_eq_coe] at this
    linarith
  set a := P.leadingCoeff with ha
  set b := Q.leadingCoeff with hb
  have ha0 : a ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hb0 : b ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  have hPdec : ev k u t P = ev k u t P.eraseLead + evT k t a * u ^ P.natDegree := by
    conv_lhs => rw [← eraseLead_add_monomial_natDegree_leadingCoeff P]
    rw [map_add, ev_monomial]
  have hQdec : ev k u t Q = ev k u t Q.eraseLead + evT k t b * u ^ Q.natDegree := by
    conv_lhs => rw [← eraseLead_add_monomial_natDegree_leadingCoeff Q]
    rw [map_add, ev_monomial]
  have hPn : P.natDegree = Q.natDegree + d := by exact_mod_cast hdeg
  
  have key : u ^ Q.natDegree * (z * evT k t b - u ^ d * evT k t a) =
      ev k u t P.eraseLead - z * ev k u t Q.eraseLead := by
    have := hzPQ
    rw [hPdec, hQdec, hPn, pow_add] at this
    linear_combination this
  
  have h1 := zeta_eraseLead_gt h P
  have h2 : ((-(P.natDegree : ℚ) : ℚ) : WithTop ℚ) < zeta h (z * ev k u t Q.eraseLead) := by
    rw [AddValuation.map_mul, hzd]
    have h3 := zeta_eraseLead_gt h Q
    by_cases hQe : Q.eraseLead = 0
    · rw [hQe, map_zero, AddValuation.map_zero, WithTop.add_top]; exact WithTop.coe_lt_top _
    · rw [zeta_ev h hQe] at h3 ⊢
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      rw [WithTop.coe_lt_coe] at h3
      rw [hdeg]; linarith
  have hR : ((-(P.natDegree : ℚ) : ℚ) : WithTop ℚ) <
      zeta h (u ^ Q.natDegree * (z * evT k t b - u ^ d * evT k t a)) := by
    rw [key]
    exact lt_of_lt_of_le (lt_min h1 h2) (AddValuation.map_sub _ _ _)
  have hu0 : u ≠ 0 := by
    have : u = ev k u t X := by simp
    rw [this]; exact ev_ne_zero h.inj X_ne_zero
  have hzu : zeta h (u ^ Q.natDegree) = ((-(Q.natDegree : ℚ) : ℚ) : WithTop ℚ) := by
    rw [AddValuation.map_pow, zeta_u h, ← WithTop.coe_nsmul]; congr 1; simp
  have hlt : ((-(d : ℚ) : ℚ) : WithTop ℚ) < zeta h (z * evT k t b - u ^ d * evT k t a) := by
    by_cases h0 : z * evT k t b - u ^ d * evT k t a = 0
    · rw [h0, AddValuation.map_zero]; exact WithTop.coe_lt_top _
    · rw [AddValuation.map_mul, hzu] at hR
      have hfin := (AddValuation.ne_top_iff (zeta h)).mpr h0
      revert hR
      generalize zeta h (z * evT k t b - u ^ d * evT k t a) = q at hfin ⊢
      induction q using WithTop.recTopCoe with
      | top => exact absurd rfl hfin
      | coe q =>
        intro hR
        rw [← WithTop.coe_add, WithTop.coe_lt_coe] at hR
        rw [WithTop.coe_lt_coe]
        rw [hdeg] at hR; linarith
  
  set g := GCDMonoid.gcd a b with hg
  have hg0 : g ≠ 0 := fun h0 => hb0 ((gcd_eq_zero_iff a b).1 h0).2
  have hga : g * (a / g) = a := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left a b)
  have hgb : g * (b / g) = b := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right a b)
  refine ⟨a / g, b / g, ?_, ?_, isCoprime_div_gcd_div_gcd hb0, ?_⟩
  · intro h0; apply ha0; rw [← hga, h0, mul_zero]
  · intro h0; apply hb0; rw [← hgb, h0, mul_zero]
  · have e : z * evT k t b - u ^ d * evT k t a =
        evT k t g * (z * evT k t (b / g) - u ^ d * evT k t (a / g)) := by
      conv_lhs => rw [← hga, ← hgb]
      rw [map_mul, map_mul]; ring
    rw [e, AddValuation.map_mul, zeta_evT h hg0, zero_add] at hlt
    exact hlt

end RationalFibre.ThreeP
