import Mathlib.Basic.Sign.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.LinearAlgebra_Matrix_Adjugate_FinTwo
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.LinearAlgebra_Matrix_Charpoly_FinTwo

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/Trace/FinTwo.lean
-/

section

namespace Matrix

section CommRing

variable {R : Type*} [CommRing R]


 
theorem sq_eq_trace_smul_sub_det_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 = A.trace • A - A.det • 1 := by
  have h := A.mul_adjugate
  rw [adjugate_fin_two_eq_trace_smul_one_sub, mul_sub, Matrix.mul_smul, mul_one] at h
  rw [sq, ← h, sub_sub_cancel]

 
theorem pow_add_two_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    A ^ (n + 2) = A.trace • A ^ (n + 1) - A.det • A ^ n := by
  rw [pow_add, sq_eq_trace_smul_sub_det_smul_one_fin_two, mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, mul_one, pow_succ]

 
theorem trace_pow_add_two_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    (A ^ (n + 2)).trace = A.trace * (A ^ (n + 1)).trace - A.det * (A ^ n).trace := by
  rw [pow_add_two_fin_two, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]


 
theorem trace_pow_eq_two_of_trace_eq_two {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : A.trace = 2) (n : ℕ) : (A ^ n).trace = 2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [trace_one]
  | one => simpa using htr
  | more n h₀ h₁ => rw [trace_pow_add_two_fin_two, h₀, h₁, htr, hdet]; ring


 
theorem exists_pow_eq_smul_sub_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    ∃ a b : R, A ^ n = a • A - b • 1 := by
  induction n with
  | zero => exact ⟨0, -1, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨a * A.trace - b, a * A.det, ?_⟩
    rw [pow_succ, h, sub_mul, smul_mul_assoc, ← sq, sq_eq_trace_smul_sub_det_smul_one_fin_two,
      smul_mul_assoc, one_mul]
    module

 
theorem discr_smul_sub_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R) (a b : R) :
    (a • A - b • 1).discr = a ^ 2 * A.discr := by
  simp only [discr_fin_two, TauCeti.Matrix.det_smul_sub_smul_one_fin_two, trace_sub, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

 
theorem isParabolic_smul_of_isUnit {r : R} (hr : IsUnit r)
    {m : Matrix (Fin 2) (Fin 2) R}
    (h : m.IsParabolic) : (r • m).IsParabolic := by
  obtain ⟨u, rfl⟩ := hr
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    refine h.1 ⟨↑u⁻¹ * s, ?_⟩
    have hm : m = (↑u⁻¹ : R) • ((u : R) • m) := by rw [smul_smul, Units.inv_mul, one_smul]
    rw [hm, ← hs]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  · simpa [h.2] using discr_smul_sub_smul_one_fin_two m u 0



 
theorem exists_discr_pow_eq_sq_mul_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    ∃ a : R, (A ^ n).discr = a ^ 2 * A.discr := by
  obtain ⟨a, b, h⟩ := exists_pow_eq_smul_sub_smul_one_fin_two A n
  exact ⟨a, by rw [h, discr_smul_sub_smul_one_fin_two]⟩

 
theorem det_one_sub_eq_two_sub_trace_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) : (1 - A).det = 2 - A.trace := by
  rw [det_one_sub_fin_two, hdet]
  ring

 
theorem det_one_add_eq_two_add_trace_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) : (1 + A).det = 2 + A.trace := by
  rw [det_one_add_fin_two, hdet]
  ring

end CommRing

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]


 
theorem trace_ne_zero_or_sub_ne_zero_of_det_eq_one_fin_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) : A.trace ≠ 0 ∨ A 1 0 - A 0 1 ≠ 0 := by
  by_contra! h
  rw [trace_fin_two] at h
  rw [det_fin_two] at hdet
  rw [show A 1 1 = -A 0 0 by linarith [h.1], show A 1 0 = A 0 1 by linarith [h.2]] at hdet
  nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1)]


 
theorem two_lt_trace_pow {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) (htr : 2 < A.trace)
    {n : ℕ} (hn : n ≠ 0) : 2 < (A ^ n).trace := by
  have key (m : ℕ) : 2 ≤ (A ^ m).trace ∧ (A ^ m).trace < (A ^ (m + 1)).trace := by
    induction m with
    | zero => simpa using htr
    | succ m ih =>
      refine ⟨ih.1.trans ih.2.le, ?_⟩
      rw [trace_pow_add_two_fin_two, hdet, one_mul]
      nlinarith [ih.1, ih.2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (key m).1.trans_lt (key m).2


 
theorem two_lt_abs_trace_pow {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : 2 < |A.trace|) {n : ℕ} (hn : n ≠ 0) : 2 < |(A ^ n).trace| := by
  rcases lt_abs.mp htr with h | h
  · exact (two_lt_trace_pow hdet h hn).trans_le (le_abs_self _)
  · 
    have h' := two_lt_trace_pow (A := -A) (by simp [det_neg, hdet]) (by simpa using h) hn
    rcases n.even_or_odd with hn' | hn'
    · rw [hn'.neg_pow] at h'
      exact h'.trans_le (le_abs_self _)
    · rw [hn'.neg_pow, trace_neg] at h'
      exact h'.trans_le (neg_le_abs _)



 
theorem isHyperbolic_iff_two_lt_abs_trace {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) :
    A.IsHyperbolic ↔ 2 < |A.trace| := by
  rw [IsHyperbolic, discr_fin_two, hdet, mul_one, sub_pos, show (4 : R) = 2 ^ 2 by norm_num,
    sq_lt_sq, abs_two]


 
theorem isElliptic_iff_abs_trace_lt_two {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) :
    A.IsElliptic ↔ |A.trace| < 2 := by
  rw [IsElliptic, discr_fin_two, hdet, mul_one, sub_neg, show (4 : R) = 2 ^ 2 by norm_num,
    sq_lt_sq, abs_two]


 
theorem abs_trace_pow_le_two {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : |A.trace| ≤ 2) (n : ℕ) : |(A ^ n).trace| ≤ 2 := by
  obtain ⟨a, ha⟩ := exists_discr_pow_eq_sq_mul_fin_two A n
  rw [discr_fin_two, discr_fin_two, det_pow, hdet, one_pow] at ha
  have hA : A.trace ^ 2 ≤ 2 ^ 2 := sq_le_sq.2 (by rwa [abs_two])
  have hle : (A ^ n).trace ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg a]
  simpa using sq_le_sq.1 hle


 
theorem det_one_sub_pow_neg_of_two_lt_trace {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : 2 < A.trace) {n : ℕ} (hn : n ≠ 0) : (1 - A ^ n).det < 0 := by
  rw [det_one_sub_fin_two, det_pow, hdet, one_pow]
  linarith [two_lt_trace_pow hdet htr hn]


 
theorem det_one_sub_pow_neg_of_trace_lt_neg_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : A.trace < -2) {n : ℕ} (hn : Even n) (hn₀ : n ≠ 0) :
    (1 - A ^ n).det < 0 := by
  rw [← hn.neg_pow]
  exact det_one_sub_pow_neg_of_two_lt_trace (by simp [det_neg, hdet])
    (by rw [trace_neg]; linarith) hn₀


 
theorem det_one_sub_pow_pos_of_trace_lt_neg_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : A.trace < -2) {n : ℕ} (hn : Odd n) : 0 < (1 - A ^ n).det := by
  
  have h := two_lt_trace_pow (A := -A) (by simp [det_neg, hdet]) (by rw [trace_neg]; linarith)
    (n := n) (by rintro rfl; simp at hn)
  rw [hn.neg_pow, trace_neg] at h
  rw [det_one_sub_fin_two, det_pow, hdet, one_pow]
  linarith


 
theorem det_one_sub_pow_nonneg_of_abs_trace_le_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : |A.trace| ≤ 2) (n : ℕ) : 0 ≤ (1 - A ^ n).det := by
  rw [det_one_sub_fin_two, det_pow, hdet, one_pow]
  linarith [(abs_le.1 (abs_trace_pow_le_two hdet htr n)).2]





 
theorem sign_det_one_sub_pow_succ_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) {k : ℕ} (hk : (1 - A ^ (k + 1)).det ≠ 0) :
    (SignType.sign (1 - A ^ (k + 1)).det : ℤ) =
      SignType.sign (1 - A).det * (if (1 + A).det < 0 then -1 else 1) ^ k := by
  rw [det_one_add_eq_two_add_trace_of_det_eq_one hdet]
  rcases lt_or_ge 2 A.trace with htr | htr
  · rw [ite_eq_right (by linarith), one_pow, mul_one,
      sign_neg (det_one_sub_pow_neg_of_two_lt_trace hdet htr k.succ_ne_zero),
      sign_neg (a := (1 - A).det)
        (by simpa using det_one_sub_pow_neg_of_two_lt_trace hdet htr one_ne_zero)]
  rcases lt_or_ge A.trace (-2) with htr' | htr'
  · rw [ite_eq_left (by linarith), sign_pos (a := (1 - A).det)
      (by simpa using det_one_sub_pow_pos_of_trace_lt_neg_two hdet htr' odd_one)]
    rcases k.even_or_odd with he | ho
    · rw [sign_pos (det_one_sub_pow_pos_of_trace_lt_neg_two hdet htr' he.add_one),
        he.neg_one_pow]
      simp
    · rw [sign_neg (det_one_sub_pow_neg_of_trace_lt_neg_two hdet htr' ho.add_one
        k.succ_ne_zero), ho.neg_one_pow]
      simp
  have hpos (n : ℕ) (hn : (1 - A ^ n).det ≠ 0) : 0 < (1 - A ^ n).det :=
    (det_one_sub_pow_nonneg_of_abs_trace_le_two hdet (abs_le.2 ⟨htr', htr⟩) n).lt_of_ne' hn
  
  have hA : (1 - A ^ 1).det ≠ 0 := by
    rw [pow_one, det_one_sub_eq_two_sub_trace_of_det_eq_one hdet, sub_ne_zero]
    intro h
    apply hk
    rw [det_one_sub_eq_two_sub_trace_of_det_eq_one (by rw [det_pow, hdet, one_pow]),
      trace_pow_eq_two_of_trace_eq_two hdet h.symm, sub_self]
  rw [ite_eq_right (by linarith), sign_pos (hpos _ hk),
    sign_pos (a := (1 - A).det) (by simpa using hpos 1 hA)]
  simp

end Ordered

open scoped commutatorElement MatrixGroups in

 
theorem SpecialLinearGroup.trace_commutatorElement_fin_two {R : Type*} [CommRing R]
    (A B : SL(2, R)) :
    ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 + (B : Matrix (Fin 2) (Fin 2) R).trace ^ 2 +
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ^ 2 -
        (A : Matrix (Fin 2) (Fin 2) R).trace * (B : Matrix (Fin 2) (Fin 2) R).trace *
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace - 2 := by
  have hA := A.det_coe
  have hB := B.det_coe
  rw [det_fin_two] at hA hB
  simp only [commutatorElement_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    adjugate_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  linear_combination ((B 0 0 + B 1 1) ^ 2 - 2) * hA +
    (A 0 0 ^ 2 + 2 * A 0 1 * A 1 0 + A 1 1 ^ 2) * hB

open scoped commutatorElement MatrixGroups in

 
theorem SpecialLinearGroup.trace_commutatorElement_sub_two_fin_two {R : Type*} [CommRing R]
    (A B : SL(2, R)) :
    ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace - 2 =
      -((A : Matrix (Fin 2) (Fin 2) R) * B - B * A).det := by
  have hA := A.det_coe
  have hB := B.det_coe
  rw [det_fin_two] at hA hB
  simp only [commutatorElement_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    adjugate_fin_two, trace_fin_two, det_fin_two, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  linear_combination 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) * hB + 2 * hA

end Matrix
