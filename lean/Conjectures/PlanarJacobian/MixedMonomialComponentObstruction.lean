import Mathlib

namespace Conjectures.PlanarJacobian.MixedMonomialComponentObstructionAux

private lemma coeff_monomial_mul {k : Type*} [CommSemiring k] (s t : Fin 2 →₀ ℕ) (c : k)
    (P : MvPolynomial (Fin 2) k) :
    (MvPolynomial.monomial s c * P).coeff t =
      if s ≤ t then c * P.coeff (t - s) else 0 := by
  classical
  rw [MvPolynomial.coeff_monomial_mul']

private lemma coeff_pderiv_eq {k : Type*} [CommSemiring k] (i : Fin 2) (t : Fin 2 →₀ ℕ)
    (P : MvPolynomial (Fin 2) k) :
    (MvPolynomial.pderiv i P).coeff t =
      ((t i + 1 : ℕ) : k) * P.coeff (t + Finsupp.single i 1) := by
  rw [MvPolynomial.coeff_pderiv, mul_comm, Nat.cast_add, Nat.cast_one]

private noncomputable def mkIdx (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma mkIdx_apply_zero (a b : ℕ) : mkIdx a b 0 = a := by
  simp [mkIdx]

private lemma mkIdx_apply_one (a b : ℕ) : mkIdx a b 1 = b := by
  simp [mkIdx]

private lemma mkIdx_le_iff (a1 b1 a2 b2 : ℕ) :
    mkIdx a1 b1 ≤ mkIdx a2 b2 ↔ a1 ≤ a2 ∧ b1 ≤ b2 := by
  rw [Finsupp.le_def]
  constructor
  · intro h
    exact ⟨by simpa [mkIdx] using h 0, by simpa [mkIdx] using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa [mkIdx] using h0
    · simpa [mkIdx] using h1

private lemma mkIdx_sub (a1 b1 a2 b2 : ℕ) :
    mkIdx a1 b1 - mkIdx a2 b2 = mkIdx (a1 - a2) (b1 - b2) := by
  ext i
  fin_cases i <;> simp [mkIdx]

private lemma mkIdx_add_single_zero (a b : ℕ) :
    mkIdx a b + Finsupp.single 0 1 = mkIdx (a + 1) b := by
  ext i
  fin_cases i <;> simp [mkIdx]

private lemma mkIdx_add_single_one (a b : ℕ) :
    mkIdx a b + Finsupp.single 1 1 = mkIdx a (b + 1) := by
  ext i
  fin_cases i <;> simp [mkIdx]

private lemma monomial_eq_C_mul_X_pow {k : Type*} [CommSemiring k] (c : k) (a b : ℕ) :
    MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2)) ^ a * (MvPolynomial.X (1 : Fin 2)) ^ b =
      MvPolynomial.monomial (mkIdx a b) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one, mkIdx]

end Conjectures.PlanarJacobian.MixedMonomialComponentObstructionAux

theorem Conjectures.PlanarJacobian.MixedMonomialComponentObstruction : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (e m : ℕ) (a c : k), 0 < e → 0 < m → a ≠ 0 → c ≠ 0 →
      ∀ Q : A, J (X 0 + MvPolynomial.C a * X 0 ^ e * X 1 ^ m) Q ≠ MvPolynomial.C c) := by
  classical
  open Conjectures.PlanarJacobian.MixedMonomialComponentObstructionAux in
  intro k _ _ A X J e m a c he hm ha hc Q hJ
  have hp0 : MvPolynomial.pderiv 0 (X 0 + MvPolynomial.C a * X 0 ^ e * X 1 ^ m) =
      1 + MvPolynomial.monomial (mkIdx (e - 1) m) (a * (e : k)) := by
    rw [map_add, MvPolynomial.pderiv_X_self, mul_assoc, MvPolynomial.pderiv_C_mul,
      Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [mul_zero, zero_add, mul_one, smul_eq_mul]
    rw [← MvPolynomial.C_eq_natCast, ← monomial_eq_C_mul_X_pow, map_mul]
    ring
  have hp1 : MvPolynomial.pderiv 1 (X 0 + MvPolynomial.C a * X 0 ^ e * X 1 ^ m) =
      MvPolynomial.monomial (mkIdx e (m - 1)) (a * (m : k)) := by
    rw [map_add, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
      mul_assoc, MvPolynomial.pderiv_C_mul, Derivation.leibniz, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
    rw [← MvPolynomial.C_eq_natCast, ← monomial_eq_C_mul_X_pow, map_mul]
    ring
  have hJ_expand : MvPolynomial.pderiv 1 Q +
      MvPolynomial.monomial (mkIdx (e - 1) m) (a * (e : k)) * MvPolynomial.pderiv 1 Q -
      MvPolynomial.monomial (mkIdx e (m - 1)) (a * (m : k)) * MvPolynomial.pderiv 0 Q =
      MvPolynomial.C c := by
    dsimp [J] at hJ
    rw [hp0, hp1, add_mul, one_mul] at hJ
    exact hJ
  let q : ℕ → k := fun j => Q.coeff (mkIdx (j * (e - 1)) (1 + j * m))
  have hq0 : q 0 = c := by
    have h0 := congrArg (fun P : A => P.coeff (mkIdx 0 0)) hJ_expand
    rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_monomial_mul, coeff_monomial_mul] at h0
    have hnot1 : ¬ (mkIdx (e - 1) m ≤ mkIdx 0 0) := by
      rw [mkIdx_le_iff]; omega
    have hnot2 : ¬ (mkIdx e (m - 1) ≤ mkIdx 0 0) := by
      rw [mkIdx_le_iff]; omega
    simp only [hnot1, hnot2, ↓reduceIte, add_zero, sub_zero] at h0
    rw [coeff_pderiv_eq, mkIdx_apply_one, mkIdx_add_single_one] at h0
    have hzero : mkIdx 0 0 = 0 := by ext i; fin_cases i <;> simp [mkIdx]
    rw [hzero, MvPolynomial.coeff_zero_C] at h0
    simpa [q] using h0
  have hq_rec : ∀ j : ℕ,
      (((1 + (j + 1) * m : ℕ) : k)) * q (j + 1) + a * ((e + j * m : ℕ) : k) * q j = 0 := by
    intro j
    have hr := congrArg (fun P : A => P.coeff (mkIdx ((j + 1) * (e - 1)) ((j + 1) * m))) hJ_expand
    have hne0 : mkIdx ((j + 1) * (e - 1)) ((j + 1) * m) ≠ 0 := by
      intro h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp [mkIdx] at h1
      omega
    rw [MvPolynomial.coeff_C, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_monomial_mul, coeff_monomial_mul] at hr
    simp only [hne0.symm, ↓reduceIte] at hr
    have hle1 : mkIdx (e - 1) m ≤ mkIdx ((j + 1) * (e - 1)) ((j + 1) * m) := by
      rw [mkIdx_le_iff]
      constructor
      · have : 1 * (e - 1) ≤ (j + 1) * (e - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : 1 * m ≤ (j + 1) * m := Nat.mul_le_mul_right _ (by omega)
        omega
    simp only [hle1, ↓reduceIte] at hr
    rw [mkIdx_sub] at hr
    have hsub1 : (j + 1) * (e - 1) - (e - 1) = j * (e - 1) := by
      rw [add_mul, one_mul, Nat.add_sub_cancel]
    have hsub2 : (j + 1) * m - m = j * m := by
      rw [add_mul, one_mul, Nat.add_sub_cancel]
    rw [hsub1, hsub2] at hr
    rw [coeff_pderiv_eq, coeff_pderiv_eq, mkIdx_apply_one, mkIdx_apply_one,
      mkIdx_add_single_one, mkIdx_add_single_one] at hr
    have hadd1 : (j + 1) * m + 1 = 1 + (j + 1) * m := by omega
    have hadd2 : j * m + 1 = 1 + j * m := by omega
    rw [hadd1, hadd2] at hr
    have hterm2 :
        (if mkIdx e (m - 1) ≤ mkIdx ((j + 1) * (e - 1)) ((j + 1) * m) then
          a * (m : k) * (MvPolynomial.pderiv 0 Q).coeff
            (mkIdx ((j + 1) * (e - 1)) ((j + 1) * m) - mkIdx e (m - 1))
        else 0) = a * (m : k) * ((j * (e - 1) : ℕ) : k) * q j := by
      by_cases hle2 : mkIdx e (m - 1) ≤ mkIdx ((j + 1) * (e - 1)) ((j + 1) * m)
      · simp only [hle2, ↓reduceIte]
        rw [mkIdx_sub, coeff_pderiv_eq, mkIdx_apply_zero, mkIdx_add_single_zero]
        rw [mkIdx_le_iff] at hle2
        have hx1 : (j + 1) * (e - 1) - e + 1 = j * (e - 1) := by
          have : (j + 1) * (e - 1) = j * (e - 1) + (e - 1) := by ring
          omega
        have hy1 : (j + 1) * m - (m - 1) = 1 + j * m := by
          have : (j + 1) * m = j * m + m := by ring
          omega
        rw [hx1, hy1]
        dsimp [q]
        ring
      · simp only [hle2, ↓reduceIte]
        rw [mkIdx_le_iff] at hle2
        have hy_le : m - 1 ≤ (j + 1) * m := by
          have : 1 * m ≤ (j + 1) * m := Nat.mul_le_mul_right _ (by omega)
          omega
        have hx_lt : (j + 1) * (e - 1) < e := by omega
        have hzero_mul : j * (e - 1) = 0 := by
          have : (j + 1) * (e - 1) = j * (e - 1) + (e - 1) := by ring
          by_cases he1 : e = 1
          · simp [he1]
          · have : j = 0 := by
              by_contra hj0
              have : 1 * (e - 1) ≤ j * (e - 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            simp [this]
        rw [hzero_mul]
        simp
    rw [hterm2] at hr
    have hcoeff_id : a * (e : k) * ((1 + j * m : ℕ) : k) * q j -
        a * (m : k) * ((j * (e - 1) : ℕ) : k) * q j =
        a * ((e + j * m : ℕ) : k) * q j := by
      have he1 : ((e - 1 : ℕ) : k) = (e : k) - 1 := by
        rw [Nat.cast_sub he, Nat.cast_one]
      push_cast
      rw [he1]
      ring
    have hhr : (((1 + (j + 1) * m : ℕ) : k)) * q (j + 1) +
        (a * (e : k) * ((1 + j * m : ℕ) : k) * q j -
          a * (m : k) * ((j * (e - 1) : ℕ) : k) * q j) = 0 := by
      dsimp [q] at hr ⊢
      linear_combination hr
    rw [hcoeff_id] at hhr
    exact hhr
  have hq_ne : ∀ j : ℕ, q j ≠ 0 := by
    intro j
    induction j with
    | zero =>
      rw [hq0]; exact hc
    | succ j ih =>
      intro h0
      have hrec := hq_rec j
      rw [h0, mul_zero, zero_add] at hrec
      have hpos : (e + j * m : ℕ) ≠ 0 := by omega
      have hcast : ((e + j * m : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr hpos
      have hprod : a * ((e + j * m : ℕ) : k) * q j ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hcast) ih
      exact hprod hrec
  set N : ℕ := Q.support.sup (fun s => s 1) + 1
  have hmem : mkIdx (N * (e - 1)) (1 + N * m) ∈ Q.support :=
    MvPolynomial.mem_support_iff.mpr (hq_ne N)
  have hle : mkIdx (N * (e - 1)) (1 + N * m) 1 ≤ Q.support.sup (fun s => s 1) :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hmem
  rw [mkIdx_apply_one] at hle
  have hNm : N ≤ N * m := Nat.le_mul_of_pos_right N hm
  omega
