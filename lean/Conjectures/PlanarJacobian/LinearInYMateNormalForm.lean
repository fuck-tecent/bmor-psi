import Mathlib

namespace LinearInYMateAux

noncomputable section

open Polynomial MvPolynomial

private def toPoly (k : Type*) [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private def fromPoly (k : Type*) [Field k] :
    Polynomial (Polynomial k) →+* MvPolynomial (Fin 2) k :=
  Polynomial.eval₂RingHom
    ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)).toRingHom)
    (MvPolynomial.X 1)

private lemma toPoly_X0 (k : Type*) [Field k] :
    toPoly k (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [toPoly]

private lemma toPoly_X1 (k : Type*) [Field k] :
    toPoly k (MvPolynomial.X 1) = Polynomial.X := by
  simp [toPoly]

private lemma toPoly_C (k : Type*) [Field k] (r : k) :
    toPoly k (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  simp [toPoly, Polynomial.algebraMap_eq]

private lemma toPoly_aeval_X0 (k : Type*) [Field k] (g : Polynomial k) :
    toPoly k (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) g) = Polynomial.C g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | monomial n r =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
        toPoly_C, toPoly_X0, ← Polynomial.C_pow, ← Polynomial.C_mul,
        Polynomial.C_mul_X_pow_eq_monomial]

private lemma fromPoly_toPoly (k : Type*) [Field k] (F : MvPolynomial (Fin 2) k) :
    fromPoly k (toPoly k F) = F := by
  induction F using MvPolynomial.induction_on with
  | C r =>
      simp [fromPoly, toPoly]
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | mul_X p i hp =>
      by_cases hi : i = 0
      · subst hi
        rw [map_mul, map_mul, hp, toPoly_X0]
        simp [fromPoly]
      · have hi1 : i = 1 := by omega
        subst hi1
        rw [map_mul, map_mul, hp, toPoly_X1]
        simp [fromPoly]

private lemma toPoly_injective (k : Type*) [Field k] :
    Function.Injective (toPoly k) := by
  intro F₁ F₂ h
  have h1 := congrArg (fromPoly k) h
  rwa [fromPoly_toPoly, fromPoly_toPoly] at h1

private lemma toPoly_pderiv_zero (k : Type*) [Field k] (F : MvPolynomial (Fin 2) k) :
    ∀ n : ℕ, (toPoly k (MvPolynomial.pderiv 0 F)).coeff n =
      Polynomial.derivative ((toPoly k F).coeff n) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
      intro n
      rw [MvPolynomial.pderiv_C, map_zero, Polynomial.coeff_zero, toPoly_C, Polynomial.coeff_C]
      split_ifs <;> simp
  | add p q hp hq =>
      intro n
      simp [map_add, hp n, hq n]
  | mul_X p i hp =>
      intro n
      by_cases hi : i = 0
      · subst hi
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one]
        simp only [map_add, map_mul, toPoly_X0, Polynomial.coeff_add, Polynomial.coeff_mul_C]
        rw [hp n, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
      · have hi1 : i = 1 := by omega
        subst hi1
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide), mul_zero, add_zero]
        simp only [map_mul, toPoly_X1]
        cases n with
        | zero => simp
        | succ m =>
            simp only [Polynomial.coeff_mul_X, hp m]

private lemma toPoly_pderiv_one (k : Type*) [Field k] (F : MvPolynomial (Fin 2) k) :
    toPoly k (MvPolynomial.pderiv 1 F) = Polynomial.derivative (toPoly k F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
      rw [MvPolynomial.pderiv_C, map_zero, toPoly_C, Polynomial.derivative_C]
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | mul_X p i hp =>
      by_cases hi : i = 0
      · subst hi
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide), mul_zero, add_zero]
        simp [map_mul, toPoly_X0, hp, Polynomial.derivative_mul]
      · have hi1 : i = 1 := by omega
        subst hi1
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one]
        simp [map_add, map_mul, toPoly_X1, hp, Polynomial.derivative_mul]

private lemma eq_C_of_derivative_eq_zero {k : Type*} [Field k] [CharZero k]
    {p : Polynomial k} (hp : Polynomial.derivative p = 0) :
    ∃ r : k, p = Polynomial.C r := by
  refine ⟨p.coeff 0, ?_⟩
  ext n
  cases n with
  | zero => simp
  | succ m =>
      have h0 : (Polynomial.derivative p).coeff m = 0 := by rw [hp, Polynomial.coeff_zero]
      rw [Polynomial.coeff_derivative] at h0
      have hne : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hcoeff : p.coeff (m + 1) = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact h
        · exact absurd (by simpa using h) hne
      simp [hcoeff]

private lemma deriv_natDegree_and_leading {k : Type*} [Field k] [CharZero k]
    {p : Polynomial k} (hp : 1 ≤ p.natDegree) :
    (Polynomial.derivative p).natDegree = p.natDegree - 1 ∧
      (Polynomial.derivative p).leadingCoeff = (p.natDegree : k) * p.leadingCoeff := by
  have hp_ne : p ≠ 0 := fun h0 => by simp [h0] at hp
  set d := p.natDegree
  have hd_pos : 0 < d := hp
  have hcoeff_d : (Polynomial.derivative p).coeff (d - 1) = (d : k) * p.leadingCoeff := by
    have h1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
    rw [Polynomial.coeff_derivative, h1]
    norm_cast
    rw [h1, Polynomial.leadingCoeff, mul_comm]
  have hne_lead : (Polynomial.derivative p).coeff (d - 1) ≠ 0 := by
    rw [hcoeff_d]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne') (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  have hle : (Polynomial.derivative p).natDegree ≤ d - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Polynomial.coeff_derivative]
    have hN1 : d < N + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hN1, zero_mul]
  have hge : d - 1 ≤ (Polynomial.derivative p).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hne_lead
  have hdeg : (Polynomial.derivative p).natDegree = d - 1 := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_d]

private lemma ode_natDegree_eq {k : Type*} [Field k] [CharZero k]
    {A q : Polynomial k} (hA : A ≠ 0) (hq : q ≠ 0)
    (hode : A * Polynomial.derivative q = Polynomial.derivative A * q) :
    q.natDegree = A.natDegree := by
  by_cases hq0 : q.natDegree = 0
  · obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hq0
    have hdq : Polynomial.derivative q = 0 := by rw [← hr, Polynomial.derivative_C]
    rw [hdq, mul_zero] at hode
    have hdA : Polynomial.derivative A = 0 := (mul_eq_zero.mp hode.symm).resolve_right hq
    obtain ⟨s, hs⟩ := eq_C_of_derivative_eq_zero hdA
    rw [hs, Polynomial.natDegree_C, hq0]
  · by_cases hA0 : A.natDegree = 0
    · obtain ⟨s, hs⟩ := Polynomial.natDegree_eq_zero.mp hA0
      have hdA : Polynomial.derivative A = 0 := by rw [← hs, Polynomial.derivative_C]
      rw [hdA, zero_mul] at hode
      have hdq : Polynomial.derivative q = 0 := (mul_eq_zero.mp hode).resolve_left hA
      obtain ⟨r, hr⟩ := eq_C_of_derivative_eq_zero hdq
      rw [hr, Polynomial.natDegree_C, hA0]
    · have hq1 : 1 ≤ q.natDegree := Nat.pos_of_ne_zero hq0
      have hA1 : 1 ≤ A.natDegree := Nat.pos_of_ne_zero hA0
      obtain ⟨hdq_deg, hdq_lead⟩ := deriv_natDegree_and_leading hq1
      obtain ⟨hdA_deg, hdA_lead⟩ := deriv_natDegree_and_leading hA1
      have hdq_ne : Polynomial.derivative q ≠ 0 := by
        intro h0
        rw [h0, Polynomial.leadingCoeff_zero] at hdq_lead
        have : (q.natDegree : k) * q.leadingCoeff ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero hq0).ne')
            (Polynomial.leadingCoeff_ne_zero.mpr hq)
        exact this hdq_lead.symm
      have hdA_ne : Polynomial.derivative A ≠ 0 := by
        intro h0
        rw [h0, Polynomial.leadingCoeff_zero] at hdA_lead
        have : (A.natDegree : k) * A.leadingCoeff ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero hA0).ne')
            (Polynomial.leadingCoeff_ne_zero.mpr hA)
        exact this hdA_lead.symm
      have hlead_eq := congrArg Polynomial.leadingCoeff hode
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hdq_lead, hdA_lead] at hlead_eq
      have hmul : (q.natDegree : k) * (A.leadingCoeff * q.leadingCoeff) =
          (A.natDegree : k) * (A.leadingCoeff * q.leadingCoeff) := by
        linear_combination hlead_eq
      have hne_prod : A.leadingCoeff * q.leadingCoeff ≠ 0 :=
        mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA) (Polynomial.leadingCoeff_ne_zero.mpr hq)
      have hcast : (q.natDegree : k) = (A.natDegree : k) := mul_right_cancel₀ hne_prod hmul
      exact Nat.cast_injective hcast

private lemma ode_proportional {k : Type*} [Field k] [CharZero k]
    {A q : Polynomial k} (hA : A ≠ 0)
    (hode : A * Polynomial.derivative q = Polynomial.derivative A * q) :
    ∃ α : k, q = Polynomial.C α * A := by
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  · have hdeg : q.natDegree = A.natDegree := ode_natDegree_eq hA hq hode
    let α : k := q.leadingCoeff / A.leadingCoeff
    let q' : Polynomial k := q - Polynomial.C α * A
    have hode' : A * Polynomial.derivative q' = Polynomial.derivative A * q' := by
      dsimp [q']
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
      linear_combination hode
    by_cases hq' : q' = 0
    · exact ⟨α, sub_eq_zero.mp hq'⟩
    · exfalso
      have hdeg' : q'.natDegree = A.natDegree := ode_natDegree_eq hA hq' hode'
      have hcoeff0 : q'.coeff A.natDegree = 0 := by
        simp only [q', α, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rw [← hdeg, ← Polynomial.leadingCoeff,
          hdeg, ← Polynomial.leadingCoeff,
          div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hA), sub_self]
      rw [← hdeg'] at hcoeff0
      exact Polynomial.leadingCoeff_ne_zero.mpr hq' hcoeff0

private lemma linear_pow_leading {k : Type*} [Field k] (a b : Polynomial k) :
    ∀ d : ℕ, ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ d).natDegree ≤ d ∧
      ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ d).coeff d = a ^ d
  | 0 => by simp
  | d + 1 => by
      obtain ⟨ih_deg, ih_coeff⟩ := linear_pow_leading a b d
      set L := Polynomial.C a * Polynomial.X + Polynomial.C b
      have hL_deg : L.natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        have h1 : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_mul_le).trans (by simp)
        have h2 : (Polynomial.C b).natDegree ≤ 1 := by simp
        exact max_le h1 h2
      have hpow_deg : (L ^ (d + 1)).natDegree ≤ d + 1 := by
        rw [pow_succ]
        exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih_deg hL_deg)
      have hpow_coeff : (L ^ (d + 1)).coeff (d + 1) = a ^ (d + 1) := by
        rw [pow_succ, mul_add, Polynomial.coeff_add, mul_comm (L ^ d) (Polynomial.C a * Polynomial.X),
          mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih_coeff]
        have h0 : (L ^ d * Polynomial.C b).coeff (d + 1) = 0 := by
          rw [Polynomial.coeff_mul_C]
          have hlt : (L ^ d).natDegree < d + 1 := Nat.lt_succ_of_le ih_deg
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
        rw [h0, add_zero, pow_succ']
      exact ⟨hpow_deg, hpow_coeff⟩

private lemma J_self_pow {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k) :
    ∀ d : ℕ,
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 (P ^ d) -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 (P ^ d) = 0
  | 0 => by simp
  | d + 1 => by
      have ih := J_self_pow P d
      rw [pow_succ, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
      linear_combination P * ih

private lemma J_sub_C_mul_pow {k : Type*} [Field k]
    (P Q : MvPolynomial (Fin 2) k) (α : k) (d : ℕ) :
    MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 (Q - MvPolynomial.C α * P ^ d) -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 (Q - MvPolynomial.C α * P ^ d) =
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q := by
  have hself := J_self_pow P d
  rw [map_sub, map_sub, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul]
  linear_combination -(MvPolynomial.C α) * hself

private lemma normal_form_ind {k : Type*} [Field k] [CharZero k] (a b : Polynomial k) (c : k)
    (ha : a ≠ 0) (hc : c ≠ 0) :
    ∀ d : ℕ, ∀ Q : MvPolynomial (Fin 2) k,
      (toPoly k Q).natDegree ≤ d →
      let P := Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) a * MvPolynomial.X 1 +
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) b
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q = MvPolynomial.C c →
      ∃ (s : k) (f : Polynomial k), s ≠ 0 ∧ a = Polynomial.C s ∧
        Q = Polynomial.aeval P f - MvPolynomial.C (c / s) * MvPolynomial.X 0
  | 0, Q, hdeg, hJ => by
      set P := Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) a * MvPolynomial.X 1 +
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) b
      obtain ⟨q0, hq0⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hdeg)
      have hP_poly : toPoly k P = Polynomial.C a * Polynomial.X + Polynomial.C b := by
        simp [P, map_add, map_mul, toPoly_aeval_X0, toPoly_X1]
      have hP1 : toPoly k (MvPolynomial.pderiv 1 P) = Polynomial.C a := by
        rw [toPoly_pderiv_one, hP_poly, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
          Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_X, mul_one]
      have hQ1 : toPoly k (MvPolynomial.pderiv 1 Q) = 0 := by
        rw [toPoly_pderiv_one, ← hq0, Polynomial.derivative_C]
      have hJ_poly := congrArg (toPoly k) hJ
      rw [map_sub, map_mul, map_mul, hP1, hQ1, mul_zero, zero_sub, toPoly_C] at hJ_poly
      have hc0 := congrArg (fun p : Polynomial (Polynomial k) => p.coeff 0) hJ_poly
      rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_C_zero,
        toPoly_pderiv_zero, ← hq0, Polynomial.coeff_C_zero] at hc0
      have hmul_c : a * (-Polynomial.derivative q0) = Polynomial.C c := by
        linear_combination hc0
      have hder_ne : -Polynomial.derivative q0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul_c
        exact hc (Polynomial.C_eq_zero.mp hmul_c.symm)
      have hdeg_sum : a.natDegree + (-Polynomial.derivative q0).natDegree = 0 := by
        rw [← Polynomial.natDegree_mul ha hder_ne, hmul_c, Polynomial.natDegree_C]
      have ha_deg : a.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg_sum
      obtain ⟨s, hs⟩ := Polynomial.natDegree_eq_zero.mp ha_deg
      have hs_ne : s ≠ 0 := fun h0 => ha (by rw [← hs, h0, Polynomial.C_0])
      have hder_q0 : Polynomial.derivative q0 = Polynomial.C (-(c / s)) := by
        rw [← hs] at hmul_c
        have h1 : Polynomial.C s * Polynomial.derivative q0 = Polynomial.C (-c) := by
          rw [Polynomial.C_neg]
          linear_combination -hmul_c
        have h2 := congrArg (fun p : Polynomial k => Polynomial.C s⁻¹ * p) h1
        simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hs_ne, Polynomial.C_1,
          one_mul] at h2
        rw [h2, div_eq_mul_inv]
        ring_nf
      have hder_shift : Polynomial.derivative (q0 + Polynomial.C (c / s) * Polynomial.X) = 0 := by
        rw [Polynomial.derivative_add, hder_q0, Polynomial.derivative_C_mul_X,
          ← Polynomial.C_add, neg_add_cancel, Polynomial.C_0]
      obtain ⟨r, hr⟩ := eq_C_of_derivative_eq_zero hder_shift
      have hq0_eq : q0 = Polynomial.C r - Polynomial.C (c / s) * Polynomial.X := eq_sub_of_add_eq hr
      refine ⟨s, Polynomial.C r, hs_ne, hs.symm, toPoly_injective k ?_⟩
      rw [← hq0, hq0_eq, Polynomial.C_sub, Polynomial.C_mul, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      simp only [map_sub, map_mul, toPoly_C, toPoly_X0]
  | d + 1, Q, hdeg, hJ => by
      by_cases hle : (toPoly k Q).natDegree ≤ d
      · exact normal_form_ind a b c ha hc d Q hle hJ
      · set P := Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) a * MvPolynomial.X 1 +
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) b
        set q := toPoly k Q
        set qd : Polynomial k := q.coeff (d + 1)
        have hP_poly : toPoly k P = Polynomial.C a * Polynomial.X + Polynomial.C b := by
          simp [P, map_add, map_mul, toPoly_aeval_X0, toPoly_X1]
        have hP1 : toPoly k (MvPolynomial.pderiv 1 P) = Polynomial.C a := by
          rw [toPoly_pderiv_one, hP_poly, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
            Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X, mul_one]
        have hP0 : toPoly k (MvPolynomial.pderiv 0 P) =
            Polynomial.C (Polynomial.derivative a) * Polynomial.X +
              Polynomial.C (Polynomial.derivative b) := by
          ext n
          rw [toPoly_pderiv_zero, hP_poly]
          cases n with
          | zero => simp
          | succ m =>
              cases m with
              | zero => simp
              | succ m' =>
                  have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff (m' + 2) = 0 := by
                    rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C,
                      Polynomial.coeff_C]
                    simp
                  have h2 :
                      (Polynomial.C (Polynomial.derivative a) * Polynomial.X +
                        Polynomial.C (Polynomial.derivative b)).coeff (m' + 2) = 0 := by
                    rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C,
                      Polynomial.coeff_C]
                    simp
                  rw [h1, h2, Polynomial.derivative_zero]
        have hJ_poly := congrArg (toPoly k) hJ
        rw [map_sub, map_mul, map_mul, hP0, hP1, toPoly_pderiv_one, toPoly_C] at hJ_poly
        have hc_d1 := congrArg (fun p : Polynomial (Polynomial k) => p.coeff (d + 1)) hJ_poly
        have hq_d2 : q.coeff (d + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt hdeg (by omega))
        have hdq_d : (Polynomial.derivative q).coeff d = qd * ((d + 1 : ℕ) : Polynomial k) := by
          rw [Polynomial.coeff_derivative]
          push_cast
          rfl
        have hdq_d1 : (Polynomial.derivative q).coeff (d + 1) = 0 := by
          rw [Polynomial.coeff_derivative, hq_d2, zero_mul]
        have hC_d1 : (Polynomial.C (Polynomial.C c)).coeff (d + 1) = 0 := by simp
        rw [hC_d1, Polynomial.coeff_sub, add_mul, Polynomial.coeff_add, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hdq_d, Polynomial.coeff_C_mul, hdq_d1,
          mul_zero, add_zero, Polynomial.coeff_C_mul, toPoly_pderiv_zero] at hc_d1
        have hode_d1 : Polynomial.derivative (a ^ (d + 1)) * qd =
            a ^ (d + 1) * Polynomial.derivative qd := by
          rw [Polynomial.derivative_pow_succ, ← Nat.cast_succ, Polynomial.C_eq_natCast]
          have h1 : Polynomial.derivative a * (qd * ((d + 1 : ℕ) : Polynomial k)) =
              a * Polynomial.derivative qd := sub_eq_zero.mp hc_d1
          have h2 : a ^ d * (Polynomial.derivative a * (qd * ((d + 1 : ℕ) : Polynomial k))) =
              a ^ d * (a * Polynomial.derivative qd) := congrArg (a ^ d * ·) h1
          linear_combination h2
        have ha_pow_ne : a ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) ha
        obtain ⟨α, hα⟩ := ode_proportional ha_pow_ne hode_d1.symm
        let Q1 : MvPolynomial (Fin 2) k := Q - MvPolynomial.C α * P ^ (d + 1)
        have hJ1 : MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q1 -
            MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q1 = MvPolynomial.C c := by
          dsimp only [Q1]
          rw [J_sub_C_mul_pow P Q α (d + 1)]
          exact hJ
        have hdeg1 : (toPoly k Q1).natDegree ≤ d := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro N hN
          have hQ1_poly : toPoly k Q1 = q - Polynomial.C (Polynomial.C α) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (d + 1) := by
            simp only [Q1, map_sub, map_mul, map_pow, toPoly_C, hP_poly, q]
          rw [hQ1_poly, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          obtain ⟨hlin_deg, hlin_coeff⟩ := linear_pow_leading a b (d + 1)
          by_cases hNd : N = d + 1
          · subst hNd
            rw [hlin_coeff]
            change qd - Polynomial.C α * a ^ (d + 1) = 0
            rw [← hα, sub_self]
          · have hgt : d + 1 < N := by omega
            have hqN : q.coeff N = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
            have hpN : ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (d + 1)).coeff N = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hlin_deg hgt)
            rw [hqN, hpN, mul_zero, sub_zero]
        obtain ⟨s, f1, hs_ne, ha_eq, hQ1_eq⟩ := normal_form_ind a b c ha hc d Q1 hdeg1 hJ1
        refine ⟨s, f1 + Polynomial.C α * Polynomial.X ^ (d + 1), hs_ne, ha_eq, ?_⟩
        rw [map_add, map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
          Polynomial.aeval_X]
        have hQ_eq : Q = Q1 + MvPolynomial.C α * P ^ (d + 1) := (sub_add_cancel _ _).symm
        rw [hQ_eq, hQ1_eq]
        ring

private lemma bind₁_aeval {k : Type*} [Field k]
    (F : Fin 2 → MvPolynomial (Fin 2) k) (u : MvPolynomial (Fin 2) k) (h : Polynomial k) :
    MvPolynomial.bind₁ F (Polynomial.aeval u h) = Polynomial.aeval (MvPolynomial.bind₁ F u) h := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n r =>
      simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
        MvPolynomial.bind₁_C_right]

end

end LinearInYMateAux

theorem Conjectures.PlanarJacobian.LinearInYMateNormalForm : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    ∀ (a b : Polynomial k) (Q : A) (c : k), a ≠ 0 → c ≠ 0 →
    let P := Polynomial.aeval (X 0) a * X 1 + Polynomial.aeval (X 0) b
    J P Q = MvPolynomial.C c →
      ∃ (s : k) (f : Polynomial k), s ≠ 0 ∧ a = Polynomial.C s ∧
        Q = Polynomial.aeval P f - MvPolynomial.C (c / s) * X 0 ∧ Inv ![P, Q]) := by
  classical
  dsimp only
  intro k _ _ a b Q c ha hc hJ
  set P : MvPolynomial (Fin 2) k :=
    Polynomial.aeval (MvPolynomial.X 0) a * MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) b
  obtain ⟨s, f, hs, ha_eq, hQ_eq⟩ :=
    LinearInYMateAux.normal_form_ind a b c ha hc (LinearInYMateAux.toPoly k Q).natDegree Q le_rfl hJ
  refine ⟨s, f, hs, ha_eq, hQ_eq, ?_⟩
  let G0 : MvPolynomial (Fin 2) k :=
    MvPolynomial.C (s / c) * (Polynomial.aeval (MvPolynomial.X 0) f - MvPolynomial.X 1)
  let G1 : MvPolynomial (Fin 2) k :=
    MvPolynomial.C s⁻¹ * (MvPolynomial.X 0 - Polynomial.aeval G0 b)
  refine ⟨![G0, G1], ?_, ?_⟩
  · have hG0 : MvPolynomial.bind₁ ![P, Q] G0 = MvPolynomial.X 0 := by
      dsimp [G0]
      rw [map_mul, MvPolynomial.bind₁_C_right, map_sub, LinearInYMateAux.bind₁_aeval,
        MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hQ_eq]
      have hsc : MvPolynomial.C (s / c) * MvPolynomial.C (c / s) = (1 : MvPolynomial (Fin 2) k) := by
        rw [← map_mul, div_mul_div_cancel₀ hc, div_self hs, map_one]
      calc
        MvPolynomial.C (s / c) * (Polynomial.aeval P f - (Polynomial.aeval P f - MvPolynomial.C (c / s) * MvPolynomial.X 0))
            = (MvPolynomial.C (s / c) * MvPolynomial.C (c / s)) * MvPolynomial.X 0 := by ring
        _ = MvPolynomial.X 0 := by rw [hsc, one_mul]
    have hG1 : MvPolynomial.bind₁ ![P, Q] G1 = MvPolynomial.X 1 := by
      dsimp [G1]
      rw [map_mul, MvPolynomial.bind₁_C_right, map_sub, MvPolynomial.bind₁_X_right,
        LinearInYMateAux.bind₁_aeval, hG0]
      simp only [Matrix.cons_val_zero]
      have hP_eq : P = MvPolynomial.C s * MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) b := by
        dsimp [P]
        rw [ha_eq, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hss : MvPolynomial.C s⁻¹ * MvPolynomial.C s = (1 : MvPolynomial (Fin 2) k) := by
        rw [← map_mul, inv_mul_cancel₀ hs, map_one]
      calc
        MvPolynomial.C s⁻¹ * (P - Polynomial.aeval (MvPolynomial.X 0) b)
            = (MvPolynomial.C s⁻¹ * MvPolynomial.C s) * MvPolynomial.X 1 := by
              rw [hP_eq]
              ring
        _ = MvPolynomial.X 1 := by rw [hss, one_mul]
    funext i
    fin_cases i
    · exact hG0
    · exact hG1
  · have hP_eq : P = MvPolynomial.C s * MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) b := by
      dsimp [P]
      rw [ha_eq, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have hP_inv : MvPolynomial.bind₁ ![G0, G1] P = MvPolynomial.X 0 := by
      rw [hP_eq, map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
        LinearInYMateAux.bind₁_aeval, MvPolynomial.bind₁_X_right]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [G1]
      have hss : MvPolynomial.C s * MvPolynomial.C s⁻¹ = (1 : MvPolynomial (Fin 2) k) := by
        rw [← map_mul, mul_inv_cancel₀ hs, map_one]
      calc
        MvPolynomial.C s * (MvPolynomial.C s⁻¹ * (MvPolynomial.X 0 - Polynomial.aeval G0 b)) + Polynomial.aeval G0 b
            = (MvPolynomial.C s * MvPolynomial.C s⁻¹) * (MvPolynomial.X 0 - Polynomial.aeval G0 b) + Polynomial.aeval G0 b := by ring
        _ = MvPolynomial.X 0 := by rw [hss, one_mul]; ring
    have hQ_inv : MvPolynomial.bind₁ ![G0, G1] Q = MvPolynomial.X 1 := by
      rw [hQ_eq, map_sub, map_mul, MvPolynomial.bind₁_C_right, LinearInYMateAux.bind₁_aeval,
        hP_inv, MvPolynomial.bind₁_X_right]
      simp only [Matrix.cons_val_zero]
      dsimp [G0]
      have hcs : MvPolynomial.C (c / s) * MvPolynomial.C (s / c) = (1 : MvPolynomial (Fin 2) k) := by
        rw [← map_mul, div_mul_div_cancel₀ hs, div_self hc, map_one]
      rw [← mul_assoc, hcs, one_mul]
      ring
    funext i
    fin_cases i
    · exact hP_inv
    · exact hQ_inv
