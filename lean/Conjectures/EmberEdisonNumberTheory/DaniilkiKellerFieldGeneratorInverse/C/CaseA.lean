import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.C.LemmaQ
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.C.Lift

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/C/CaseA.lean
-/

open Polynomial

namespace RationalFibre.C2

 
lemma coeff_X_mul_derivative_sub {R : Type*} [CommRing R] (P : R[X]) (n j : ℕ) :
    (X * derivative P - C (n : R) * P).coeff j = ((j : R) - n) * P.coeff j := by
  rw [coeff_sub, coeff_C_mul]
  cases j with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma X_mul_derivative_X_pow {R : Type*} [CommRing R] (r : ℕ) :
    (X : R[X]) * derivative (X ^ r) = C (r : R) * X ^ r := by
  cases r with
  | zero => simp
  | succ k => rw [derivative_X_pow]; simp only [Nat.add_sub_cancel]; ring

 
lemma X_mul_derivative_sub_C_mul {R : Type*} [CommRing R] (a : R) (P : R[X]) (n : ℕ) :
    X * derivative (C a * P) - C (n : R) * (C a * P) = C a * (X * derivative P - C (n : R) * P) := by
  rw [derivative_C_mul]; ring

variable {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)

lemma exists_lift' (p : Ω[X]) (hp : ∀ n, p.coeff n ∈ A) :
    ∃ q : A[X], q.map (algebraMap A Ω) = p := by
  have : p ∈ Polynomial.lifts (algebraMap A Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := this
  exact ⟨q, by simpa using hq⟩

lemma eval_map_coe (q : A[X]) (s : A) :
    (q.map (algebraMap A Ω)).eval (s : Ω) = ((q.eval s : A) : Ω) := by
  rw [eval_map]; exact eval₂_hom (algebraMap A Ω) s

lemma residue_eval (q : A[X]) (s : A) :
    IsLocalRing.residue A (q.eval s) = (q.map (IsLocalRing.residue A)).eval (IsLocalRing.residue A s) := by
  rw [eval_map, eval₂_hom]

lemma valuation_of_residue_ne_zero {s : A} (h : IsLocalRing.residue A s ≠ 0) :
    A.valuation (s : Ω) = 1 :=
  (A.valuation_eq_one_iff s).1 ((IsLocalRing.residue_ne_zero_iff_isUnit s).1 h)


 
theorem caseA [IsAlgClosed Ω] [CharZero (IsLocalRing.ResidueField A)]
    (p : Ω[X]) (n : ℕ) {π : Ω} (hπ0 : π ≠ 0) (hπ : A.valuation π < 1) (ν : ℕ → ℤ)
    (hν : ∀ j, p.coeff j ≠ 0 → A.valuation (p.coeff j) = A.valuation π ^ ν j)
    (hCV : ∀ θ : Ω, θ ≠ 0 → (X * derivative p - C (n : Ω) * p).eval θ = 0 →
      A.valuation (p.eval θ / θ ^ n) ≤ 1)
    {i₁ i₂ : ℕ} {m : ℤ} (hm : m < 0) (hlt : i₁ < i₂)
    (h₁ : p.coeff i₁ ≠ 0) (hν₁ : ν i₁ = m) (h₂ : p.coeff i₂ ≠ 0) (hν₂ : ν i₂ = m)
    (hmin : ∀ j, p.coeff j ≠ 0 → m ≤ ν j)
    (hbetween : ∀ j, p.coeff j ≠ 0 → ν j = m → i₁ ≤ j ∧ j ≤ i₂)
    (hn₁ : i₁ ≠ n) (hn₂ : i₂ ≠ n) : False := by
  classical
  set v := A.valuation with hvdef
  set γ := v π with hγdef
  have hγ0 : 0 < γ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ0)
  set c := p.coeff i₁ with hcdef
  have hc : v c = γ ^ m := by rw [hν i₁ h₁, hν₁]
  set P1 := C c⁻¹ * p with hP1def
  have hP1coeff : ∀ j, P1.coeff j = c⁻¹ * p.coeff j := fun j => coeff_C_mul _
  have hvP1 : ∀ j, p.coeff j ≠ 0 → v (P1.coeff j) = γ ^ (ν j - m) := by
    intro j hj
    rw [hP1coeff, map_mul, map_inv₀, hc, hν j hj, zpow_sub₀ hγ0.ne', div_eq_mul_inv, mul_comm]
  have hP1int : ∀ j, v (P1.coeff j) ≤ 1 := by
    intro j
    by_cases hj : p.coeff j = 0
    · rw [hP1coeff, hj, mul_zero, map_zero]; exact zero_le'
    · rw [hvP1 j hj]
      exact (zpow_le_one_iff_right_of_lt_one₀ hγ0 hπ).2 (by linarith [hmin j hj])
  have hP1unit : ∀ j, v (P1.coeff j) = 1 ↔ (p.coeff j ≠ 0 ∧ ν j = m) := by
    intro j
    constructor
    · intro h
      by_cases hj : p.coeff j = 0
      · rw [hP1coeff, hj, mul_zero, map_zero] at h; exact absurd h zero_ne_one
      · refine ⟨hj, ?_⟩
        rw [hvP1 j hj] at h
        have := hmin j hj
        by_contra hne
        have hpos : 0 < ν j - m := by omega
        have := (zpow_lt_one_iff_right_of_lt_one₀ hγ0 hπ).2 hpos
        rw [h] at this; exact lt_irrefl _ this
    · rintro ⟨hj, hνj⟩; rw [hvP1 j hj, hνj, sub_self, zpow_zero]
  obtain ⟨PA, hPA⟩ := exists_lift' A P1 (fun j => (A.valuation_le_one_iff _).1 (hP1int j))
  set res := IsLocalRing.residue A with hresdef
  set Pb := PA.map res with hPbdef
  have hPAcoeff : ∀ j, ((PA.coeff j : A) : Ω) = P1.coeff j := by
    intro j; rw [← hPA, coeff_map]; rfl
  have hPbcoeff : ∀ j, Pb.coeff j ≠ 0 ↔ (p.coeff j ≠ 0 ∧ ν j = m) := by
    intro j
    rw [hPbdef, coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit, A.valuation_eq_one_iff, hPAcoeff]
    exact hP1unit j
  have hPb0 : Pb ≠ 0 := by
    intro h
    have := (hPbcoeff i₁).2 ⟨h₁, hν₁⟩
    rw [h, coeff_zero] at this; exact this rfl
  obtain ⟨R, hR, hRX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Pb hPb0 0
  set r := Pb.rootMultiplicity 0 with hrdef
  rw [map_zero, sub_zero] at hR hRX
  have hR0 : R.coeff 0 ≠ 0 := fun h => hRX (X_dvd_iff.2 h)
  have hRne : R ≠ 0 := by rintro rfl; simp at hR0
  have hlow : ∀ j < r, Pb.coeff j = 0 := by
    intro j hj; rw [hR, coeff_X_pow_mul', ite_eq_right (by omega)]
  have hPbr : Pb.coeff r = R.coeff 0 := by rw [hR, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  have hr : r = i₁ := by
    apply le_antisymm
    · by_contra h
      push Not at h
      exact ((hPbcoeff i₁).2 ⟨h₁, hν₁⟩) (hlow _ h)
    · have hne : Pb.coeff r ≠ 0 := by rw [hPbr]; exact hR0
      exact (hbetween r ((hPbcoeff r).1 hne).1 ((hPbcoeff r).1 hne).2).1
  have hdegPb : Pb.natDegree = i₂ := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      by_contra h
      have := (hbetween j ((hPbcoeff j).1 h).1 ((hPbcoeff j).1 h).2).2
      have hj' : i₂ < j := by exact_mod_cast hj
      omega
    · exact (hPbcoeff i₂).2 ⟨h₂, hν₂⟩
  have hdegR : R.natDegree = i₂ - i₁ := by
    have h := congrArg natDegree hR
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hRne, natDegree_X_pow, hdegPb, hr] at h
    omega
  
  haveI := residue_isAlgClosed A
  obtain ⟨σ, hσ0, hq1, hRσ⟩ := exists_root_q1_not_root R (by rw [← coeff_zero_eq_eval_zero]; exact hR0)
    (by rw [hdegR]; omega) ((i₁ : IsLocalRing.ResidueField A) - n)
    (sub_ne_zero.2 (Nat.cast_injective.ne hn₁))
    (by
      rw [hdegR, Nat.cast_sub hlt.le]
      have : ((i₁ : IsLocalRing.ResidueField A) - n + (i₂ - i₁)) = (i₂ : IsLocalRing.ResidueField A) - n := by
        ring
      rw [this]
      exact sub_ne_zero.2 (Nat.cast_injective.ne hn₂))
  
  set T : A[X] := X * derivative PA - C (n : A) * PA with hTdef
  have hTb : T.map res = X * derivative Pb - C (n : IsLocalRing.ResidueField A) * Pb := by
    rw [hTdef, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_X, derivative_map, map_C,
      map_natCast]
  have hTbfac : T.map res = X ^ r * q1 ((r : IsLocalRing.ResidueField A) - n) R := by
    rw [hTb, hR, q1, derivative_mul, map_sub]
    have hXd := X_mul_derivative_X_pow (R := IsLocalRing.ResidueField A) r
    linear_combination R * hXd
  have hTbroot : (T.map res).IsRoot σ := by
    rw [IsRoot, hTbfac, eval_mul, hr]
    rw [IsRoot] at hq1
    rw [hq1, mul_zero]
  have hTb0 : T.map res ≠ 0 := by
    intro h
    have : (T.map res).coeff i₂ = (X * derivative Pb - C (n : IsLocalRing.ResidueField A) * Pb).coeff i₂ := by
      rw [hTb]
    rw [h, coeff_zero, coeff_X_mul_derivative_sub] at this
    exact mul_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne hn₂)) ((hPbcoeff i₂).2 ⟨h₂, hν₂⟩) this.symm
  obtain ⟨s, hsroot, hsres⟩ := exists_root_lift A T hTb0 hTbroot
  have hsv : v (s : Ω) = 1 := valuation_of_residue_ne_zero A (by rw [hsres]; exact hσ0)
  have hs0 : (s : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hsv; exact zero_ne_one hsv
  
  have hTmap : T.map (algebraMap A Ω) = C c⁻¹ * (X * derivative p - C (n : Ω) * p) := by
    rw [hTdef, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_X, ← derivative_map, map_C,
      map_natCast, hPA, hP1def, X_mul_derivative_sub_C_mul]
  have hc0 : c ≠ 0 := h₁
  have hcrit : (X * derivative p - C (n : Ω) * p).eval (s : Ω) = 0 := by
    have h := hsroot
    rw [hTmap, eval_mul, eval_C] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hc0)
  have hCVs := hCV s hs0 hcrit
  
  have hP1s : p.eval (s : Ω) = c * ((PA.eval s : A) : Ω) := by
    rw [← eval_map_coe, hPA, hP1def, eval_mul, eval_C, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  have hPAs : v ((PA.eval s : A) : Ω) = 1 := by
    apply valuation_of_residue_ne_zero
    rw [residue_eval, hsres, ← hPbdef, hR, eval_mul, eval_pow, eval_X]
    exact mul_ne_zero (pow_ne_zero _ hσ0) hRσ
  rw [hP1s, map_div₀, map_mul, hPAs, mul_one, map_pow, hsv, one_pow, div_one, hc] at hCVs
  have := (one_lt_zpow_iff_right_of_lt_one₀ hγ0 hπ).2 hm
  exact absurd hCVs (not_le.2 this)

end RationalFibre.C2
