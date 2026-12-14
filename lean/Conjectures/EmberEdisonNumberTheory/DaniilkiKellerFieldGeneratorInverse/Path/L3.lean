import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Path.Ring

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Path/L3.lean
-/

open Polynomial

namespace RationalFibre
namespace Path

variable {k : Type*} [Field k] [CharZero k]

 
noncomputable def jbr (A B : ℚ) (p q : Polynomial k) : Polynomial k :=
  Polynomial.C (A : k) * p * derivative q - Polynomial.C (B : k) * derivative p * q


 
theorem path_identity (ψ : PathRing k) (P Q : Poly2 k) :
    euler (evPath ψ P) * dZ (evPath ψ Q) - dZ (evPath ψ P) * euler (evPath ψ Q) =
      evPath ψ (jac P Q) * (xpow 1 * dZ ψ) := by
  have h := jac_aeval_derivations euler dZ ![xpow 1, ψ] P Q
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, euler_xpow_one,
    dZ_xpow, zero_mul, sub_zero] at h
  exact h

 
theorem lhs_top (G₁ G₂ : PathRing k) :
    Bdd (euler G₁ * dZ G₂ - dZ G₁ * euler G₂) (degX G₁ + degX G₂) ∧
      (euler G₁ * dZ G₂ - dZ G₁ * euler G₂).coeff (degX G₁ + degX G₂) =
        jbr (degX G₁) (degX G₂) (lcX G₁) (lcX G₂) := by
  have h₁ := bdd_degX G₁
  have h₂ := bdd_degX G₂
  refine ⟨(bdd_mul h₁.euler h₂.dZ).sub (bdd_mul h₁.dZ h₂.euler), ?_⟩
  rw [coeff_sub, coeff_mul_top h₁.euler h₂.dZ, coeff_mul_top h₁.dZ h₂.euler, coeff_euler,
    coeff_euler, coeff_dZ, coeff_dZ, jbr, lcX, lcX]
  ring

 
lemma rhs_eq (ψ : PathRing k) {α : ℚ} (hψ : dZ ψ = xpow (1 - α)) (j₀ : k) :
    evPath ψ (MvPolynomial.C j₀) * (xpow 1 * dZ ψ) =
      AddMonoidAlgebra.single (2 - α) (Polynomial.C j₀) := by
  rw [hψ, xpow_mul_xpow, MvPolynomial.algHom_C, ← Algebra.smul_def, xpow,
    AddMonoidAlgebra.smul_single, Polynomial.smul_eq_C_mul, mul_one]
  congr 1
  ring




 
theorem lemmaL3 {P Q : Poly2 k} {j₀ : k} (hj₀ : j₀ ≠ 0) (hJ : jac P Q = MvPolynomial.C j₀)
    {ψ : PathRing k} {α : ℚ} (hψ : dZ ψ = xpow (1 - α)) :
    evPath ψ P ≠ 0 ∧ evPath ψ Q ≠ 0 ∧
      0 ≤ degX (evPath ψ P) + degX (evPath ψ Q) + α - 2 ∧
      (0 < degX (evPath ψ P) + degX (evPath ψ Q) + α - 2 →
        jbr (degX (evPath ψ P)) (degX (evPath ψ Q)) (lcX (evPath ψ P)) (lcX (evPath ψ Q)) = 0) ∧
      (degX (evPath ψ P) + degX (evPath ψ Q) + α - 2 = 0 →
        jbr (degX (evPath ψ P)) (degX (evPath ψ Q)) (lcX (evPath ψ P)) (lcX (evPath ψ Q)) =
          Polynomial.C j₀) := by
  classical
  set G₁ := evPath ψ P with hG₁
  set G₂ := evPath ψ Q with hG₂
  have hid : euler G₁ * dZ G₂ - dZ G₁ * euler G₂ =
      AddMonoidAlgebra.single (2 - α) (Polynomial.C j₀) := by
    rw [hG₁, hG₂, path_identity, hJ, rhs_eq ψ hψ]
  have hcoef : ∀ e, (euler G₁ * dZ G₂ - dZ G₁ * euler G₂).coeff e =
      if 2 - α = e then Polynomial.C j₀ else 0 := by
    intro e
    rw [hid, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hCj : Polynomial.C j₀ ≠ 0 := by rwa [Ne, Polynomial.C_eq_zero]
  have hsingle : AddMonoidAlgebra.single (2 - α) (Polynomial.C j₀) ≠ (0 : PathRing k) := by
    rw [Ne, AddMonoidAlgebra.single_eq_zero]; exact hCj
  have hne₁ : G₁ ≠ 0 := by
    intro h; apply hsingle; rw [← hid, h]; simp
  have hne₂ : G₂ ≠ 0 := by
    intro h; apply hsingle; rw [← hid, h]; simp
  obtain ⟨hbdd, htop⟩ := lhs_top G₁ G₂
  have hΛ : 0 ≤ degX G₁ + degX G₂ + α - 2 := by
    by_contra hlt
    have h1 : degX G₁ + degX G₂ < 2 - α := by linarith [not_le.mp hlt]
    have h2 := hbdd (2 - α) h1
    rw [hcoef, ite_eq_left rfl] at h2
    exact hCj h2
  refine ⟨hne₁, hne₂, hΛ, ?_, ?_⟩
  · intro hpos
    rw [← htop, hcoef, ite_eq_right]
    intro h; linarith
  · intro hzero
    rw [← htop, hcoef, ite_eq_left]
    linarith

 

lemma X_sub_C_mul_derivative_pow (c : k) (n : ℕ) :
    (X - Polynomial.C c) * derivative ((X - Polynomial.C c) ^ n) =
      Polynomial.C (n : k) * (X - Polynomial.C c) ^ n := by
  rw [derivative_X_sub_C_pow]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring


 
lemma key_factor (A B : ℚ) (c : k) (μ ν : ℕ) (p₁ q₁ : Polynomial k) :
    (X - Polynomial.C c) * jbr A B ((X - Polynomial.C c) ^ μ * p₁) ((X - Polynomial.C c) ^ ν * q₁) =
      (X - Polynomial.C c) ^ (μ + ν) *
        (Polynomial.C ((A : k) * ν - (B : k) * μ) * p₁ * q₁ + (X - Polynomial.C c) * jbr A B p₁ q₁) := by
  have hμ := X_sub_C_mul_derivative_pow c μ
  have hν := X_sub_C_mul_derivative_pow c ν
  simp only [jbr, derivative_mul, pow_add, map_sub, map_mul]
  linear_combination (Polynomial.C (A : k) * (X - Polynomial.C c) ^ μ * p₁ * q₁) * hν -
    (Polynomial.C (B : k) * (X - Polynomial.C c) ^ ν * p₁ * q₁) * hμ


 
theorem L3_cons_a {A B : ℚ} {p q : Polynomial k} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : jbr A B p q = 0) (c : k) :
    A * (rootMultiplicity c q : ℚ) = B * (rootMultiplicity c p : ℚ) := by
  have hp1 := pow_mul_divByMonic_rootMultiplicity_eq p c
  have hq1 := pow_mul_divByMonic_rootMultiplicity_eq q c
  have hp1c := eval_divByMonic_pow_rootMultiplicity_ne_zero c hp
  have hq1c := eval_divByMonic_pow_rootMultiplicity_ne_zero c hq
  have hk := key_factor A B c (rootMultiplicity c p) (rootMultiplicity c q)
    (p /ₘ (X - Polynomial.C c) ^ rootMultiplicity c p) (q /ₘ (X - Polynomial.C c) ^ rootMultiplicity c q)
  rw [hp1, hq1, h, mul_zero] at hk
  have hbr := (mul_eq_zero.mp hk.symm).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero c))
  have hev := congrArg (eval c) hbr
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero,
    eval_zero] at hev
  have h3 : (A : k) * (rootMultiplicity c q : k) - (B : k) * (rootMultiplicity c p : k) = 0 :=
    ((mul_eq_zero.mp hev).resolve_right hq1c |> mul_eq_zero.mp).resolve_right hp1c
  have h4 : ((A * (rootMultiplicity c q : ℚ) : ℚ) : k) = ((B * (rootMultiplicity c p : ℚ) : ℚ) : k) := by
    push_cast
    linear_combination h3
  exact Rat.cast_injective h4


 
theorem L3_cons_b {A B : ℚ} {p q : Polynomial k} {j₀ : k} (hj₀ : j₀ ≠ 0)
    (h : jbr A B p q = Polynomial.C j₀) (c : k) :
    rootMultiplicity c p = 0 ∨ rootMultiplicity c q = 0 := by
  by_contra hcon
  push Not at hcon
  have hp : IsRoot p c := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hcon.1)).2
  have hq : IsRoot q c := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hcon.2)).2
  have h0 : eval c (jbr A B p q) = 0 := by
    simp only [jbr, eval_sub, eval_mul, eval_C, hp.eq_zero, hq.eq_zero, mul_zero, zero_mul,
      sub_zero]
  rw [h, eval_C] at h0
  exact hj₀ h0

 




 
theorem L3_PL_inputs {P Q : Poly2 k} {j₀ : k} (hj₀ : j₀ ≠ 0)
    (hJ : jac P Q = MvPolynomial.C j₀) {ψ : PathRing k} {α : ℚ} (hψ : dZ ψ = xpow (1 - α))
    (c : k) :
    0 ≤ degX (evPath ψ P) + degX (evPath ψ Q) + α - 2 ∧
      (0 < degX (evPath ψ P) + degX (evPath ψ Q) + α - 2 →
        degX (evPath ψ P) * (-(rootMultiplicity c (lcX (evPath ψ Q)) : ℚ)) =
          degX (evPath ψ Q) * (-(rootMultiplicity c (lcX (evPath ψ P)) : ℚ))) ∧
      (degX (evPath ψ P) + degX (evPath ψ Q) + α - 2 = 0 →
        (-(rootMultiplicity c (lcX (evPath ψ P)) : ℚ)) = 0 ∨
          (-(rootMultiplicity c (lcX (evPath ψ Q)) : ℚ)) = 0) := by
  obtain ⟨hne₁, hne₂, hΛ, hpos, hzero⟩ := lemmaL3 hj₀ hJ hψ
  refine ⟨hΛ, fun h => ?_, fun h => ?_⟩
  · have := L3_cons_a (lcX_ne_zero hne₁) (lcX_ne_zero hne₂) (hpos h) c
    linear_combination -this
  · rcases L3_cons_b hj₀ (hzero h) c with h' | h'
    · left; rw [h']; simp
    · right; rw [h']; simp


 
theorem L3_path {P Q : Poly2 k} {j₀ : k} (hj₀ : j₀ ≠ 0)
    (hJ : jac P Q = MvPolynomial.C j₀) (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) (c₀ : k) :
    0 ≤ ordPath m c K α P + ordPath m c K α Q + α - 2 ∧
      (0 < ordPath m c K α P + ordPath m c K α Q + α - 2 →
        ordPath m c K α P * (-(rootMultiplicity c₀ (lcPath m c K α Q) : ℚ)) =
          ordPath m c K α Q * (-(rootMultiplicity c₀ (lcPath m c K α P) : ℚ))) ∧
      (ordPath m c K α P + ordPath m c K α Q + α - 2 = 0 →
        (-(rootMultiplicity c₀ (lcPath m c K α P) : ℚ)) = 0 ∨
          (-(rootMultiplicity c₀ (lcPath m c K α Q) : ℚ)) = 0) :=
  L3_PL_inputs hj₀ hJ (dZ_pathPsi m c K α) c₀

 
theorem L3_path_keller {P Q : Poly2 k} (hPQ : IsKeller P Q)
    (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) (c₀ : k) :
    0 ≤ ordPath m c K α P + ordPath m c K α Q + α - 2 ∧
      (0 < ordPath m c K α P + ordPath m c K α Q + α - 2 →
        ordPath m c K α P * (-(rootMultiplicity c₀ (lcPath m c K α Q) : ℚ)) =
          ordPath m c K α Q * (-(rootMultiplicity c₀ (lcPath m c K α P) : ℚ))) ∧
      (ordPath m c K α P + ordPath m c K α Q + α - 2 = 0 →
        (-(rootMultiplicity c₀ (lcPath m c K α P) : ℚ)) = 0 ∨
          (-(rootMultiplicity c₀ (lcPath m c K α Q) : ℚ)) = 0) := by
  obtain ⟨j₀, hj₀, hJ⟩ := (isKeller_iff P Q).mp hPQ
  exact L3_path hj₀ hJ m c K α c₀

end Path
end RationalFibre
