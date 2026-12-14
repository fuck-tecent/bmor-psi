import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Polynomial.FieldDivision

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Path/Ring.lean
-/

open Polynomial

namespace RationalFibre
namespace Path

 
abbrev PathRing (k : Type*) [Field k] := AddMonoidAlgebra (Polynomial k) ℚ

variable {k : Type*} [Field k]

 
noncomputable def xpow (e : ℚ) : PathRing k := AddMonoidAlgebra.single e 1

lemma xpow_mul_xpow (e₁ e₂ : ℚ) : (xpow e₁ * xpow e₂ : PathRing k) = xpow (e₁ + e₂) := by
  simp [xpow, AddMonoidAlgebra.single_mul_single]

 

 
noncomputable def coeffMul (w : ℚ → Polynomial k) (f : PathRing k) : PathRing k :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite (fun e => w e * f.coeff e)
      (f.coeff.support.finite_toSet.subset fun e he => by
        change e ∈ f.coeff.support
        exact Finsupp.mem_support_iff.mpr (fun h => he (by simp [h]))))

@[simp] lemma coeff_coeffMul (w : ℚ → Polynomial k) (f : PathRing k) (e : ℚ) :
    (coeffMul w f).coeff e = w e * f.coeff e := rfl

 

 
def Bdd (f : PathRing k) (a : ℚ) : Prop := ∀ e, a < e → f.coeff e = 0

lemma Bdd.le_of_mem {f : PathRing k} {a : ℚ} (hf : Bdd f a) {e : ℚ} (he : e ∈ f.coeff.support) :
    e ≤ a :=
  not_lt.mp fun h => (Finsupp.mem_support_iff.mp he) (hf e h)

lemma Bdd.sub {f g : PathRing k} {a : ℚ} (hf : Bdd f a) (hg : Bdd g a) : Bdd (f - g) a := by
  intro e he
  have h1 : (f - g).coeff e = f.coeff e - g.coeff e := by
    rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, sub_eq_add_neg]
    rfl
  rw [h1, hf e he, hg e he, sub_zero]

lemma coeff_sub (f g : PathRing k) (e : ℚ) : (f - g).coeff e = f.coeff e - g.coeff e := by
  rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, sub_eq_add_neg]
  rfl

lemma Bdd.coeffMul {f : PathRing k} {a : ℚ} (hf : Bdd f a) (w : ℚ → Polynomial k) :
    Bdd (coeffMul w f) a := by
  intro e he
  rw [coeff_coeffMul, hf e he, mul_zero]


 
theorem coeff_mul_top {f g : PathRing k} {a b : ℚ} (hf : Bdd f a) (hg : Bdd g b) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have hinner : ∀ e ∈ f.coeff.support, e ≠ a →
      (g.coeff.sum fun m₂ r₂ => if e + m₂ = a + b then f.coeff e * r₂ else 0) = 0 := by
    intro e he hne
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro e' he'
    rw [ite_eq_right]
    intro h
    have h1 := hf.le_of_mem he
    have h2 := hg.le_of_mem he'
    have h3 : e < a := lt_of_le_of_ne h1 hne
    linarith
  rw [Finset.sum_eq_single a hinner]
  · rw [Finsupp.sum]
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left rfl]
    · intro e' _ hne
      rw [ite_eq_right]
      intro h
      exact hne (by linarith)
    · intro hb
      rw [Finsupp.notMem_support_iff.mp hb]
      simp
  · intro ha
    rw [Finsupp.notMem_support_iff.mp ha]
    simp

 
theorem bdd_mul {f g : PathRing k} {a b : ℚ} (hf : Bdd f a) (hg : Bdd g b) :
    Bdd (f * g) (a + b) := by
  classical
  intro c hc
  by_contra hne
  have hmem : c ∈ (f * g).coeff.support := Finsupp.mem_support_iff.mpr hne
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset f g hmem)
  linarith [hf.le_of_mem hx, hg.le_of_mem hy]

 
noncomputable def degX (f : PathRing k) : ℚ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.max' h else 0

 
noncomputable def lcX (f : PathRing k) : Polynomial k := f.coeff (degX f)

lemma support_nonempty {f : PathRing k} (hf : f ≠ 0) : f.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr (by simpa using hf)

lemma le_degX {f : PathRing k} {e : ℚ} (he : e ∈ f.coeff.support) : e ≤ degX f := by
  rw [degX, dite_eq_left ⟨e, he⟩]
  exact Finset.le_max' _ e he

lemma bdd_degX (f : PathRing k) : Bdd f (degX f) := by
  intro e he
  by_contra hne
  exact absurd (le_degX (Finsupp.mem_support_iff.mpr hne)) (not_le.mpr he)

lemma degX_mem_support {f : PathRing k} (hf : f ≠ 0) : degX f ∈ f.coeff.support := by
  rw [degX, dite_eq_left (support_nonempty hf)]
  exact Finset.max'_mem _ _

lemma lcX_ne_zero {f : PathRing k} (hf : f ≠ 0) : lcX f ≠ 0 :=
  Finsupp.mem_support_iff.mp (degX_mem_support hf)

 
lemma degX_eq_of {f : PathRing k} {a : ℚ} (hf : Bdd f a) (ha : f.coeff a ≠ 0) : degX f = a :=
  le_antisymm (hf.le_of_mem (degX_mem_support (fun h => ha (by simp [h]))))
    (le_degX (Finsupp.mem_support_iff.mpr ha))

 
theorem degX_mul {f g : PathRing k} (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 ∧ degX (f * g) = degX f + degX g ∧ lcX (f * g) = lcX f * lcX g := by
  have htop := coeff_mul_top (bdd_degX f) (bdd_degX g)
  have hne : (f * g).coeff (degX f + degX g) ≠ 0 := by
    rw [htop]; exact mul_ne_zero (lcX_ne_zero hf) (lcX_ne_zero hg)
  have hdeg := degX_eq_of (bdd_mul (bdd_degX f) (bdd_degX g)) hne
  refine ⟨fun h => hne (by simp [h]), hdeg, ?_⟩
  rw [lcX, hdeg, htop]; rfl

 

section Derivations

 


 
noncomputable def eulerLin : PathRing k →ₗ[k] PathRing k where
  toFun f := coeffMul (fun e => Polynomial.C (e : k)) f
  map_add' f g := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
    simp only [coeff_coeffMul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  map_smul' c f := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
    simp only [coeff_coeffMul, AddMonoidAlgebra.coeff_smul_apply, RingHom.id_apply]
    exact mul_smul_comm c (Polynomial.C (e : k)) (f.coeff e)

 
noncomputable def dZLin : PathRing k →ₗ[k] PathRing k where
  toFun f := AddMonoidAlgebra.ofCoeff (f.coeff.mapRange derivative derivative_zero)
  map_add' f g := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.mapRange_apply,
      derivative_add]
  map_smul' c f := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
    simp only [AddMonoidAlgebra.coeff_smul_apply, Finsupp.mapRange_apply, RingHom.id_apply]
    exact derivative_smul c _

@[simp] lemma coeff_eulerLin (f : PathRing k) (e : ℚ) :
    (eulerLin f).coeff e = Polynomial.C (e : k) * f.coeff e := rfl

@[simp] lemma coeff_dZLin (f : PathRing k) (e : ℚ) :
    (dZLin f).coeff e = derivative (f.coeff e) := rfl

lemma eulerLin_single (e : ℚ) (θ : Polynomial k) :
    eulerLin (AddMonoidAlgebra.single e θ) = AddMonoidAlgebra.single e (Polynomial.C (e : k) * θ) := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e' => ?_)
  change Polynomial.C (e' : k) * (AddMonoidAlgebra.single e θ).coeff e' = _
  by_cases h : e = e'
  · subst e'
    simp [AddMonoidAlgebra.coeff_single]
  · simp [AddMonoidAlgebra.coeff_single, Ne.symm h]

lemma dZLin_single (e : ℚ) (θ : Polynomial k) :
    dZLin (AddMonoidAlgebra.single e θ) = AddMonoidAlgebra.single e (derivative θ) := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e' => ?_)
  change derivative ((AddMonoidAlgebra.single e θ).coeff e') = _
  by_cases h : e = e'
  · subst e'
    simp [AddMonoidAlgebra.coeff_single]
  · simp [AddMonoidAlgebra.coeff_single, h]

 
lemma induction₂ {P : PathRing k → PathRing k → Prop} (h0l : ∀ b, P 0 b) (h0r : ∀ a, P a 0)
    (hal : ∀ a₁ a₂ b, P a₁ b → P a₂ b → P (a₁ + a₂) b)
    (har : ∀ a b₁ b₂, P a b₁ → P a b₂ → P a (b₁ + b₂))
    (hs : ∀ e₁ θ₁ e₂ θ₂, P (AddMonoidAlgebra.single e₁ θ₁) (AddMonoidAlgebra.single e₂ θ₂))
    (a b : PathRing k) : P a b := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact h0l b
  | add x y hx hy => exact hal x y b hx hy
  | single e₁ θ₁ =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => exact h0r _
    | add x y hx hy => exact har _ x y hx hy
    | single e₂ θ₂ => exact hs e₁ θ₁ e₂ θ₂

 
noncomputable def euler [CharZero k] : Derivation k (PathRing k) (PathRing k) :=
  Derivation.mk' eulerLin (by
    intro a b
    simp only [smul_eq_mul]
    refine induction₂ (P := fun a b => eulerLin (a * b) = a * eulerLin b + b * eulerLin a)
      ?_ ?_ ?_ ?_ ?_ a b
    · intro b; simp
    · intro a; simp
    · intro a₁ a₂ b h₁ h₂
      rw [add_mul, map_add, map_add, h₁, h₂]; ring
    · intro a b₁ b₂ h₁ h₂
      rw [mul_add, map_add, map_add, h₁, h₂]; ring
    · intro e₁ θ₁ e₂ θ₂
      rw [AddMonoidAlgebra.single_mul_single, eulerLin_single, eulerLin_single, eulerLin_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        (add_comm) e₂ e₁, ← AddMonoidAlgebra.single_add]
      congr 1
      rw [Rat.cast_add, Polynomial.C_add]
      ring)

 
noncomputable def dZ : Derivation k (PathRing k) (PathRing k) :=
  Derivation.mk' dZLin (by
    intro a b
    simp only [smul_eq_mul]
    refine induction₂ (P := fun a b => dZLin (a * b) = a * dZLin b + b * dZLin a)
      ?_ ?_ ?_ ?_ ?_ a b
    · intro b; simp
    · intro a; simp
    · intro a₁ a₂ b h₁ h₂
      rw [add_mul, map_add, map_add, h₁, h₂]; ring
    · intro a b₁ b₂ h₁ h₂
      rw [mul_add, map_add, map_add, h₁, h₂]; ring
    · intro e₁ θ₁ e₂ θ₂
      rw [AddMonoidAlgebra.single_mul_single, dZLin_single, dZLin_single, dZLin_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        (add_comm) e₂ e₁, ← AddMonoidAlgebra.single_add, derivative_mul]
      congr 1
      ring)

@[simp] lemma coeff_euler [CharZero k] (f : PathRing k) (e : ℚ) :
    (euler f).coeff e = Polynomial.C (e : k) * f.coeff e := rfl

@[simp] lemma coeff_dZ (f : PathRing k) (e : ℚ) :
    (dZ f).coeff e = derivative (f.coeff e) := rfl

lemma euler_single [CharZero k] (e : ℚ) (θ : Polynomial k) :
    euler (AddMonoidAlgebra.single e θ) = AddMonoidAlgebra.single e (Polynomial.C (e : k) * θ) :=
  eulerLin_single e θ

lemma dZ_single (e : ℚ) (θ : Polynomial k) :
    dZ (AddMonoidAlgebra.single e θ) = AddMonoidAlgebra.single e (derivative θ) :=
  dZLin_single e θ

lemma euler_xpow_one [CharZero k] : euler (xpow 1 : PathRing k) = xpow 1 := by
  rw [xpow, euler_single]; simp

lemma dZ_xpow (e : ℚ) : dZ (xpow e : PathRing k) = 0 := by
  rw [xpow, dZ_single]; simp

lemma Bdd.euler [CharZero k] {f : PathRing k} {a : ℚ} (hf : Bdd f a) : Bdd (euler f) a := by
  intro e he; rw [coeff_euler, hf e he, mul_zero]

lemma Bdd.dZ {f : PathRing k} {a : ℚ} (hf : Bdd f a) : Bdd (dZ f) a := by
  intro e he; rw [coeff_dZ, hf e he, derivative_zero]

end Derivations

 


 
theorem derivation_aeval {S : Type*} [CommRing S] [Algebra k S] (D : Derivation k S S)
    (f : Fin 2 → S) (P : Poly2 k) :
    D (MvPolynomial.aeval f P) =
      MvPolynomial.aeval f (MvPolynomial.pderiv 0 P) * D (f 0) +
        MvPolynomial.aeval f (MvPolynomial.pderiv 1 P) * D (f 1) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, hp,
      map_add]
    fin_cases j <;> simp [MvPolynomial.pderiv_X] <;> ring


 
theorem jac_aeval_derivations {S : Type*} [CommRing S] [Algebra k S]
    (D₁ D₂ : Derivation k S S) (f : Fin 2 → S) (P Q : Poly2 k) :
    D₁ (MvPolynomial.aeval f P) * D₂ (MvPolynomial.aeval f Q) -
        D₂ (MvPolynomial.aeval f P) * D₁ (MvPolynomial.aeval f Q) =
      MvPolynomial.aeval f (jac P Q) * (D₁ (f 0) * D₂ (f 1) - D₂ (f 0) * D₁ (f 1)) := by
  simp only [derivation_aeval, jac, map_sub, map_mul]
  ring

 

 
noncomputable def evPath (ψ : PathRing k) : Poly2 k →ₐ[k] PathRing k :=
  MvPolynomial.aeval ![xpow 1, ψ]

@[simp] lemma evPath_X0 (ψ : PathRing k) : evPath ψ (MvPolynomial.X 0) = xpow 1 := by
  simp [evPath]

@[simp] lemma evPath_X1 (ψ : PathRing k) : evPath ψ (MvPolynomial.X 1) = ψ := by
  simp [evPath]



 
noncomputable def pathPsi (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) : PathRing k :=
  (∑ i ∈ (Finset.range K).filter (fun i : ℕ => (i : ℚ) < α * m),
      AddMonoidAlgebra.single (1 - (i : ℚ) / m) (Polynomial.C (c i))) +
    AddMonoidAlgebra.single (1 - α) Polynomial.X

 
lemma dZ_pathPsi [CharZero k] (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) :
    dZ (pathPsi m c K α) = xpow (1 - α) := by
  rw [pathPsi, map_add, map_sum]
  simp [dZ_single, xpow]

 
noncomputable def ordPath (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) (P : Poly2 k) : ℚ :=
  degX (evPath (pathPsi m c K α) P)

 
noncomputable def lcPath (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) (P : Poly2 k) : Polynomial k :=
  lcX (evPath (pathPsi m c K α) P)

end Path
end RationalFibre
