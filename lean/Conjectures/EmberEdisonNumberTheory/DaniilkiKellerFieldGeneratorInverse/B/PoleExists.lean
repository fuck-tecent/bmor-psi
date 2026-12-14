import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.Generator
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/B/PoleExists.lean
-/

open Polynomial

namespace RationalFibre

variable {k : Type*} [Field k]


section Val

variable {F : Poly2 k} (V : ValuationSubring (FunField k)) (hKV : ∀ z ∈ baseField F, z ∈ V)
include hKV

lemma aeval_mem_of_mem {t : FunField k} (ht : t ∈ V) (p : (baseField F)[X]) : aeval t p ∈ V := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hKV _ a.2
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact mul_mem ih ht

lemma valuation_aeval_le_one {t : FunField k} (ht : t ∈ V) (p : (baseField F)[X]) :
    V.valuation (aeval t p) ≤ 1 :=
  (V.valuation_le_one_iff _).2 (aeval_mem_of_mem V hKV ht p)

omit hKV in
lemma valuation_eq_one_of_mul_eq_one {x y : FunField k} (hx : V.valuation x ≤ 1)
    (hy : V.valuation y ≤ 1) (h : x * y = 1) : V.valuation x = 1 := by
  refine le_antisymm hx ?_
  by_contra hlt
  push Not at hlt
  have : V.valuation (x * y) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) hlt
  rw [h, map_one] at this
  exact lt_irrefl _ this

 
lemma valuation_aeval_eq_one {t : FunField k} (ht : t ∈ V) {π f : (baseField F)[X]}
    (hπ : Irreducible π) (hπt : V.valuation (aeval t π) < 1) (hf : ¬ π ∣ f) :
    V.valuation (aeval t f) = 1 := by
  obtain ⟨α, β, h⟩ := hπ.coprime_iff_not_dvd.2 hf
  have h1 : aeval t α * aeval t π + aeval t β * aeval t f = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, h, map_one]
  refine le_antisymm (valuation_aeval_le_one V hKV ht f) ?_
  by_contra hlt
  push Not at hlt
  have : V.valuation (1 : FunField k) < 1 := by
    rw [← h1]
    refine lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_aeval_le_one V hKV ht α)) hπt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_aeval_le_one V hKV ht β)) hlt
  rw [map_one] at this
  exact lt_irrefl _ this

 
lemma mem_iff_not_dvd {t : FunField k} (ht : t ∈ V) {π : (baseField F)[X]} (hπ : Irreducible π)
    (hπt : V.valuation (aeval t π) < 1) {z : FunField k} {f g : (baseField F)[X]}
    (hcop : IsCoprime f g) (hz : z * aeval t g = aeval t f) : z ∈ V ↔ ¬ π ∣ g := by
  constructor
  · intro hzV hπg
    have hπf : ¬ π ∣ f := fun hf => hπ.not_isUnit (hcop.isUnit_of_dvd' hf hπg)
    have h1 := valuation_aeval_eq_one V hKV ht hπ hπt hπf
    obtain ⟨h, rfl⟩ := hπg
    have hlt : V.valuation (aeval t f) < 1 := by
      rw [← hz, map_mul, map_mul, map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hzV)) ?_
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_aeval_le_one V hKV ht h)) hπt
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  · intro hπg
    have hg1 := valuation_aeval_eq_one V hKV ht hπ hπt hπg
    rw [← V.valuation_le_one_iff]
    have := valuation_aeval_le_one V hKV ht f
    rwa [← hz, map_mul, hg1, mul_one] at this


 
lemma exists_irreducible_lt_one {t : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {t} = ⊤) (htr : Transcendental (baseField F) t)
    (ht : t ∈ V) (hV : ∃ z, z ∉ V) :
    ∃ π : (baseField F)[X], Irreducible π ∧ V.valuation (aeval t π) < 1 := by
  classical
  by_contra hno
  push Not at hno
  have hall : ∀ g : (baseField F)[X], g ≠ 0 → V.valuation (aeval t g) = 1 := by
    intro g
    induction g using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact absurd rfl h
    | h₂ u hu =>
      intro _
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      refine valuation_eq_one_of_mul_eq_one V (valuation_aeval_le_one V hKV ht u)
        (valuation_aeval_le_one V hKV ht w) ?_
      rw [← map_mul, hw, map_one]
    | h₃ a p ha hp ih =>
      intro _
      rw [map_mul, map_mul, ih ha, mul_one]
      exact le_antisymm (valuation_aeval_le_one V hKV ht p) (hno p hp.irreducible)
  obtain ⟨z, hz⟩ := hV
  apply hz
  obtain ⟨f, g, hg0, -, hfg⟩ := exists_coprime_ratio htop htr z
  rw [← V.valuation_le_one_iff]
  have := valuation_aeval_le_one V hKV ht f
  rwa [← hfg, map_mul, hall g hg0, mul_one] at this

end Val

lemma adjoin_inv_eq_top {F : Poly2 k} {t : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {t} = ⊤) :
    IntermediateField.adjoin (baseField F) {t⁻¹} = ⊤ := by
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have : t⁻¹⁻¹ ∈ IntermediateField.adjoin (baseField F) {t⁻¹} :=
    IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self _ _)
  rwa [inv_inv] at this

 
theorem poleSet_finite {F G : Poly2 k} {t : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {t} = ⊤) (htr : Transcendental (baseField F) t) :
    (poleSet F G).Finite := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; exact htr isAlgebraic_zero
  have htop' := adjoin_inv_eq_top htop
  have htr' : Transcendental (baseField F) t⁻¹ := fun h => htr (IsAlgebraic.inv_iff.1 h)
  obtain ⟨f, g, hg0, hcop, hfg⟩ := exists_coprime_ratio htop htr ((algebraMap (Poly2 k) (FunField k)) G)
  set S : Finset (baseField F)[X] := (UniqueFactorizationMonoid.normalizedFactors g).toFinset
  have hSirr : ∀ q ∈ S, Irreducible q := fun q hq =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.1 hq)
  
  have hex : ∀ V ∈ poleSet F G, t ∈ V →
      ∃ q ∈ S, t ∈ V ∧ V.valuation (aeval t q) < 1 := by
    intro V hV htV
    obtain ⟨π, hπ, hπt⟩ := exists_irreducible_lt_one V hV.1 htop htr htV ⟨_, hV.2⟩
    have hπg : π ∣ g := by
      by_contra hn
      exact hV.2 ((mem_iff_not_dvd V hV.1 htV hπ hπt hcop hfg).2 hn)
    obtain ⟨q, hq, u, hu⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hg0 hπ hπg
    refine ⟨q, Multiset.mem_toFinset.2 hq, htV, ?_⟩
    have hu1 : V.valuation (aeval t (u : (baseField F)[X])) = 1 := by
      refine valuation_eq_one_of_mul_eq_one V (valuation_aeval_le_one V hV.1 htV _)
        (valuation_aeval_le_one V hV.1 htV (↑u⁻¹ : (baseField F)[X])) ?_
      rw [← map_mul, Units.mul_inv, map_one]
    rw [← hu, map_mul, map_mul, hu1, mul_one]
    exact hπt
  let φ : ValuationSubring (FunField k) → Option (baseField F)[X] := fun V =>
    if h : ∃ q ∈ S, t ∈ V ∧ V.valuation (aeval t q) < 1 then some h.choose else none
  
  have hsame : ∀ V₁ ∈ poleSet F G, ∀ V₂ ∈ poleSet F G, ∀ (s : FunField k) (π : (baseField F)[X]),
      IntermediateField.adjoin (baseField F) {s} = ⊤ → Transcendental (baseField F) s →
      Irreducible π → s ∈ V₁ → s ∈ V₂ → V₁.valuation (aeval s π) < 1 →
      V₂.valuation (aeval s π) < 1 → V₁ = V₂ := by
    intro V₁ h₁ V₂ h₂ s π hstop hstr hπ hs₁ hs₂ hπ₁ hπ₂
    ext z
    obtain ⟨a, b, -, hab, hz⟩ := exists_coprime_ratio hstop hstr z
    rw [mem_iff_not_dvd V₁ h₁.1 hs₁ hπ hπ₁ hab hz, mem_iff_not_dvd V₂ h₂.1 hs₂ hπ hπ₂ hab hz]
  have hinf : ∀ V ∈ poleSet F G, t ∉ V → t⁻¹ ∈ V ∧ V.valuation (aeval t⁻¹ (X : (baseField F)[X])) < 1 := by
    intro V _ htV
    have h1 : t⁻¹ ∈ V.nonunits := (V.inv_mem_nonunits_iff).2 (Or.inr htV)
    rw [aeval_X]
    exact ⟨V.valuation_le_one_iff _ |>.1 (le_of_lt (V.mem_nonunits_iff.1 h1)), V.mem_nonunits_iff.1 h1⟩
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine Set.Finite.subset (s := insert none (some '' (S : Set (baseField F)[X])))
      ((S.finite_toSet.image _).insert _) ?_
    rintro _ ⟨V, -, rfl⟩
    simp only [φ]
    split_ifs with h
    · exact Set.mem_insert_of_mem _ ⟨_, h.choose_spec.1, rfl⟩
    · exact Set.mem_insert _ _
  · intro V₁ h₁ V₂ h₂ he
    by_cases ht₁ : t ∈ V₁ <;> by_cases ht₂ : t ∈ V₂
    · have e₁ := hex V₁ h₁ ht₁
      have e₂ := hex V₂ h₂ ht₂
      simp only [φ, dif_pos e₁, dif_pos e₂, Option.some.injEq] at he
      have s₁ := e₁.choose_spec
      have s₂ := e₂.choose_spec
      rw [← he] at s₂
      exact hsame V₁ h₁ V₂ h₂ t _ htop htr (hSirr _ s₁.1) ht₁ ht₂ s₁.2.2 s₂.2.2
    · have e₁ := hex V₁ h₁ ht₁
      have n₂ : ¬ ∃ q ∈ S, t ∈ V₂ ∧ V₂.valuation (aeval t q) < 1 := fun ⟨_, _, h, _⟩ => ht₂ h
      simp only [φ, dif_pos e₁, dif_neg n₂] at he
      exact absurd he (Option.some_ne_none _)
    · have e₂ := hex V₂ h₂ ht₂
      have n₁ : ¬ ∃ q ∈ S, t ∈ V₁ ∧ V₁.valuation (aeval t q) < 1 := fun ⟨_, _, h, _⟩ => ht₁ h
      simp only [φ, dif_pos e₂, dif_neg n₁] at he
      exact absurd he.symm (Option.some_ne_none _)
    · obtain ⟨i₁, l₁⟩ := hinf V₁ h₁ ht₁
      obtain ⟨i₂, l₂⟩ := hinf V₂ h₂ ht₂
      exact hsame V₁ h₁ V₂ h₂ t⁻¹ X htop' htr' irreducible_X i₁ i₂ l₁ l₂

 
theorem poleSet_nonempty {F G : Poly2 k} (hGtr : Transcendental (baseField F) ((algebraMap (Poly2 k) (FunField k)) G)) :
    (poleSet F G).Nonempty := by
  classical
  have hG0 : (algebraMap (Poly2 k) (FunField k)) G ≠ 0 := fun h => hGtr (h ▸ isAlgebraic_zero)
  set u := ((algebraMap (Poly2 k) (FunField k)) G)⁻¹ with hu
  let A : Subring (FunField k) := (Algebra.adjoin (baseField F) {u}).toSubring
  have huA : u ∈ A := Algebra.subset_adjoin (Set.mem_singleton u)
  let I : Ideal A := Ideal.span {⟨u, huA⟩}
  have hI : I ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨⟨w, hw⟩, hwu⟩ := isUnit_iff_exists_inv.1 h
    have hw' : w ∈ Algebra.adjoin (baseField F) {u} := hw
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw'
    obtain ⟨p, hp⟩ := hw'
    have huw : u * w = 1 := congrArg Subtype.val hwu
    apply hGtr
    rw [← inv_inv ((algebraMap (Poly2 k) (FunField k)) G), ← hu]
    refine IsAlgebraic.inv_iff.2 ⟨X * p - 1, fun h0 => ?_, ?_⟩
    · have := congrArg (fun q => q.coeff 0) h0
      simp at this
    · rw [map_sub, map_mul, aeval_X, map_one]
      have : (aeval u) p = w := hp
      rw [this, huw, sub_self]
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨V, fun z hz => ?_, fun hGV => ?_⟩
  · have : z ∈ A := Subalgebra.algebraMap_mem _ (⟨z, hz⟩ : baseField F)
    exact hAV this
  · have huV : u ∈ V.nonunits := hIV ⟨⟨u, huA⟩, Ideal.subset_span rfl, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff] at huV
    have hle := (V.valuation_le_one_iff _).2 hGV
    have : V.valuation (u * (algebraMap (Poly2 k) (FunField k)) G) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hle) huV
    rw [hu, inv_mul_cancel₀ hG0, map_one] at this
    exact lt_irrefl _ this


 
theorem poleCount_ne_zero [CharZero k] {F G : Poly2 k} (hK : IsKeller F G) (hF : IsFieldGenerator F) :
    poleCount F G ≠ 0 := by
  obtain ⟨t, ht⟩ := hF
  have hGtr := transcendental_baseField_of_algebraicIndependent (algebraicIndependent_of_isKeller hK)
  have htop' := adjoin_generator_eq_top ht
  have htr := transcendental_generator htop' hGtr
  exact ((Set.ncard_pos (poleSet_finite (G := G) htop' htr)).2 (poleSet_nonempty hGtr)).ne'

end RationalFibre
