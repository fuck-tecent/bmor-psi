import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.OnePole.Gauss
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.OnePole.CritValue
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.OnePole.TwoDisc
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/OnePole/FibrePrime.lean
-/

open Polynomial RationalFibre.IC RationalFibre.OnePole

namespace RationalFibre

variable {k : Type*} [Field k]


 
lemma valuation_eq_one_comap {K L : Type*} [Field K] [Field L] (V : ValuationSubring L)
    (O : ValuationSubring K) (f : K →+* L) (hOV : ∀ x, x ∈ O ↔ f x ∈ V) {x : K}
    (h : V.valuation (f x) = 1) : O.valuation x = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at h; exact zero_ne_one h
  refine valuation_eq_one_of_mem_of_inv_mem O hx0 ((hOV x).2 ((V.valuation_le_one_iff _).1 h.le))
    ((hOV _).2 ?_)
  rw [map_inv₀, ← V.valuation_le_one_iff, map_inv₀, h, inv_one]

lemma mem_of_valuation_eq_one {K : Type*} [Field K] (O : ValuationSubring K) {x : K}
    (h : O.valuation x = 1) : x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

variable [IsAlgClosed k] [CharZero k]

 
theorem false_of_two_primes {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k}
    (htop : IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, t} = ⊤) {g : (baseField F)[X]} (hg : aeval t g = (algebraMap (Poly2 k) (FunField k)) G)
    {c : k} {C₁ C₂ : Poly2 k} (h₁ : Prime C₁) (h₂ : Prime C₂) (hna : ¬ Associated C₁ C₂)
    (hd₁ : C₁ ∣ F - MvPolynomial.C c) (hd₂ : C₂ ∣ F - MvPolynomial.C c) : False := by
  classical
  have hind := algebraicIndependent_of_isKeller hK
  have hGtr : Transcendental (baseField F) ((algebraMap (Poly2 k) (FunField k)) G) :=
    transcendental_baseField_of_algebraicIndependent hind
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  have htop' := adjoin_generator_eq_top htop
  have htr : Transcendental (baseField F) t := transcendental_generator htop' hGtr
  have ht0 : t ≠ 0 := by rintro rfl; exact htr isAlgebraic_zero
  set P₁ := vertPlace hK hFtr h₁ hd₁ with hP₁
  set P₂ := vertPlace hK hFtr h₂ hd₂ with hP₂
  have hV₁ : P₁.V = vertVal h₁ := rfl
  have hV₂ : P₂.V = vertVal h₂ := rfl
  have hπ₁ : P₁.π = (algebraMap (Poly2 k) (FunField k)) (F - MvPolynomial.C c) := rfl
  have hπ₂ : P₂.π = (algebraMap (Poly2 k) (FunField k)) (F - MvPolynomial.C c) := rfl
  set π := (algebraMap (Poly2 k) (FunField k)) (F - MvPolynomial.C c) with hπ
  have hπK : π ∈ baseField F := hπ₁ ▸ P₁.π_mem
  have hπ0 : π ≠ 0 := hπ₁ ▸ P₁.π_ne
  
  have hO : ∀ z ∈ baseField F, z ∈ P₁.V ↔ z ∈ P₂.V := fun z hz => by
    rw [hV₁, hV₂]
    exact (mem_vertVal_iff_of_mem_baseField hFtr h₁ hd₁ hz).trans
      (mem_vertVal_iff_of_mem_baseField hFtr h₂ hd₂ hz).symm
  
  obtain ⟨a₁, r₁, ha₁, hG₁⟩ := P₁.exists_gauss ht0 hg
  obtain ⟨a₂, r₂, ha₂, hG₂⟩ := P₂.exists_gauss ht0 hg
  rw [hπ₁] at hG₁
  rw [hπ₂] at hG₂
  have hπr : ∀ r : ℤ, π ^ r ∈ baseField F := fun r =>
    Subfield.zpow_mem (baseField F).toSubfield hπK r
  set A₁ : baseField F := ⟨a₁, ha₁⟩
  set A₂ : baseField F := ⟨a₂, ha₂⟩
  set l₁ : baseField F := ⟨π ^ r₁, hπr r₁⟩
  set l₂ : baseField F := ⟨π ^ r₂, hπr r₂⟩
  have hl₁ : l₁ ≠ 0 := fun h => zpow_ne_zero r₁ hπ0 (congrArg Subtype.val h)
  have hl₂ : l₂ ≠ 0 := fun h => zpow_ne_zero r₂ hπ0 (congrArg Subtype.val h)
  
  have hE₁ := P₁.good_coord hg A₁ l₁ hl₁ (by exact hG₁)
  have hE₂ := P₂.good_coord hg A₂ l₂ hl₂ (by exact hG₂)
  
  let O : ValuationSubring (baseField F) := P₁.V.comap (algebraMap (baseField F) (FunField k))
  have hOV₁ : ∀ x : baseField F, x ∈ O ↔ (algebraMap (baseField F) (FunField k)) x ∈ P₁.V := fun x => Iff.rfl
  have hOV₂ : ∀ x : baseField F, x ∈ O ↔ (algebraMap (baseField F) (FunField k)) x ∈ P₂.V := fun x =>
    (hOV₁ x).trans (hO _ (SetLike.coe_mem x))
  have hGC₁ : GoodCoord O g A₁ l₁ := by
    obtain ⟨hc, i, hi, hu⟩ := hE₁
    exact ⟨fun j => (hOV₁ _).2 (hc j), i, hi, valuation_eq_one_comap P₁.V O (algebraMap (baseField F) (FunField k)) hOV₁ hu⟩
  have hGC₂ : GoodCoord O g A₂ l₂ := by
    obtain ⟨hc, i, hi, hu⟩ := hE₂
    exact ⟨fun j => (hOV₂ _).2 (hc j), i, hi, valuation_eq_one_comap P₂.V O (algebraMap (baseField F) (FunField k)) hOV₂ hu⟩
  
  obtain ⟨𝒪, h𝒪⟩ := exists_comap_eq (algebraMap (baseField F) (AlgebraicClosure (baseField F))) O
  have hkO : ∀ a : k, algebraMap k (baseField F) a ∈ O := fun a => by
    rw [hOV₁, ← IsScalarTower.algebraMap_apply]; exact P₁.k_mem a
  have hk𝒪 : ∀ a : k, algebraMap (baseField F) (AlgebraicClosure (baseField F))
      (algebraMap k (baseField F) a) ∈ 𝒪 := fun a => (h𝒪 _).2 (hkO a)
  haveI := charZero_residueField 𝒪 ((algebraMap (baseField F) (AlgebraicClosure (baseField F))).comp
    (algebraMap k (baseField F))) hk𝒪
  have hF𝒪 : algebraMap (baseField F) (AlgebraicClosure (baseField F)) (Fk F) ∈ 𝒪 := by
    refine (h𝒪 _).2 ((hOV₁ _).2 ?_)
    rw [hV₁, mem_vertVal]; exact Mq_poly h₁ F
  
  have hcrit : ∀ θ : AlgebraicClosure (baseField F), aeval θ (derivative g) = 0 → aeval θ g ∈ 𝒪 :=
    fun θ hθ => crit_value_mem hK htop hg 𝒪 hk𝒪 hF𝒪 (Algebra.IsAlgebraic.isAlgebraic θ) hθ
  
  obtain ⟨hε, hb⟩ := two_disc O 𝒪 h𝒪 hcrit hl₁ hl₂ hGC₁ hGC₂
  obtain ⟨hεO, hεO'⟩ := mem_of_valuation_eq_one O hε
  set ε : FunField k := (algebraMap (baseField F) (FunField k)) (l₁ / l₂) with hεdef
  set b : FunField k := (algebraMap (baseField F) (FunField k)) ((A₁ - A₂) / l₁ * (l₁ / l₂)) with hbdef
  have hεV : ε ∈ P₂.V := (hOV₂ _).1 hεO
  have hεV' : ε⁻¹ ∈ P₂.V := by rw [hεdef, ← map_inv₀]; exact (hOV₂ _).1 hεO'
  have hbV : b ∈ P₂.V := (hOV₂ _).1 (mul_mem hb hεO)
  have hε0 : ε ≠ 0 := (RationalFibre.hom_apply_ne_zero _).2 (div_ne_zero hl₁ hl₂)
  have ht : (t - a₂) / π ^ r₂ = ε * ((t - a₁) / π ^ r₁) + b := by
    have e1 : ε = π ^ r₁ / π ^ r₂ := by rw [hεdef, map_div₀]; rfl
    have e2 : b = (a₁ - a₂) / π ^ r₁ * (π ^ r₁ / π ^ r₂) := by
      rw [hbdef, map_mul, map_div₀, map_div₀, map_sub]; rfl
    rw [e1, e2]
    have h1 : π ^ r₁ ≠ 0 := zpow_ne_zero r₁ hπ0
    have h2 : π ^ r₂ ≠ 0 := zpow_ne_zero r₂ hπ0
    field_simp
    ring
  have hG₂' : IsGauss P₂ ((t - a₂) / P₂.π ^ r₂) := hG₂
  rw [hπ₂, ht] at hG₂'
  have hG₁₂ : IsGauss P₂ ((t - a₁) / π ^ r₁) :=
    P₂.gauss_of_affine (ε := ε) (b := b) (SetLike.coe_mem (l₁ / l₂))
      (SetLike.coe_mem ((A₁ - A₂) / l₁ * (l₁ / l₂))) hεV hεV' hε0 hbV rfl hG₂'
  
  set t₁ := (t - a₁) / π ^ r₁ with ht₁
  have htmem : t ∈ IntermediateField.adjoin (baseField F) {t₁} := by
    have e : t = (algebraMap (baseField F) (FunField k)) l₁ * t₁ + (algebraMap (baseField F) (FunField k)) A₁ := by
      show t = π ^ r₁ * ((t - a₁) / π ^ r₁) + a₁
      rw [mul_div_cancel₀ _ (zpow_ne_zero r₁ hπ0)]; ring
    rw [e]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ _)) (IntermediateField.algebraMap_mem _ _)
  have htop₁ : IntermediateField.adjoin (baseField F) {t₁} = ⊤ := by
    rw [eq_top_iff, ← htop']
    exact IntermediateField.adjoin_simple_le_iff.2 htmem
  have htr₁ : Transcendental (baseField F) t₁ := transcendental_generator htop₁ hGtr
  have hG₁' : IsGauss P₁ t₁ := hG₁
  have heq := VertPlace.eq_of_common_gauss P₁ P₂ hO htop₁ htr₁ hG₁' hG₁₂
  rw [hV₁, hV₂] at heq
  exact vertVal_ne h₁ h₂ hna heq

 
theorem fibres_irreducible_of_generator {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k}
    (htop : IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, t} = ⊤) {g : (baseField F)[X]} (hg : (algebraMap (Poly2 k) (FunField k)) G = aeval t g)
    (c : k) : Irreducible (F - MvPolynomial.C c) := by
  classical
  have hind := algebraicIndependent_of_isKeller hK
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  set x := F - MvPolynomial.C c with hx
  have hx0 : x ≠ 0 := by
    intro h0
    apply hFtr
    have : F = MvPolynomial.C c := sub_eq_zero.1 h0
    rw [this, ← MvPolynomial.algebraMap_eq]
    exact isAlgebraic_algebraMap _
  have hxu : ¬ IsUnit x := by
    intro hu
    obtain ⟨r, -, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
    apply hFtr
    have : F = MvPolynomial.C (r + c) := by
      rw [map_add, ← hr, hx, sub_add_cancel]
    rw [this, ← MvPolynomial.algebraMap_eq]
    exact isAlgebraic_algebraMap _
  by_contra hirr
  obtain ⟨q₁, hq₁, ⟨E, hE⟩⟩ := WfDvdMonoid.exists_irreducible_factor hxu hx0
  have hE0 : E ≠ 0 := by rintro rfl; rw [mul_zero] at hE; exact hx0 hE
  have hEu : ¬ IsUnit E := by
    intro hu
    apply hirr
    rw [hE]
    exact (irreducible_mul_isUnit hu).2 hq₁
  obtain ⟨q₂, hq₂, hq₂E⟩ := WfDvdMonoid.exists_irreducible_factor hEu hE0
  have hp₁ : Prime q₁ := hq₁.prime
  have hp₂ : Prime q₂ := hq₂.prime
  have hd₁ : q₁ ∣ x := ⟨E, hE⟩
  have hd₂ : q₂ ∣ x := hq₂E.trans ⟨q₁, by rw [hE, mul_comm]⟩
  have hna : ¬ Associated q₁ q₂ := by
    intro ha
    have hsq : q₁ * q₁ ∣ x := by
      rw [hE]
      exact mul_dvd_mul_left q₁ (ha.dvd.trans hq₂E)
    exact hq₁.not_isUnit (isUnit_of_sq_dvd_sub_of_isKeller hK hsq)
  exact false_of_two_primes hK htop hg.symm hp₁ hp₂ hna hd₁ hd₂

end RationalFibre
