import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Algebraic.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/IC/Poly.lean
-/

open Polynomial

namespace RationalFibre.IC

 
noncomputable def bev {k S : Type*} [CommRing k] [CommRing S] (ι : k →+* S) (a b : S) :
    k[X][X] →+* S :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom ι a) b

lemma bev_apply {k S : Type*} [CommRing k] [CommRing S] (ι : k →+* S) (a b : S) (h : k[X][X]) :
    bev ι a b h = h.eval₂ (Polynomial.eval₂RingHom ι a) b := rfl

 
lemma bev_map {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S'] (ι : k →+* S) (ψ : S →+* S')
    (a b : S) (h : k[X][X]) : ψ (bev ι a b h) = bev (ψ.comp ι) (ψ a) (ψ b) h := by
  rw [bev_apply, bev_apply, Polynomial.hom_eval₂]
  congr 1
  ext c
  · simp
  · simp

lemma bev_C_C {k S : Type*} [CommRing k] [CommRing S] (ι : k →+* S) (a b : S) (c : k) :
    bev ι a b (C (C c)) = ι c := by
  simp [bev_apply]

 
def Tgt (k : Type*) [Field k] := k[X]

noncomputable instance (k : Type*) [Field k] : CommRing (Tgt k) := inferInstanceAs (CommRing k[X])
instance (k : Type*) [Field k] : IsDomain (Tgt k) := inferInstanceAs (IsDomain k[X])

 
def toT {k : Type*} [Field k] (p : k[X]) : Tgt k := p

lemma toT_mul {k : Type*} [Field k] (p q : k[X]) : toT (p * q) = toT p * toT q := rfl
lemma toT_add {k : Type*} [Field k] (p q : k[X]) : toT (p + q) = toT p + toT q := rfl
lemma toT_pow {k : Type*} [Field k] (p : k[X]) (n : ℕ) : toT (p ^ n) = toT p ^ n := rfl


 
theorem isUnit_leadingCoeff_of_curve {k : Type*} [Field k] {h : k[X][X]} (hh : Irreducible h)
    {l₁ l₂ : k[X]} (hl₁ : 0 < l₁.natDegree) (he : bev (C : k →+* k[X]) l₁ l₂ h = 0) :
    IsUnit h.leadingCoeff := by
  letI : Algebra k[X] (Tgt k) :=
    RingHom.toAlgebra ((Polynomial.eval₂RingHom (C : k →+* k[X]) l₁ : k[X] →+* k[X]) : k[X] →+* Tgt k)
  have halg : ∀ q : k[X], algebraMap k[X] (Tgt k) q = toT (q.comp l₁) := fun q => rfl
  have hinj : Function.Injective (algebraMap k[X] (Tgt k)) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [halg] at hq
    have hq' : q.comp l₁ = 0 := hq
    rw [comp_eq_zero_iff] at hq'
    rcases hq' with hq' | ⟨-, hq'⟩
    · exact hq'
    · exfalso
      have := congrArg natDegree hq'
      rw [natDegree_C] at this
      omega
  haveI : Module.IsTorsionFree k[X] (Tgt k) := (Module.isTorsionFree_iff_algebraMap_injective).2 hinj
  have hcompC : (algebraMap k[X] (Tgt k)).comp (C : k →+* k[X]) =
      ((C : k →+* k[X]) : k →+* Tgt k) := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, halg, C_comp]; rfl
  
  have hev : ∀ l : k[X], (l.map (C : k →+* k[X])).eval₂ (algebraMap k[X] (Tgt k)) (toT X) = toT l := by
    intro l
    rw [eval₂_map, hcompC]
    exact eval₂_C_X
  have hlc : l₁.leadingCoeff ≠ 0 := by
    intro h0; rw [leadingCoeff_eq_zero] at h0; rw [h0] at hl₁; simp at hl₁
  
  have hXint : IsIntegral k[X] (toT (X : k[X])) := by
    let P : k[X][X] := C (C l₁.leadingCoeff⁻¹) * (l₁.map C - C X)
    have hdeg : (C X : k[X][X]).natDegree < (l₁.map C).natDegree := by
      rw [natDegree_C, natDegree_map_eq_of_injective C_injective]; exact hl₁
    have hlcP : (l₁.map C - C X : k[X][X]).leadingCoeff = C l₁.leadingCoeff := by
      rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hdeg),
        leadingCoeff_map_of_injective C_injective]
    refine ⟨P, ?_, ?_⟩
    · apply monic_C_mul_of_mul_leadingCoeff_eq_one
      rw [hlcP, ← C_mul, inv_mul_cancel₀ hlc, C_1]
    · simp only [P, eval₂_mul, eval₂_C, eval₂_sub, hev]
      rw [halg X, X_comp, sub_self, mul_zero]
  have hint : ∀ l : k[X], IsIntegral k[X] (toT l) := by
    intro l
    induction l using Polynomial.induction_on with
    | C c =>
      have : toT (C c) = algebraMap k[X] (Tgt k) (C c) := by rw [halg, C_comp]
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => rw [toT_add]; exact IsIntegral.add hp hq
    | monomial n c _ =>
      rw [toT_mul, toT_pow]
      refine IsIntegral.mul ?_ (IsIntegral.pow hXint _)
      have : toT (C c) = algebraMap k[X] (Tgt k) (C c) := by rw [halg, C_comp]
      rw [this]; exact isIntegral_algebraMap
  have hl₂int := hint l₂
  have hae : Polynomial.aeval (toT l₂) h = 0 := he
  obtain ⟨N, hN⟩ := minpoly.isIntegrallyClosed_dvd hl₂int hae
  have hM : ¬ IsUnit (minpoly k[X] (toT l₂)) := by
    intro hu
    have := minpoly.natDegree_pos hl₂int
    rw [natDegree_eq_zero_of_isUnit hu] at this
    exact lt_irrefl 0 this
  have hNu : IsUnit N := (hh.isUnit_or_isUnit hN).resolve_left hM
  rw [hN, leadingCoeff_mul, (minpoly.monic hl₂int).leadingCoeff, one_mul]
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hNu
  rw [leadingCoeff_C]
  exact hr



 
theorem exists_curve_over_base {k κ : Type*} [Field k] [IsAlgClosed k] [Field κ] [Algebra k κ]
    {h : k[X][X]} {l₁ l₂ : κ[X]} (hl₁ : 0 < l₁.natDegree)
    (he : bev ((C : κ →+* κ[X]).comp (algebraMap k κ)) l₁ l₂ h = 0) :
    ∃ m₁ m₂ : k[X], 0 < m₁.natDegree ∧ bev (C : k →+* k[X]) m₁ m₂ h = 0 := by
  classical
  set D : Subalgebra k κ :=
    Algebra.adjoin k ((↑(l₁.coeffs ∪ l₂.coeffs ∪ {l₁.leadingCoeff⁻¹}) : Set κ)) with hD
  have hfg : D.FG := Subalgebra.fg_adjoin_finset _
  haveI : Algebra.FiniteType k D := (Subalgebra.fg_iff_finiteType D).mp hfg
  
  obtain ⟨m, hm⟩ := Ideal.exists_maximal D
  letI : Field (D ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k (D ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  haveI : Module.Finite k (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (D ⧸ m)
  haveI : Algebra.IsAlgebraic k (D ⧸ m) := Algebra.IsAlgebraic.of_finite k _
  let φ : D →ₐ[k] k := (IsAlgClosed.lift (R := k) (S := D ⧸ m) (M := k)).comp (Ideal.Quotient.mkₐ k m)
  
  have hmem : ∀ x ∈ (↑(l₁.coeffs ∪ l₂.coeffs ∪ {l₁.leadingCoeff⁻¹}) : Set κ), x ∈ D :=
    fun x hx => Algebra.subset_adjoin hx
  have hlift : ∀ l : κ[X], (∀ n, l.coeff n ≠ 0 → l.coeff n ∈ D) →
      ∃ L : D[X], L.map (algebraMap D κ) = l := by
    intro l hl
    have : l ∈ Polynomial.lifts (algebraMap D κ) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      by_cases h0 : l.coeff n = 0
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨⟨l.coeff n, hl n h0⟩, rfl⟩
    obtain ⟨L, hL⟩ := this
    exact ⟨L, by simpa using hL⟩
  obtain ⟨L₁, hL₁⟩ := hlift l₁ (fun n hn => hmem _ (by
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe]
    exact Or.inl (Or.inl (coeff_mem_coeffs hn))))
  obtain ⟨L₂, hL₂⟩ := hlift l₂ (fun n hn => hmem _ (by
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe]
    exact Or.inl (Or.inr (coeff_mem_coeffs hn))))
  have hDinj : Function.Injective (algebraMap D κ) := Subtype.val_injective
  have hdegL : L₁.natDegree = l₁.natDegree := by
    rw [← hL₁, natDegree_map_eq_of_injective hDinj]
  
  have hlc : l₁.leadingCoeff ≠ 0 := by
    intro h0; rw [leadingCoeff_eq_zero] at h0; rw [h0] at hl₁; simp at hl₁
  have hinvD : l₁.leadingCoeff⁻¹ ∈ D := hmem _ (by simp)
  have hlcL : algebraMap D κ L₁.leadingCoeff = l₁.leadingCoeff := by
    rw [← hL₁, leadingCoeff_map_of_injective hDinj]
  have hunit : L₁.leadingCoeff * ⟨l₁.leadingCoeff⁻¹, hinvD⟩ = 1 := by
    apply hDinj
    rw [map_mul, hlcL, map_one]
    exact mul_inv_cancel₀ hlc
  have hφlc : φ L₁.leadingCoeff ≠ 0 := by
    intro h0
    have := congrArg φ hunit
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hφlc' : (φ : D →+* k) L₁.leadingCoeff ≠ 0 := hφlc
  refine ⟨L₁.map (φ : D →+* k), L₂.map (φ : D →+* k), ?_, ?_⟩
  · rw [natDegree_map_of_leadingCoeff_ne_zero _ hφlc', hdegL]; exact hl₁
  · 
    have key := bev_map ((C : D →+* D[X]).comp (algebraMap k D)) (mapRingHom (algebraMap D κ)) L₁ L₂ h
    simp only [coe_mapRingHom] at key
    rw [hL₁, hL₂] at key
    have hι : (mapRingHom (algebraMap D κ)).comp ((C : D →+* D[X]).comp (algebraMap k D))
        = (C : κ →+* κ[X]).comp (algebraMap k κ) := by
      refine RingHom.ext fun c => ?_
      simp only [RingHom.comp_apply, coe_mapRingHom, map_C]
      rfl
    rw [hι, he] at key
    have hD0 : bev ((C : D →+* D[X]).comp (algebraMap k D)) L₁ L₂ h = 0 :=
      map_injective _ hDinj (by rw [key, Polynomial.map_zero])
    have key2 := bev_map ((C : D →+* D[X]).comp (algebraMap k D)) (mapRingHom (φ : D →+* k)) L₁ L₂ h
    rw [hD0, map_zero] at key2
    have hι2 : (mapRingHom (φ : D →+* k)).comp ((C : D →+* D[X]).comp (algebraMap k D))
        = (C : k →+* k[X]) := by
      refine RingHom.ext fun c => ?_
      simp only [RingHom.comp_apply, coe_mapRingHom, map_C, AlgHom.coe_toRingHom, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [hι2] at key2
    simp only [coe_mapRingHom] at key2
    exact key2.symm



 
theorem lemmaP {k κ : Type*} [Field k] [IsAlgClosed k] [Field κ] [Algebra k κ] {a : k[X][X]}
    (ha : a ≠ 0) {l₁ l₂ : κ[X]} (hnc : 0 < l₁.natDegree ∨ 0 < l₂.natDegree)
    (he : bev ((C : κ →+* κ[X]).comp (algebraMap k κ)) l₁ l₂ a = 0)
    (htr : Transcendental k (l₁.eval 0)) :
    ∃ p : k[X][X], p.Monic ∧ bev (algebraMap k κ) (l₁.eval 0) (l₂.eval 0) p = 0 := by
  classical
  set ι := (C : κ →+* κ[X]).comp (algebraMap k κ)
  
  have hdvd : a ∣ (UniqueFactorizationMonoid.factors a).prod :=
    (UniqueFactorizationMonoid.factors_prod ha).symm.dvd
  obtain ⟨w, hw⟩ := hdvd
  have hprod : bev ι l₁ l₂ (UniqueFactorizationMonoid.factors a).prod = 0 := by
    rw [hw, map_mul, he, zero_mul]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
  obtain ⟨h, hfac, hh0⟩ := hprod
  have hirr : Irreducible h := UniqueFactorizationMonoid.irreducible_of_factor h hfac
  
  have hl₁ : 0 < l₁.natDegree := by
    by_contra hc
    have hc0 : l₁.natDegree = 0 := by omega
    have hl₂ : 0 < l₂.natDegree := hnc.resolve_left hc
    have hl₁C : l₁ = C (l₁.eval 0) := by
      rw [eq_C_of_natDegree_eq_zero hc0]; simp
    set u := l₁.eval 0
    set h' : κ[X] := h.map (Polynomial.eval₂RingHom (algebraMap k κ) u)
    have hcomp : h'.comp l₂ = 0 := by
      rw [← hh0, hl₁C, bev_apply]
      change (h.map (Polynomial.eval₂RingHom (algebraMap k κ) u)).eval₂ C l₂ = _
      rw [eval₂_map]
      congr 1
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp [ι]
      · simp
    rw [comp_eq_zero_iff] at hcomp
    have hh' : h' = 0 := by
      rcases hcomp with h0 | ⟨-, h0⟩
      · exact h0
      · exfalso
        have := congrArg natDegree h0
        rw [natDegree_C] at this
        omega
    apply hirr.ne_zero
    apply Polynomial.ext
    intro j
    have := congrArg (fun q => q.coeff j) hh'
    simp only [h', coeff_map, coeff_zero] at this
    by_contra hj
    exact htr ⟨h.coeff j, hj, by simpa [Polynomial.aeval_def] using this⟩
  
  obtain ⟨m₁, m₂, hm₁, hm⟩ := exists_curve_over_base hl₁ hh0
  obtain ⟨c, hc⟩ := isUnit_leadingCoeff_of_curve hirr hm₁ hm
  refine ⟨C (↑c⁻¹ : k[X]) * h, ?_, ?_⟩
  · apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [← hc]; simp
  · have h0 : bev (algebraMap k κ) (l₁.eval 0) (l₂.eval 0) h = 0 := by
      have key := bev_map ι (Polynomial.evalRingHom (0 : κ)) l₁ l₂ h
      rw [hh0, map_zero] at key
      have hι : (Polynomial.evalRingHom (0 : κ)).comp ι = algebraMap k κ :=
        RingHom.ext fun c => by simp [ι]
      rw [hι] at key
      simp only [coe_evalRingHom] at key
      exact key.symm
    rw [map_mul, h0, mul_zero]

end RationalFibre.IC
