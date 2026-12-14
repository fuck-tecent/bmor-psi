import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.Razar2
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.PoleExists
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.IC.Theorem
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.IC.Valued
import Mathlib.FieldTheory.Minpoly.Field

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/OnePole/CritValue.lean
-/

open Polynomial RationalFibre.IC

namespace RationalFibre

variable {k : Type*} [Field k]


 
noncomputable def Fk (F : Poly2 k) : baseField F :=
  ⟨(algebraMap (Poly2 k) (FunField k)) F, IntermediateField.mem_adjoin_simple_self k ((algebraMap (Poly2 k) (FunField k)) F)⟩

 
noncomputable def liftP (F : Poly2 k) (g : (baseField F)[X]) (p : k[X][X]) : (baseField F)[X] :=
  bev (algebraMap k (baseField F)[X]) (Polynomial.C (Fk F)) g p

lemma aeval_liftP {F : Poly2 k} (g : (baseField F)[X]) (p : k[X][X]) {Ω : Type*} [CommRing Ω]
    [Algebra (baseField F) Ω] (z : Ω) :
    aeval z (liftP F g p) = bev ((algebraMap (baseField F) Ω).comp (algebraMap k (baseField F)))
      (algebraMap (baseField F) Ω (Fk F)) (aeval z g) p := by
  have h1 : (aeval z : (baseField F)[X] →ₐ[baseField F] Ω).toRingHom.comp
      (algebraMap k (baseField F)[X]) = (algebraMap (baseField F) Ω).comp (algebraMap k (baseField F)) := by
    ext c
    change aeval z (Polynomial.C (algebraMap k (baseField F) c)) = _
    exact aeval_C z _
  have h2 := bev_map (algebraMap k (baseField F)[X])
    (aeval z : (baseField F)[X] →ₐ[baseField F] Ω).toRingHom (Polynomial.C (Fk F)) g p
  rw [h1] at h2
  rw [liftP]
  refine h2.trans ?_
  congr 2
  all_goals first | rfl | exact aeval_C _ _

variable [IsAlgClosed k] [CharZero k]

 
theorem crit_value_root {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k}
    (htop : IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, t} = ⊤) {g : (baseField F)[X]} (hg : aeval t g = (algebraMap (Poly2 k) (FunField k)) G)
    {Ω : Type*} [Field Ω] [Algebra (baseField F) Ω] {θ : Ω} (hθa : IsAlgebraic (baseField F) θ)
    (hθ : aeval θ (derivative g) = 0) :
    ∃ p : k[X][X], p.Monic ∧ aeval θ (liftP F g p) = 0 := by
  classical
  have hind := algebraicIndependent_of_isKeller hK
  have hGtr : Transcendental (baseField F) ((algebraMap (Poly2 k) (FunField k)) G) :=
    transcendental_baseField_of_algebraicIndependent hind
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  have htop' := adjoin_generator_eq_top htop
  have htr : Transcendental (baseField F) t := transcendental_generator htop' hGtr
  have ht0 : t ≠ 0 := by rintro rfl; exact htr isAlgebraic_zero
  have hg' : (algebraMap (Poly2 k) (FunField k)) G = aeval t g := hg.symm
  have hgdeg : 1 ≤ g.natDegree := by
    by_contra hlt
    have h0 : g.natDegree = 0 := by omega
    have e := hg'
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at e
    rw [e] at hGtr
    exact hGtr (isAlgebraic_algebraMap _)
  obtain ⟨a, N, hN, htN⟩ := AS_generator ht0 hg' hgdeg
  have hNι := aeval_ne_zero_of_transcendental hFtr hN
  set h := (algebraMap (Poly2 k) (FunField k)) (jac F a) / (algebraMap (Poly2 k) (FunField k)) (aeval F N) with hdef
  have hh : h * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) (jac F a) := div_mul_cancel₀ _ hNι
  have hJ := jac_eq_derivative_mul hFtr hN htN hh hg'
  have hinj : Function.Injective (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) :=
    (transcendental_iff_injective).1 htr
  
  set μ := minpoly (baseField F) θ with hμ
  have hμirr : Irreducible μ := minpoly.irreducible hθa.isIntegral
  have hμdvd : μ ∣ derivative g := minpoly.dvd _ _ hθ
  
  let A : Subring (FunField k) := (Algebra.adjoin (baseField F) {t}).toSubring
  have hA : ∀ q : (baseField F)[X], aeval t q ∈ A := fun q => by
    show aeval t q ∈ Algebra.adjoin (baseField F) {t}
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨q, rfl⟩
  let I : Ideal A := Ideal.span {⟨aeval t μ, hA μ⟩}
  have hI : I ≠ ⊤ := by
    intro htopI
    rw [Ideal.span_singleton_eq_top] at htopI
    obtain ⟨⟨w, hw⟩, hwu⟩ := isUnit_iff_exists_inv.1 htopI
    have hw' : w ∈ Algebra.adjoin (baseField F) {t} := hw
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw'
    obtain ⟨q, hq⟩ := hw'
    have h1 : (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) (μ * q) = 1 := by
      have hq' : (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) q = w := hq
      rw [map_mul, hq']
      exact congrArg Subtype.val hwu
    exact hμirr.not_isUnit (IsUnit.of_mul_eq_one _ (hinj (h1.trans (map_one _).symm)))
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hVt : ∀ q : (baseField F)[X], aeval t q ∈ V := fun q => hAV (hA q)
  have hKV : ∀ z ∈ baseField F, z ∈ V := fun z hz => by
    have := hVt (Polynomial.C ⟨z, hz⟩); rwa [aeval_C] at this
  have hGV : (algebraMap (Poly2 k) (FunField k)) G ∈ V := hg ▸ hVt g
  have hμV : V.valuation (aeval t μ) < 1 := by
    have h' : aeval t μ ∈ V.nonunits := hIV ⟨⟨aeval t μ, hA μ⟩, Ideal.subset_span rfl, rfl⟩
    rwa [ValuationSubring.mem_nonunits_iff] at h'
  
  have hNK : (algebraMap (Poly2 k) (FunField k)) (aeval F N) ∈ baseField F := by
    have e : (algebraMap (Poly2 k) (FunField k)) (aeval F N) = algebraMap (baseField F) (FunField k) (aeval (Fk F) N) := by
      rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply]; rfl
    rw [e]; exact SetLike.coe_mem _
  have hNP : NonPlane V := by
    intro hall
    obtain ⟨w, hw⟩ := hμdvd
    obtain ⟨j, hj0, hj⟩ := (isKeller_iff F G).1 hK
    have hNinv : ((algebraMap (Poly2 k) (FunField k)) (aeval F N))⁻¹ ∈ V := hKV _ (inv_mem hNK)
    have e : (algebraMap (Poly2 k) (FunField k)) (jac F G) = aeval t μ * (aeval t w * ((algebraMap (Poly2 k) (FunField k)) (jac F a) * ((algebraMap (Poly2 k) (FunField k)) (aeval F N))⁻¹)) := by
      rw [hJ, hdef, hw, map_mul, div_eq_mul_inv]; ring
    have hlt : V.valuation ((algebraMap (Poly2 k) (FunField k)) (jac F G)) < 1 := by
      rw [e, Valuation.map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) hμV
      rw [V.valuation_le_one_iff]
      exact mul_mem (hVt w) (mul_mem (hall _) hNinv)
    have hc : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.C j) = algebraMap k (FunField k) j := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [hj, hc] at hlt
    have hk : ∀ c : k, algebraMap k (FunField k) c ∈ V := fun c =>
      hKV _ (IntermediateField.algebraMap_mem _ c)
    have h1 := valuation_eq_one_of_mul_eq_one V ((V.valuation_le_one_iff _).2 (hk j))
      ((V.valuation_le_one_iff _).2 (hk j⁻¹)) (by rw [← map_mul, mul_inv_cancel₀ hj0, map_one])
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  
  obtain ⟨p, hpm, hpv⟩ := inputIC_of_isKeller hK V hKV hGV hNP
  refine ⟨p, hpm, ?_⟩
  by_contra hne
  have hndvd : ¬ μ ∣ liftP F g p := by
    rintro ⟨q, hq⟩
    apply hne
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  obtain ⟨u, w, huw⟩ := (hμirr.coprime_iff_not_dvd).2 hndvd
  have hb : aeval t (liftP F g p) = bev (algebraMap k (FunField k)) ((algebraMap (Poly2 k) (FunField k)) F) ((algebraMap (Poly2 k) (FunField k)) G) p := by
    rw [aeval_liftP, ← IsScalarTower.algebraMap_eq, hg]; rfl
  have e : aeval t u * aeval t μ + aeval t w * aeval t (liftP F g p) = 1 := by
    have := congrArg (aeval t) huw
    simpa only [map_add, map_mul, map_one] using this
  have h1 : V.valuation (aeval t u * aeval t μ + aeval t w * aeval t (liftP F g p)) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hVt u))) hμV
    · rw [Valuation.map_mul, hb]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hVt w))) hpv
  rw [e, map_one] at h1
  exact lt_irrefl _ h1

 
theorem crit_value_mem {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k}
    (htop : IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, t} = ⊤) {g : (baseField F)[X]} (hg : aeval t g = (algebraMap (Poly2 k) (FunField k)) G)
    {Ω : Type*} [Field Ω] [Algebra (baseField F) Ω] (𝒪 : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap (baseField F) Ω (algebraMap k (baseField F) c) ∈ 𝒪)
    (hF𝒪 : algebraMap (baseField F) Ω (Fk F) ∈ 𝒪) {θ : Ω} (hθa : IsAlgebraic (baseField F) θ)
    (hθ : aeval θ (derivative g) = 0) : aeval θ g ∈ 𝒪 := by
  classical
  obtain ⟨p, hpm, hroot⟩ := crit_value_root hK htop hg hθa hθ
  rw [aeval_liftP] at hroot
  set φ := (algebraMap (baseField F) Ω).comp (algebraMap k (baseField F)) with hφ
  set a := algebraMap (baseField F) Ω (Fk F)
  set z := aeval θ g
  set q : Ω[X] := p.map (eval₂RingHom φ a) with hq
  have hqroot : q.eval z = 0 := by rw [hq, eval_map, ← bev_apply]; exact hroot
  have hmem : ∀ r : k[X], eval₂ φ a r ∈ 𝒪 := fun r => by
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hk _) (pow_mem hF𝒪 _)
  have hcoef : ∀ j, 𝒪.valuation (q.coeff j) ≤ 1 := fun j => by
    rw [hq, coeff_map, 𝒪.valuation_le_one_iff]; exact hmem _
  by_contra hz
  have hv : 1 < 𝒪.valuation z := by rw [← not_le, 𝒪.valuation_le_one_iff]; exact hz
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [eq_one_of_monic_natDegree_zero hpm h0, map_one] at hroot
    exact one_ne_zero hroot
  have hqdeg : q.natDegree ≤ p.natDegree := natDegree_map_le
  have hlt := coeff_lt_one_of_root 𝒪 (p := q) (n := p.natDegree) hpos hqdeg hcoef hv hqroot
  rw [hq, coeff_map, hpm.coeff_natDegree, map_one, map_one] at hlt
  exact lt_irrefl _ hlt

end RationalFibre
