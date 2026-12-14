import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.OnePole.CritValue

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/C/CVLaurent.lean
-/

open Polynomial RationalFibre.IC

namespace RationalFibre

variable {k : Type*} [Field k]



 
noncomputable def liftPL (F : Poly2 k) (n : ℕ) (p : (baseField F)[X]) (P : k[X][X]) :
    (baseField F)[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    C ((P.coeff i).eval₂ (algebraMap k (baseField F)) (Fk F)) * p ^ i * X ^ (n * (P.natDegree - i))

lemma aeval_liftPL {F : Poly2 k} (n : ℕ) (p : (baseField F)[X]) (P : k[X][X]) {L : Type*} [Field L]
    [Algebra (baseField F) L] {s : L} (hs : s ≠ 0) :
    aeval s (liftPL F n p P) = s ^ (n * P.natDegree) *
      bev ((algebraMap (baseField F) L).comp (algebraMap k (baseField F)))
        (algebraMap (baseField F) L (Fk F)) (aeval s p / s ^ n) P := by
  rw [bev_apply, eval₂_eq_sum_range, Finset.mul_sum, liftPL, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hie : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_mul, aeval_C, map_pow, map_pow, aeval_X, coe_eval₂RingHom, Polynomial.hom_eval₂]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hie
  rw [hd, Nat.add_sub_cancel_left, mul_add, pow_add, pow_mul, pow_mul, div_pow]
  have hsn : s ^ n ≠ 0 := pow_ne_zero _ hs
  field_simp

variable [IsAlgClosed k] [CharZero k]

 
theorem crit_value_root_laurent {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k}
    (htr : Transcendental (baseField F) t) {n : ℕ} {p : (baseField F)[X]}
    (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p) {H : Poly2 k}
    (hJ : (algebraMap (Poly2 k) (FunField k)) (jac F G) * t ^ n = (algebraMap (Poly2 k) (FunField k)) H * aeval t (X * derivative p - C (n : baseField F) * p))
    {Ω : Type*} [Field Ω] [Algebra (baseField F) Ω] {θ : Ω} (hθa : IsAlgebraic (baseField F) θ)
    (hθ0 : θ ≠ 0) (hθ : aeval θ (X * derivative p - C (n : baseField F) * p) = 0) :
    ∃ P : k[X][X], P.Monic ∧ aeval θ (liftPL F n p P) = 0 := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; exact htr isAlgebraic_zero
  have hinj : Function.Injective (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) :=
    (transcendental_iff_injective).1 htr
  
  set μ := minpoly (baseField F) θ with hμ
  have hμirr : Irreducible μ := minpoly.irreducible hθa.isIntegral
  have hμdvd : μ ∣ X * derivative p - C (n : baseField F) * p := minpoly.dvd _ _ hθ
  
  let A : Subring (FunField k) := (Algebra.adjoin (baseField F) {t, t⁻¹}).toSubring
  have hA : ∀ q : (baseField F)[X], aeval t q ∈ A := fun q => by
    show aeval t q ∈ Algebra.adjoin (baseField F) {t, t⁻¹}
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (aeval_mem_adjoin_singleton _ _)
  have hAi : t⁻¹ ∈ A := by
    show t⁻¹ ∈ Algebra.adjoin (baseField F) {t, t⁻¹}
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  
  have hL : ∀ w ∈ Algebra.adjoin (baseField F) {t, t⁻¹},
      ∃ (j : ℕ) (r : (baseField F)[X]), w * t ^ j = aeval t r := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨0, X, by simp⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨1, 1, by rw [pow_one, map_one, inv_mul_cancel₀ ht0]⟩
    | algebraMap c => exact ⟨0, C c, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨i, r, hr⟩ := hx
      obtain ⟨j, s, hs⟩ := hy
      refine ⟨i + j, r * X ^ j + s * X ^ i, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_X, ← hr, ← hs]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨i, r, hr⟩ := hx
      obtain ⟨j, s, hs⟩ := hy
      refine ⟨i + j, r * s, ?_⟩
      rw [map_mul, ← hr, ← hs]
      ring
  
  let I : Ideal A := Ideal.span {⟨aeval t μ, hA μ⟩}
  have hI : I ≠ ⊤ := by
    intro htopI
    rw [Ideal.span_singleton_eq_top] at htopI
    obtain ⟨⟨w, hw⟩, hwu⟩ := isUnit_iff_exists_inv.1 htopI
    have hw1 : aeval t μ * w = 1 := congrArg Subtype.val hwu
    obtain ⟨j, r, hr⟩ := hL w hw
    have h1 : (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) (μ * r) =
        (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) (X ^ j) := by
      rw [map_mul, map_pow, aeval_X, ← hr, ← mul_assoc, hw1, one_mul]
    obtain ⟨c, hc⟩ : μ ∣ X ^ j := ⟨r, (hinj h1).symm⟩
    have h2 := congrArg (aeval θ) hc
    rw [map_pow, aeval_X, map_mul, minpoly.aeval, zero_mul] at h2
    exact hθ0 (eq_zero_of_pow_eq_zero h2)
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hVt : ∀ q : (baseField F)[X], aeval t q ∈ V := fun q => hAV (hA q)
  have htV : t ∈ V := by simpa using hVt X
  have htiV : t⁻¹ ∈ V := hAV hAi
  have hKV : ∀ z ∈ baseField F, z ∈ V := fun z hz => by
    have := hVt (Polynomial.C ⟨z, hz⟩); rwa [aeval_C] at this
  have hGd : aeval t p / t ^ n = (algebraMap (Poly2 k) (FunField k)) G := by
    rw [← hG, mul_div_cancel_right₀ _ (pow_ne_zero _ ht0)]
  have hGV : (algebraMap (Poly2 k) (FunField k)) G ∈ V := by
    rw [← hGd, div_eq_mul_inv, ← inv_pow]
    exact mul_mem (hVt p) (pow_mem htiV n)
  have hμV : V.valuation (aeval t μ) < 1 := by
    have h' : aeval t μ ∈ V.nonunits := hIV ⟨⟨aeval t μ, hA μ⟩, Ideal.subset_span rfl, rfl⟩
    rwa [ValuationSubring.mem_nonunits_iff] at h'
  
  have hNP : NonPlane V := by
    intro hall
    obtain ⟨w, hw⟩ := hμdvd
    obtain ⟨j, hj0, hj⟩ := (isKeller_iff F G).1 hK
    have e : (algebraMap (Poly2 k) (FunField k)) (jac F G) = aeval t μ * (aeval t w * ((algebraMap (Poly2 k) (FunField k)) H * t⁻¹ ^ n)) := by
      have e0 : (algebraMap (Poly2 k) (FunField k)) (jac F G) = (algebraMap (Poly2 k) (FunField k)) (jac F G) * t ^ n * t⁻¹ ^ n := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, mul_one]
      rw [e0, hJ, hw, map_mul]; ring
    have hlt : V.valuation ((algebraMap (Poly2 k) (FunField k)) (jac F G)) < 1 := by
      rw [e, Valuation.map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) hμV
      rw [V.valuation_le_one_iff]
      exact mul_mem (hVt w) (mul_mem (hall _) (pow_mem htiV _))
    have hc : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.C j) = algebraMap k (FunField k) j := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [hj, hc] at hlt
    have hk : ∀ c : k, algebraMap k (FunField k) c ∈ V := fun c =>
      hKV _ (IntermediateField.algebraMap_mem _ c)
    have h1 := valuation_eq_one_of_mul_eq_one V ((V.valuation_le_one_iff _).2 (hk j))
      ((V.valuation_le_one_iff _).2 (hk j⁻¹)) (by rw [← map_mul, mul_inv_cancel₀ hj0, map_one])
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  
  obtain ⟨P, hPm, hPv⟩ := inputIC_of_isKeller hK V hKV hGV hNP
  refine ⟨P, hPm, ?_⟩
  have hb : aeval t (liftPL F n p P) =
      t ^ (n * P.natDegree) * bev (algebraMap k (FunField k)) ((algebraMap (Poly2 k) (FunField k)) F) ((algebraMap (Poly2 k) (FunField k)) G) P := by
    rw [aeval_liftPL n p P ht0, ← IsScalarTower.algebraMap_eq, hGd]; rfl
  by_contra hne
  have hndvd : ¬ μ ∣ liftPL F n p P := by
    rintro ⟨q, hq⟩
    apply hne
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  have h1 := valuation_aeval_eq_one V hKV htV hμirr hμV hndvd
  rw [hb, Valuation.map_mul] at h1
  have h2 : V.valuation (t ^ (n * P.natDegree)) ≤ 1 := (V.valuation_le_one_iff _).2 (pow_mem htV _)
  exact absurd h1 (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left' h2) hPv))


 
theorem crit_value_mem_laurent {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k}
    (htr : Transcendental (baseField F) t) {n : ℕ} {p : (baseField F)[X]}
    (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p) {H : Poly2 k}
    (hJ : (algebraMap (Poly2 k) (FunField k)) (jac F G) * t ^ n = (algebraMap (Poly2 k) (FunField k)) H * aeval t (X * derivative p - C (n : baseField F) * p))
    {Ω : Type*} [Field Ω] [Algebra (baseField F) Ω] (𝒪 : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap (baseField F) Ω (algebraMap k (baseField F) c) ∈ 𝒪)
    (hF𝒪 : algebraMap (baseField F) Ω (Fk F) ∈ 𝒪) {θ : Ω} (hθa : IsAlgebraic (baseField F) θ)
    (hθ0 : θ ≠ 0) (hθ : aeval θ (X * derivative p - C (n : baseField F) * p) = 0) :
    aeval θ p / θ ^ n ∈ 𝒪 := by
  classical
  obtain ⟨P, hpm, hroot⟩ := crit_value_root_laurent hK htr hG hJ hθa hθ0 hθ
  rw [aeval_liftPL n p P hθ0, mul_eq_zero] at hroot
  have hroot' := hroot.resolve_left (pow_ne_zero _ hθ0)
  set φ := (algebraMap (baseField F) Ω).comp (algebraMap k (baseField F)) with hφ
  set a := algebraMap (baseField F) Ω (Fk F)
  set z := aeval θ p / θ ^ n
  set q : Ω[X] := P.map (eval₂RingHom φ a) with hq
  have hqroot : q.eval z = 0 := by rw [hq, eval_map, ← bev_apply]; exact hroot'
  have hmem : ∀ r : k[X], eval₂ φ a r ∈ 𝒪 := fun r => by
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hk _) (pow_mem hF𝒪 _)
  have hcoef : ∀ j, 𝒪.valuation (q.coeff j) ≤ 1 := fun j => by
    rw [hq, coeff_map, 𝒪.valuation_le_one_iff]; exact hmem _
  by_contra hz
  have hv : 1 < 𝒪.valuation z := by rw [← not_le, 𝒪.valuation_le_one_iff]; exact hz
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · rw [eq_one_of_monic_natDegree_zero hpm h0, map_one] at hroot'
    exact one_ne_zero hroot'
  have hqdeg : q.natDegree ≤ P.natDegree := natDegree_map_le
  have hlt := coeff_lt_one_of_root 𝒪 (p := q) (n := P.natDegree) hpos hqdeg hcoef hv hqroot
  rw [hq, coeff_map, hpm.coeff_natDegree, map_one, map_one] at hlt
  exact lt_irrefl _ hlt

end RationalFibre
