import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.Razar1
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.IC.Poly
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/B/Razar2.lean
-/

open Polynomial RationalFibre.IC

namespace RationalFibre

variable {k : Type*} [Field k]


 

 
def RepJ (F : Poly2 k) (t h : FunField k) (Q : (baseField F)[X]) : Prop :=
  ∃ (c : Poly2 k) (m : k[X]), m ≠ 0 ∧ aeval t Q * (algebraMap (Poly2 k) (FunField k)) (aeval F m) = (algebraMap (Poly2 k) (FunField k)) c ∧
    (algebraMap (Poly2 k) (FunField k)) (jac F c) = aeval t (derivative Q) * h * (algebraMap (Poly2 k) (FunField k)) (aeval F m)

variable [CharZero k]

lemma RepJ_mul_X {F : Poly2 k} {t h : FunField k} {a : Poly2 k} {N : k[X]} (hN : N ≠ 0)
    (htN : t * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) a) (hh : h * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) (jac F a))
    {Q : (baseField F)[X]} (hQ : RepJ F t h Q) : RepJ F t h (Q * X) := by
  obtain ⟨c, m, hm, hc, hj⟩ := hQ
  refine ⟨c * a, m * N, mul_ne_zero hm hN, ?_, ?_⟩
  · simp only [map_mul, aeval_X]
    rw [← hc, ← htN]; ring
  · rw [jac_mul_right]
    simp only [map_add, map_mul, derivative_mul, derivative_X, mul_one, aeval_X]
    rw [hj, ← hh, ← htN, ← hc]; ring

lemma exists_repJ {F : Poly2 k} (hF : Transcendental k F) {t h : FunField k} {a : Poly2 k}
    {N : k[X]} (hN : N ≠ 0) (htN : t * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) a)
    (hh : h * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) (jac F a)) (Q : (baseField F)[X]) : RepJ F t h Q := by
  induction Q using Polynomial.induction_on with
  | C κ =>
    obtain ⟨u, v, hκ⟩ := mem_baseField_iff.1 κ.2
    have hκ' : algebraMap (baseField F) (FunField k) κ = (algebraMap (Poly2 k) (FunField k)) (aeval F u) / (algebraMap (Poly2 k) (FunField k)) (aeval F v) := hκ
    by_cases hv : v = 0
    · refine ⟨0, 1, one_ne_zero, ?_, ?_⟩
      · rw [aeval_C, hκ', hv]; simp
      · simp [jac]
    · refine ⟨aeval F u, v, hv, ?_, ?_⟩
      · rw [aeval_C, hκ', div_mul_cancel₀ _ (aeval_ne_zero_of_transcendental hF hv)]
      · rw [jac_aeval_poly_self, derivative_C]; simp
  | add Q₁ Q₂ h₁ h₂ =>
    obtain ⟨c₁, m₁, hm₁, hc₁, hj₁⟩ := h₁
    obtain ⟨c₂, m₂, hm₂, hc₂, hj₂⟩ := h₂
    refine ⟨c₁ * aeval F m₂ + c₂ * aeval F m₁, m₁ * m₂, mul_ne_zero hm₁ hm₂, ?_, ?_⟩
    · simp only [map_add, map_mul]
      rw [← hc₁, ← hc₂]; ring
    · rw [jac_add_right, jac_mul_right, jac_mul_right, jac_aeval_poly_self, jac_aeval_poly_self]
      simp only [mul_zero, add_zero, map_add, map_mul, derivative_add]
      rw [hj₁, hj₂]; ring
  | monomial n κ ih =>
    rw [pow_succ, ← mul_assoc]
    exact RepJ_mul_X hN htN hh ih

 
theorem jac_eq_derivative_mul {F G : Poly2 k} (hF : Transcendental k F) {t h : FunField k}
    {a : Poly2 k} {N : k[X]} (hN : N ≠ 0) (htN : t * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) a)
    (hh : h * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) (jac F a)) {P : (baseField F)[X]} (hP : (algebraMap (Poly2 k) (FunField k)) G = aeval t P) :
    (algebraMap (Poly2 k) (FunField k)) (jac F G) = aeval t (derivative P) * h := by
  obtain ⟨c, m, hm, hc, hj⟩ := exists_repJ hF hN htN hh P
  have hc' : c = G * aeval F m :=
    IsFractionRing.injective (Poly2 k) (FunField k) (by rw [map_mul, ← hc, hP])
  rw [hc', jac_mul_right, jac_aeval_poly_self, mul_zero, add_zero, map_mul] at hj
  exact mul_right_cancel₀ (aeval_ne_zero_of_transcendental hF hm) hj

 

lemma bev_C' (F G : Poly2 k) (p : k[X]) : bev MvPolynomial.C F G (Polynomial.C p) = aeval F p := by
  rw [bev_apply, eval₂_C, coe_eval₂RingHom, aeval_def, MvPolynomial.algebraMap_eq]

lemma bev_X' (F G : Poly2 k) : bev MvPolynomial.C F G X = G := by
  rw [bev_apply, eval₂_X]

lemma bev_mul_X' (F G : Poly2 k) (B : k[X][X]) :
    bev MvPolynomial.C F G (B * X) = bev MvPolynomial.C F G B * G := by
  rw [map_mul, bev_X']

lemma bev_mem_range (F G : Poly2 k) (B : k[X][X]) :
    bev MvPolynomial.C F G B ∈ (polyMap F G).range := by
  refine ⟨bev MvPolynomial.C (MvPolynomial.X 0) (MvPolynomial.X 1) B, ?_⟩
  have h := bev_map (MvPolynomial.C) (polyMap F G).toRingHom (MvPolynomial.X 0) (MvPolynomial.X 1) B
  have hc : (polyMap F G).toRingHom.comp (MvPolynomial.C : k →+* Poly2 k) = MvPolynomial.C := by
    ext r; simp [polyMap]
  rw [hc] at h
  simpa using h

lemma sub_C_dvd_bev (F G : Poly2 k) (c : k) (B : k[X][X]) :
    F - MvPolynomial.C c ∣ bev MvPolynomial.C F G B - aeval G (B.map (evalRingHom c)) := by
  induction B using Polynomial.induction_on with
  | C p =>
    rw [bev_C', Polynomial.map_C, aeval_C, MvPolynomial.algebraMap_eq, coe_evalRingHom]
    have := map_dvd (aeval F) (X_sub_C_dvd_sub_C_eval (a := c) (p := p))
    rw [aeval_X_sub_C] at this
    rwa [map_sub, aeval_C, MvPolynomial.algebraMap_eq] at this
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n p ih =>
    have e1 : bev MvPolynomial.C F G (Polynomial.C p * X ^ (n + 1)) =
        bev MvPolynomial.C F G (Polynomial.C p * X ^ n) * G := by
      rw [pow_succ, ← mul_assoc, bev_mul_X']
    have e2 : aeval G ((Polynomial.C p * X ^ (n + 1)).map (evalRingHom c)) =
        aeval G ((Polynomial.C p * X ^ n).map (evalRingHom c)) * G := by
      rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X, map_mul (aeval G), aeval_X]
    rw [e1, e2, ← sub_mul]
    exact dvd_mul_of_dvd_left ih _

variable [IsAlgClosed k]

 
theorem mem_range_of_mul_eq_bev {F G : Poly2 k} (hK : IsKeller F G)
    (hirr : ∀ c : k, Irreducible (F - MvPolynomial.C c)) :
    ∀ (n : ℕ) (d : k[X]), d.natDegree = n → d ≠ 0 → ∀ (Z : Poly2 k) (B : k[X][X]),
      aeval F d * Z = bev MvPolynomial.C F G B → Z ∈ (polyMap F G).range := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hn hd Z B hZ
    by_cases h0 : d.natDegree = 0
    · have hd0 : d.coeff 0 ≠ 0 := by
        intro h; apply hd; rw [eq_C_of_natDegree_eq_zero h0, h, C_0]
      rw [eq_C_of_natDegree_eq_zero h0, aeval_C, MvPolynomial.algebraMap_eq] at hZ
      have e : Z = bev MvPolynomial.C F G (Polynomial.C (Polynomial.C (d.coeff 0)⁻¹) * B) := by
        rw [map_mul, bev_C', aeval_C, MvPolynomial.algebraMap_eq, ← hZ, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hd0, map_one, one_mul]
      rw [e]
      exact bev_mem_range F G _
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root d (by
        rw [degree_eq_natDegree hd]; exact_mod_cast h0)
      have hsplit : d = (X - C c) * (d /ₘ (X - C c)) := (mul_divByMonic_eq_iff_isRoot.mpr hc).symm
      have hd' : d /ₘ (X - C c) ≠ 0 := by
        intro h; rw [h, mul_zero] at hsplit; exact hd hsplit
      have hdeg : (d /ₘ (X - C c)).natDegree < n := by
        rw [← hn, natDegree_divByMonic _ (monic_X_sub_C c), natDegree_X_sub_C]; omega
      have hprime : Prime (F - MvPolynomial.C c) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.1 (hirr c)
      have hdvd : F - MvPolynomial.C c ∣ bev MvPolynomial.C F G B := by
        rw [← hZ, hsplit, map_mul, aeval_X_sub_C, mul_assoc]
        exact dvd_mul_right _ _
      have hbar : B.map (evalRingHom c) = 0 := by
        by_contra hne
        have h2 : F - MvPolynomial.C c ∣ aeval G (B.map (evalRingHom c)) := by
          have := dvd_sub hdvd (sub_C_dvd_bev F G c B)
          rwa [sub_sub_cancel] at this
        obtain ⟨c', hc'⟩ := exists_dvd_sub_of_dvd_aeval' hprime hne h2
        exact (hirr c).not_isUnit (isUnit_of_dvd_sub_of_isKeller hK (dvd_refl _) hc')
      have hBdvd : Polynomial.C (X - C c) ∣ B := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro i
        rw [dvd_iff_isRoot]
        have := congrArg (fun p => p.coeff i) hbar
        simpa [coeff_map] using this
      obtain ⟨B', rfl⟩ := hBdvd
      rw [map_mul, bev_C', aeval_X_sub_C, hsplit, map_mul, aeval_X_sub_C, mul_assoc] at hZ
      exact ih _ hdeg _ rfl hd' Z B' (mul_left_cancel₀ hprime.ne_zero hZ)

 
lemma exists_clear_denominators {F G : Poly2 k} (hF : Transcendental k F) (g : (baseField F)[X]) :
    ∃ (d : k[X]) (B : k[X][X]), d ≠ 0 ∧
      (algebraMap (Poly2 k) (FunField k)) (aeval F d) * aeval ((algebraMap (Poly2 k) (FunField k)) G) g = (algebraMap (Poly2 k) (FunField k)) (bev MvPolynomial.C F G B) := by
  induction g using Polynomial.induction_on with
  | C κ =>
    obtain ⟨u, v, hκ⟩ := mem_baseField_iff.1 κ.2
    have hκ' : algebraMap (baseField F) (FunField k) κ = (algebraMap (Poly2 k) (FunField k)) (aeval F u) / (algebraMap (Poly2 k) (FunField k)) (aeval F v) := hκ
    by_cases hv : v = 0
    · refine ⟨1, 0, one_ne_zero, ?_⟩
      rw [aeval_C, hκ', hv]; simp
    · refine ⟨v, Polynomial.C u, hv, ?_⟩
      rw [aeval_C, hκ', bev_C', mul_div_cancel₀ _ (aeval_ne_zero_of_transcendental hF hv)]
  | add p q hp hq =>
    obtain ⟨d₁, B₁, hd₁, h₁⟩ := hp
    obtain ⟨d₂, B₂, hd₂, h₂⟩ := hq
    refine ⟨d₁ * d₂, Polynomial.C d₂ * B₁ + Polynomial.C d₁ * B₂, mul_ne_zero hd₁ hd₂, ?_⟩
    simp only [map_add, map_mul, bev_C']
    rw [← h₁, ← h₂]; ring
  | monomial n κ ih =>
    obtain ⟨d, B, hd, h⟩ := ih
    refine ⟨d, B * X, hd, ?_⟩
    have e : aeval ((algebraMap (Poly2 k) (FunField k)) G) (Polynomial.C κ * X ^ (n + 1)) =
        aeval ((algebraMap (Poly2 k) (FunField k)) G) (Polynomial.C κ * X ^ n) * (algebraMap (Poly2 k) (FunField k)) G := by
      rw [pow_succ, ← mul_assoc, map_mul (aeval ((algebraMap (Poly2 k) (FunField k)) G)), aeval_X]
    rw [e, bev_mul_X', map_mul (algebraMap (Poly2 k) (FunField k)), ← h]
    ring

 



 
theorem isAut_of_generator_of_irreducible {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k}
    (htop : IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, t} = ⊤) {P : (baseField F)[X]} (hP : (algebraMap (Poly2 k) (FunField k)) G = aeval t P)
    (hirr : ∀ c : k, Irreducible (F - MvPolynomial.C c)) : IsAut F G := by
  classical
  have hind := algebraicIndependent_of_isKeller hK
  have hGtr : Transcendental (baseField F) ((algebraMap (Poly2 k) (FunField k)) G) := transcendental_baseField_of_algebraicIndependent hind
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  have htop' := adjoin_generator_eq_top htop
  have htr : Transcendental (baseField F) t := transcendental_generator htop' hGtr
  have ht0 : t ≠ 0 := by rintro rfl; exact htr isAlgebraic_zero
  have hP0 : P ≠ 0 := by
    rintro rfl; rw [map_zero] at hP; rw [hP] at hGtr; exact hGtr isAlgebraic_zero
  have hPdeg : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hP
    rw [hP] at hGtr
    exact hGtr (isAlgebraic_algebraMap _)
  
  obtain ⟨a, N, hN, htN⟩ := AS_generator ht0 hP hPdeg
  have hNι := aeval_ne_zero_of_transcendental hFtr hN
  set h := (algebraMap (Poly2 k) (FunField k)) (jac F a) / (algebraMap (Poly2 k) (FunField k)) (aeval F N) with hdef
  have hh : h * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) (jac F a) := div_mul_cancel₀ _ hNι
  have htAS : AS F t := ⟨a, N, hN, htN⟩
  
  have hJ := jac_eq_derivative_mul hFtr hN htN hh hP
  obtain ⟨H, hH⟩ := mem_polys_of_AS hFtr hirr htop' htr htAS ⟨jac F a, N, hN, hh⟩
  obtain ⟨j, hj0, hj⟩ := (isKeller_iff F G).1 hK
  have hinj : Function.Injective (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) :=
    (transcendental_iff_injective).1 htr
  have hPle : P.natDegree ≤ 1 := by
    have e : aeval t (derivative P * H) = aeval t (Polynomial.C (algebraMap k (baseField F) j)) := by
      rw [map_mul, ← hH, ← hJ, hj, aeval_C, ← IsScalarTower.algebraMap_apply,
        ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    have hu : IsUnit (derivative P * H) := by
      rw [hinj e]
      exact isUnit_C.2 (isUnit_iff_ne_zero.2 ((RationalFibre.hom_apply_ne_zero _).2 hj0))
    have := natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_left hu)
    rw [natDegree_derivative] at this
    omega
  have hP1 : P.natDegree = 1 := le_antisymm hPle hPdeg
  have hp1 : P.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hP0
    rwa [leadingCoeff, hP1] at this
  have hG' : (algebraMap (Poly2 k) (FunField k)) G = algebraMap (baseField F) (FunField k) (P.coeff 1) * t +
      algebraMap (baseField F) (FunField k) (P.coeff 0) := by
    rw [hP]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hPle]
    simp only [map_add, map_mul, aeval_C, aeval_X]
  have hL : aeval ((algebraMap (Poly2 k) (FunField k)) G) (Polynomial.C (P.coeff 1)⁻¹ * (X - Polynomial.C (P.coeff 0))) = t := by
    simp only [map_mul, map_sub, aeval_C, aeval_X, map_inv₀]
    rw [hG', add_sub_cancel_right, ← mul_assoc,
      inv_mul_cancel₀ ((RationalFibre.hom_apply_ne_zero _).2 hp1), one_mul]
  
  have hrange : ∀ Z : Poly2 k, Z ∈ (polyMap F G).range := by
    intro Z
    obtain ⟨f, hf⟩ := mem_polys_of_AS hFtr hirr htop' htr htAS (AS_poly hFtr Z)
    rw [← hL, ← aeval_comp] at hf
    obtain ⟨d, B, hd, hdB⟩ := exists_clear_denominators (G := G) hFtr
      (f.comp (Polynomial.C (P.coeff 1)⁻¹ * (X - Polynomial.C (P.coeff 0))))
    rw [← hf, ← map_mul] at hdB
    exact mem_range_of_mul_eq_bev hK hirr _ d rfl hd Z B
      (IsFractionRing.injective (Poly2 k) (FunField k) hdB)
  exact ⟨polyMap_injective_of_isKeller hK, fun Z => hrange Z⟩

end RationalFibre
