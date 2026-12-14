import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.Local
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/B/Razar1.lean
-/

open Polynomial

namespace RationalFibre

variable {k : Type*} [Field k]


 
lemma aeval_mul_pow_eq_sum {F : Poly2 k} (P : (baseField F)[X]) {t : FunField k} {a b : Poly2 k}
    (h : t * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a) :
    aeval t P * (algebraMap (Poly2 k) (FunField k)) b ^ P.natDegree = ∑ i ∈ Finset.range (P.natDegree + 1),
      algebraMap (baseField F) (FunField k) (P.coeff i) * (algebraMap (Poly2 k) (FunField k)) a ^ i * (algebraMap (Poly2 k) (FunField k)) b ^ (P.natDegree - i) := by
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  conv_lhs => rw [← pow_mul_pow_sub ((algebraMap (Poly2 k) (FunField k)) b) hi']
  rw [Algebra.smul_def, ← h]
  ring

variable [IsAlgClosed k] [CharZero k]

 
theorem AS_generator {F G : Poly2 k} {t : FunField k} (ht0 : t ≠ 0)
    {P : (baseField F)[X]} (hP : (algebraMap (Poly2 k) (FunField k)) G = aeval t P) (hPdeg : 1 ≤ P.natDegree) : AS F t := by
  classical
  obtain ⟨a, ⟨b, hb⟩, hab, hmk⟩ := IsFractionRing.exists_reduced_fraction (Poly2 k) t
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have htab : t * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a := by
    have := IsLocalization.mk'_spec (FunField k) a ⟨b, hb⟩
    rw [hmk] at this
    exact this
  have hιb : (algebraMap (Poly2 k) (FunField k)) b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hιa : (algebraMap (Poly2 k) (FunField k)) a ≠ 0 := by rw [← htab]; exact mul_ne_zero ht0 hιb
  have hP0 : P ≠ 0 := by rintro rfl; simp at hPdeg
  have hvert : ∀ q, Prime q → q ∣ b → ∃ c : k, q ∣ F - MvPolynomial.C c := by
    intro q hq hqb
    by_contra hh
    push Not at hh
    have hhor : Horizontal F q := hh
    have hqa : ¬ q ∣ a := fun hqa => hq.not_unit (hab hqa hqb)
    have hsum := aeval_mul_pow_eq_sum P htab
    rw [← hP, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hsum
    have hlead : mq q (algebraMap (baseField F) (FunField k) (P.coeff P.natDegree) *
        (algebraMap (Poly2 k) (FunField k)) a ^ P.natDegree) := by
      have e : algebraMap (baseField F) (FunField k) (P.coeff P.natDegree) * (algebraMap (Poly2 k) (FunField k)) a ^ P.natDegree =
          (algebraMap (Poly2 k) (FunField k)) G * (algebraMap (Poly2 k) (FunField k)) b ^ P.natDegree + -(∑ i ∈ Finset.range P.natDegree,
            algebraMap (baseField F) (FunField k) (P.coeff i) * (algebraMap (Poly2 k) (FunField k)) a ^ i * (algebraMap (Poly2 k) (FunField k)) b ^ (P.natDegree - i)) := by
        rw [hsum]; ring
      rw [e]
      refine mq_add hq (mq_mul_left hq (Mq_poly hq G) (mq_pow hq (mq_poly hq hqb) hPdeg))
        (mq_neg hq (mq_sum hq _ _ fun i hi => ?_))
      have hin : 1 ≤ P.natDegree - i := by have := Finset.mem_range.mp hi; omega
      exact mq_mul_left hq (Mq_mul hq (Mq_of_mem_baseField hq hhor (P.coeff i).2)
        (Mq_pow hq (Mq_poly hq a) i)) (mq_pow hq (mq_poly hq hqb) hin)
    have hinv : Mq q ((algebraMap (Poly2 k) (FunField k)) a)⁻¹ := ⟨1, a, hqa, by rw [map_one, inv_mul_cancel₀ hιa]⟩
    have hpn : mq q (algebraMap (baseField F) (FunField k) (P.coeff P.natDegree)) := by
      have e : algebraMap (baseField F) (FunField k) (P.coeff P.natDegree) =
          (((algebraMap (Poly2 k) (FunField k)) a)⁻¹) ^ P.natDegree *
            (algebraMap (baseField F) (FunField k) (P.coeff P.natDegree) * (algebraMap (Poly2 k) (FunField k)) a ^ P.natDegree) := by
        rw [inv_pow, mul_comm (algebraMap (baseField F) (FunField k) (P.coeff P.natDegree)),
          inv_mul_cancel_left₀ (pow_ne_zero _ hιa)]
      rw [e]
      exact mq_mul_left hq (Mq_pow hq hinv _) hlead
    have hlc : algebraMap (baseField F) (FunField k) (P.coeff P.natDegree) ≠ 0 :=
      (RationalFibre.hom_apply_ne_zero _).2 (show P.leadingCoeff ≠ 0 from leadingCoeff_ne_zero.2 hP0)
    exact not_mq_of_mem_baseField hq hhor (P.coeff P.natDegree).2 hlc hpn
  obtain ⟨s, hs, c, hc⟩ := dvd_aeval_of_vertical F hb0 hvert
  refine ⟨a * c, s, hs, ?_⟩
  rw [hc, map_mul, map_mul, ← mul_assoc, htab]

 
theorem mem_polys_of_AS {F : Poly2 k} (hF : Transcendental k F)
    (hirr : ∀ c : k, Irreducible (F - MvPolynomial.C c)) {t : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {t} = ⊤) (htr : Transcendental (baseField F) t)
    (ht : AS F t) {z : FunField k} (hz : AS F z) : ∃ f : (baseField F)[X], z = aeval t f := by
  classical
  obtain ⟨f, g, hg0, hcop, hfg⟩ := exists_coprime_ratio htop htr z
  have hinj : Function.Injective (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) :=
    (transcendental_iff_injective).1 htr
  by_cases hgu : IsUnit g
  · obtain ⟨u, hu⟩ := hgu
    refine ⟨f * ↑u⁻¹, ?_⟩
    have hu1 : aeval t (↑u : (baseField F)[X]) * aeval t (↑u⁻¹ : (baseField F)[X]) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [map_mul, ← hfg, ← hu, mul_assoc, hu1, mul_one]
  exfalso
  obtain ⟨π, hπ, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  have hcopπ : IsCoprime f π := hcop.of_isCoprime_of_dvd_right hπg
  obtain ⟨r, s, hs, hrs⟩ := AS_aeval hF ht π
  have hπ0 : aeval t π ≠ 0 := fun h => hπ.ne_zero (hinj (by rw [h, map_zero]))
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hrs
    exact hπ0 ((mul_eq_zero.1 hrs).resolve_right (aeval_ne_zero_of_transcendental hF hs))
  have hhor : ∃ q, Prime q ∧ q ∣ r ∧ Horizontal F q := by
    by_contra hno
    push Not at hno
    obtain ⟨s', u, hu⟩ := associated_aeval_of_vertical hirr hr0 (fun q hq hqr => by
      have := hno q hq hqr
      unfold Horizontal at this
      push Not at this
      exact this)
    obtain ⟨c, hc, hcu⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 u.isUnit
    have hmem : aeval t π ∈ baseField F := by
      rw [mem_baseField_iff]
      refine ⟨s', s * Polynomial.C c, ?_⟩
      have hden : (algebraMap (Poly2 k) (FunField k)) (aeval F (s * Polynomial.C c)) ≠ 0 :=
        aeval_ne_zero_of_transcendental hF (mul_ne_zero hs (Polynomial.C_ne_zero.2 hc.ne_zero))
      rw [eq_div_iff hden, ← hu]
      simp only [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
      rw [← hrs, hcu]; ring
    apply hπ.not_isUnit
    have h0 : aeval t (π - Polynomial.C (⟨_, hmem⟩ : baseField F)) = 0 := by
      rw [map_sub, aeval_C]; exact sub_eq_zero.2 rfl
    have hπC := hinj (h0.trans (map_zero _).symm)
    rw [sub_eq_zero] at hπC
    have hw : (⟨_, hmem⟩ : baseField F) ≠ 0 := fun h => hπ.ne_zero (by rw [hπC, h, C_0])
    rw [hπC]
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 hw)
  obtain ⟨q, hq, hqr, hh⟩ := hhor
  have hπm : mq q (aeval t π) := ⟨r, aeval F s, hqr, not_dvd_aeval_of_horizontal hq hh hs, hrs⟩
  obtain ⟨α, β, hαβ⟩ := hcopπ
  obtain ⟨g', rfl⟩ := hπg
  have hfm : mq q (aeval t f) := by
    rw [← hfg, map_mul,
      show z * (aeval t π * aeval t g') = (z * aeval t g') * aeval t π by ring]
    exact mq_mul_left hq (Mq_mul hq (Mq_of_AS hF hq hh hz) (Mq_of_AS hF hq hh (AS_aeval hF ht g'))) hπm
  apply not_mq_one hq
  have h1 : (1 : FunField k) = aeval t α * aeval t f + aeval t β * aeval t π := by
    rw [← map_mul, ← map_mul, ← map_add, hαβ, map_one]
  rw [h1]
  exact mq_add hq (mq_mul_left hq (Mq_of_AS hF hq hh (AS_aeval hF ht α)) hfm)
    (mq_mul_left hq (Mq_of_AS hF hq hh (AS_aeval hF ht β)) hπm)

end RationalFibre
