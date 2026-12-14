import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.Razar2
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.TwoPole
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/C/Global.lean
-/

open Polynomial

namespace RationalFibre

variable {k : Type*} [Field k]


 

lemma exists_reduced_frac (z : FunField k) :
    ∃ a b : Poly2 k, IsRelPrime a b ∧ b ≠ 0 ∧ z * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a := by
  obtain ⟨a, ⟨b, hb⟩, hab, hmk⟩ := IsFractionRing.exists_reduced_fraction (Poly2 k) z
  refine ⟨a, b, hab, nonZeroDivisors.ne_zero hb, ?_⟩
  have := IsLocalization.mk'_spec (FunField k) a ⟨b, hb⟩
  rw [hmk] at this
  exact this

 
lemma jac_pow_succ_right (F A : Poly2 k) (m : ℕ) :
    jac F (A ^ (m + 1)) = ((m : Poly2 k) + 1) * A ^ m * jac F A := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, jac_mul_right, ih]; push_cast; ring

 
lemma dvd_jac_self_of_vertical {F G Cp : Poly2 k} (hK : IsKeller F G) (hC : Prime Cp) {c : k}
    (hc : Cp ∣ F - MvPolynomial.C c) : Cp ∣ jac F Cp := by
  obtain ⟨E, hE⟩ := hc
  have h0 : jac F Cp * E + Cp * jac F E = 0 := by
    rw [← jac_mul_right, ← hE, jac_sub_right, jac_C_right]; unfold jac; ring
  by_contra hnd
  have hCE : Cp ∣ jac F Cp * E := by
    rw [eq_neg_of_add_eq_zero_left h0]
    exact (dvd_neg).2 (dvd_mul_right _ _)
  rcases hC.dvd_or_dvd hCE with h | h
  · exact hnd h
  · obtain ⟨E', rfl⟩ := h
    exact hC.not_unit (isUnit_of_sq_dvd_sub_of_isKeller hK (a := c) ⟨E', by rw [hE]; ring⟩)

 
lemma dvd_jac_self_of_all_vertical {F G : Poly2 k} (hK : IsKeller F G) {A : Poly2 k}
    (h : ∀ q, Prime q → q ∣ A → ∃ c : k, q ∣ F - MvPolynomial.C c) : A ∣ jac F A := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp [jac]
  | h₂ x hx =>
    obtain ⟨c, -, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
    rw [jac_C_right]; exact dvd_zero _
  | h₃ a q ha hq ih =>
    obtain ⟨c, hc⟩ := h q hq (dvd_mul_right q a)
    have h1 := dvd_jac_self_of_vertical hK hq hc
    have h2 := ih (fun r hr hra => h r hr (dvd_mul_of_dvd_right hra q))
    rw [jac_mul_right]
    exact dvd_add (mul_dvd_mul h1 (dvd_refl a)) (mul_dvd_mul (dvd_refl q) h2)

 
lemma not_mq_baseField_mul_pow [IsAlgClosed k] {F q c : Poly2 k} (hq : Prime q)
    (hh : Horizontal F q) {x : baseField F} (hx0 : x ≠ 0) (hc : ¬ q ∣ c) (d : ℕ) :
    ¬ mq q (algebraMap (baseField F) (FunField k) x * (algebraMap (Poly2 k) (FunField k)) c ^ d) := by
  intro hm
  have hc0 : (algebraMap (Poly2 k) (FunField k)) c ≠ 0 := by
    intro h0
    apply hc
    rw [(IsFractionRing.injective (Poly2 k) (FunField k)) (h0.trans (map_zero _).symm)]
    exact dvd_zero _
  have hinv : Mq q ((algebraMap (Poly2 k) (FunField k)) c)⁻¹ := ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ hc0]⟩
  have e : algebraMap (baseField F) (FunField k) x =
      (((algebraMap (Poly2 k) (FunField k)) c)⁻¹) ^ d * (algebraMap (baseField F) (FunField k) x * (algebraMap (Poly2 k) (FunField k)) c ^ d) := by
    rw [inv_pow, mul_comm (algebraMap (baseField F) (FunField k) x),
      inv_mul_cancel_left₀ (pow_ne_zero _ hc0)]
  have := mq_mul_left hq (Mq_pow hq hinv d) hm
  rw [← e] at this
  exact not_mq_of_mem_baseField hq hh x.2 (fun h => hx0 (Subtype.ext h)) this

 
lemma laurent_clear {F G : Poly2 k} {t : FunField k} {n : ℕ} {p : (baseField F)[X]}
    (hnd : n ≤ p.natDegree) (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p) {a b : Poly2 k} (h : t * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a) :
    (algebraMap (Poly2 k) (FunField k)) G * (algebraMap (Poly2 k) (FunField k)) a ^ n * (algebraMap (Poly2 k) (FunField k)) b ^ (p.natDegree - n) = ∑ i ∈ Finset.range (p.natDegree + 1),
      algebraMap (baseField F) (FunField k) (p.coeff i) * (algebraMap (Poly2 k) (FunField k)) a ^ i * (algebraMap (Poly2 k) (FunField k)) b ^ (p.natDegree - i) := by
  rw [← aeval_mul_pow_eq_sum p h, ← hG, ← h, ← pow_mul_pow_sub ((algebraMap (Poly2 k) (FunField k)) b) hnd]; ring

section CharZero

variable [CharZero k]

lemma AS_pow {F : Poly2 k} (hF : Transcendental k F) {z : FunField k} (hz : AS F z) (n : ℕ) :
    AS F (z ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap (Poly2 k) (FunField k))]; exact AS_poly hF 1
  | succ n ih => rw [pow_succ]; exact AS_mul hF ih hz

 

theorem laurent_ne_zero {F G : Poly2 k} {t : FunField k} {n : ℕ} {p : (baseField F)[X]}
    (hn : 1 ≤ n) (hp0 : p.coeff 0 ≠ 0) (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p) : t ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega), mul_zero, ← coeff_zero_eq_aeval_zero'] at hG
  exact hp0 ((map_eq_zero _).1 hG.symm)

set_option maxHeartbeats 600000 in
theorem laurent_transcendental {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k} {n : ℕ}
    {p : (baseField F)[X]} (hn : 1 ≤ n) (hp0 : p.coeff 0 ≠ 0) (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p) :
    Transcendental (baseField F) t := by
  intro halg
  let A := algebraicClosure (baseField F) (FunField k)
  have ht : t ∈ A := mem_algebraicClosure_iff.mpr halg
  have hGtr : Transcendental (baseField F) ((algebraMap (Poly2 k) (FunField k)) G) :=
    transcendental_baseField_of_algebraicIndependent (algebraicIndependent_of_isKeller hK)
  have hle : Algebra.adjoin (baseField F) ({t} : Set (FunField k)) ≤ A.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
  have hp : aeval t p ∈ A := hle (Polynomial.aeval_mem_adjoin_singleton (baseField F) t (p := p))
  have heq : (algebraMap (Poly2 k) (FunField k)) G = aeval t p / t ^ n :=
    (eq_div_iff (pow_ne_zero n (laurent_ne_zero hn hp0 hG))).mpr hG
  have hmem : (algebraMap (Poly2 k) (FunField k)) G ∈ A := by
    rw [heq]
    exact div_mem hp (pow_mem ht n)
  exact hGtr (mem_algebraicClosure_iff.mp hmem)

theorem laurent_keller_identity {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k} {n : ℕ}
    {p : (baseField F)[X]} (hn : 1 ≤ n) (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p)
    {A H : Poly2 k} {N : k[X]} (hN : N ≠ 0) (htN : t * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) A)
    (hH : jac F A = A * H) :
    (algebraMap (Poly2 k) (FunField k)) (jac F G) * t ^ n = (algebraMap (Poly2 k) (FunField k)) H * aeval t (X * derivative p - C (n : baseField F) * p) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hind := algebraicIndependent_of_isKeller hK
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  have hNι := aeval_ne_zero_of_transcendental hFtr hN
  have hh : (algebraMap (Poly2 k) (FunField k)) (jac F A) / (algebraMap (Poly2 k) (FunField k)) (aeval F N) * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) (jac F A) := div_mul_cancel₀ _ hNι
  have hht : (algebraMap (Poly2 k) (FunField k)) (jac F A) / (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) H * t := by
    apply mul_right_cancel₀ hNι
    rw [hh, hH, map_mul, ← htN]; ring
  obtain ⟨c, m, hm, hc, hj⟩ := exists_repJ hFtr hN htN hh p
  have hmι := aeval_ne_zero_of_transcendental hFtr hm
  have hpoly : G * A ^ (n' + 1) * aeval F m = c * aeval F N ^ (n' + 1) := by
    apply IsFractionRing.injective (Poly2 k) (FunField k)
    simp only [map_mul, map_pow]
    rw [← htN, ← hc, ← hG]; ring
  have hjac := congrArg (jac F) hpoly
  simp only [jac_mul_right, jac_pow_succ_right, jac_aeval_poly_self, hH, mul_zero, add_zero]
    at hjac
  have hL := congrArg (algebraMap (Poly2 k) (FunField k)) hjac
  simp only [map_mul, map_add, map_pow, map_natCast, map_one, map_zero, mul_zero, add_zero] at hL
  rw [hj, hht, ← htN] at hL
  simp only [map_sub, map_mul, aeval_X, aeval_C, map_natCast]
  rw [← hG]
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (n' + 1) hNι) hmι)
  push_cast
  linear_combination hL

 

variable [IsAlgClosed k]

 
theorem laurent_all_vertical {F G : Poly2 k} {t : FunField k} {n : ℕ} {p : (baseField F)[X]}
    (hn : 1 ≤ n) (hnd : n < p.natDegree) (hp0 : p.coeff 0 ≠ 0) (ht0 : t ≠ 0)
    (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p) :
    ∃ (A B : Poly2 k) (N s : k[X]), N ≠ 0 ∧ s ≠ 0 ∧ t * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) A ∧
      t⁻¹ * (algebraMap (Poly2 k) (FunField k)) (aeval F s) = (algebraMap (Poly2 k) (FunField k)) B ∧ ∀ q, Prime q → q ∣ A → ∃ c : k, q ∣ F - MvPolynomial.C c := by
  classical
  obtain ⟨a, b, hab, hb0, htab⟩ := exists_reduced_frac t
  have hιb : (algebraMap (Poly2 k) (FunField k)) b ≠ 0 :=
    fun h => hb0 (IsFractionRing.injective (Poly2 k) (FunField k) (h.trans (map_zero _).symm))
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [map_zero] at htab; exact mul_ne_zero ht0 hιb htab
  have hP0 : p ≠ 0 := by rintro rfl; simp at hp0
  have hlc : p.coeff p.natDegree ≠ 0 := (show p.leadingCoeff ≠ 0 from leadingCoeff_ne_zero.2 hP0)
  have hsum := laurent_clear hnd.le hG htab
  
  have hvb : ∀ q, Prime q → q ∣ b → ∃ c : k, q ∣ F - MvPolynomial.C c := by
    intro q hq hqb
    by_contra hh
    push Not at hh
    have hhor : Horizontal F q := hh
    have hqa : ¬ q ∣ a := fun hqa => hq.not_unit (hab hqa hqb)
    apply not_mq_baseField_mul_pow hq hhor hlc hqa p.natDegree
    have e : algebraMap (baseField F) (FunField k) (p.coeff p.natDegree) * (algebraMap (Poly2 k) (FunField k)) a ^ p.natDegree =
        (algebraMap (Poly2 k) (FunField k)) G * (algebraMap (Poly2 k) (FunField k)) a ^ n * (algebraMap (Poly2 k) (FunField k)) b ^ (p.natDegree - n) + -(∑ i ∈ Finset.range p.natDegree,
          algebraMap (baseField F) (FunField k) (p.coeff i) * (algebraMap (Poly2 k) (FunField k)) a ^ i * (algebraMap (Poly2 k) (FunField k)) b ^ (p.natDegree - i)) := by
      have h' := hsum
      simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at h'
      linear_combination -h'
    rw [e]
    refine mq_add hq (mq_mul_left hq (Mq_mul hq (Mq_poly hq G) (Mq_pow hq (Mq_poly hq a) n))
      (mq_pow hq (mq_poly hq hqb) (by omega))) (mq_neg hq (mq_sum hq _ _ fun i hi => ?_))
    have hin : 1 ≤ p.natDegree - i := by have := Finset.mem_range.mp hi; omega
    exact mq_mul_left hq (Mq_mul hq (Mq_of_mem_baseField hq hhor (p.coeff i).2)
      (Mq_pow hq (Mq_poly hq a) i)) (mq_pow hq (mq_poly hq hqb) hin)
  
  have hva : ∀ q, Prime q → q ∣ a → ∃ c : k, q ∣ F - MvPolynomial.C c := by
    intro q hq hqa
    by_contra hh
    push Not at hh
    have hhor : Horizontal F q := hh
    have hqb : ¬ q ∣ b := fun hqb => hq.not_unit (hab hqa hqb)
    apply not_mq_baseField_mul_pow hq hhor hp0 hqb p.natDegree
    have e : algebraMap (baseField F) (FunField k) (p.coeff 0) * (algebraMap (Poly2 k) (FunField k)) b ^ p.natDegree =
        ((algebraMap (Poly2 k) (FunField k)) G * (algebraMap (Poly2 k) (FunField k)) b ^ (p.natDegree - n)) * (algebraMap (Poly2 k) (FunField k)) a ^ n + -(∑ i ∈ Finset.range p.natDegree,
          algebraMap (baseField F) (FunField k) (p.coeff (i + 1)) * (algebraMap (Poly2 k) (FunField k)) a ^ (i + 1) *
            (algebraMap (Poly2 k) (FunField k)) b ^ (p.natDegree - (i + 1))) := by
      have h' := hsum
      simp only [Finset.sum_range_succ', pow_zero, mul_one, Nat.sub_zero] at h'
      linear_combination -h'
    rw [e]
    refine mq_add hq (mq_mul_left hq (Mq_mul hq (Mq_poly hq G) (Mq_pow hq (Mq_poly hq b) _))
      (mq_pow hq (mq_poly hq hqa) hn)) (mq_neg hq (mq_sum hq _ _ fun i _ => ?_))
    have e2 : algebraMap (baseField F) (FunField k) (p.coeff (i + 1)) * (algebraMap (Poly2 k) (FunField k)) a ^ (i + 1) *
        (algebraMap (Poly2 k) (FunField k)) b ^ (p.natDegree - (i + 1)) = (algebraMap (baseField F) (FunField k) (p.coeff (i + 1)) *
          (algebraMap (Poly2 k) (FunField k)) b ^ (p.natDegree - (i + 1))) * (algebraMap (Poly2 k) (FunField k)) a ^ (i + 1) := by ring
    rw [e2]
    exact mq_mul_left hq (Mq_mul hq (Mq_of_mem_baseField hq hhor (p.coeff (i + 1)).2)
      (Mq_pow hq (Mq_poly hq b) _)) (mq_pow hq (mq_poly hq hqa) (by omega))
  obtain ⟨s₂, hs₂, b', hb'⟩ := dvd_aeval_of_vertical F hb0 hvb
  obtain ⟨s₁, hs₁, a', ha'⟩ := dvd_aeval_of_vertical F ha0 hva
  refine ⟨a * b', b * a', s₂, s₁, hs₂, hs₁, ?_, ?_, ?_⟩
  · rw [hb', map_mul, map_mul, ← mul_assoc, htab]
  · rw [ha', map_mul, map_mul, ← htab, mul_assoc, inv_mul_cancel_left₀ ht0]
  · intro q hq hqA
    rcases hq.dvd_or_dvd hqA with h | h
    · exact hva q hq h
    · exact exists_dvd_sub_of_dvd_aeval' hq hs₂ (hb' ▸ dvd_mul_of_dvd_right h b)

 


 
theorem exists_vertical_prime {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k} {n : ℕ}
    {p : (baseField F)[X]} (hn : 1 ≤ n) (hnd : n < p.natDegree) (hp0 : p.coeff 0 ≠ 0)
    (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p) :
    ∃ (H Cp : Poly2 k) (c : k), Prime Cp ∧ Cp ∣ H ∧ Cp ∣ F - MvPolynomial.C c ∧
      (algebraMap (Poly2 k) (FunField k)) (jac F G) * t ^ n = (algebraMap (Poly2 k) (FunField k)) H * aeval t (X * derivative p - C (n : baseField F) * p) := by
  classical
  have hind := algebraicIndependent_of_isKeller hK
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  have ht0 := laurent_ne_zero hn hp0 hG
  have htr := laurent_transcendental hK hn hp0 hG
  obtain ⟨A, B, N, s₁, hN, hs₁, htN, htinv, hAv⟩ := laurent_all_vertical hn hnd hp0 ht0 hG
  obtain ⟨H, hH⟩ := dvd_jac_self_of_all_vertical hK hAv
  have hKid := laurent_keller_identity hK hn hG hN htN hH
  obtain ⟨j, hj0, hjC⟩ := (isKeller_iff F G).1 hK
  have hιC : ∀ x : k, (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.C x) = algebraMap k (FunField k) x := fun x => by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  by_cases hHu : IsUnit H
  · exfalso
    obtain ⟨u, hu, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hHu
    have hu0 : u ≠ 0 := hu.ne_zero
    have hau : algebraMap k (FunField k) u ≠ 0 := (RationalFibre.hom_apply_ne_zero _).2 hu0
    apply no_log_primitive htr n p (c := algebraMap k (baseField F) (j / u))
      ((RationalFibre.hom_apply_ne_zero _).2 (div_ne_zero hj0 hu0))
    rw [← C_eq_natCast, ← IsScalarTower.algebraMap_apply, map_div₀, div_mul_eq_mul_div,
      eq_div_iff hau]
    rw [hjC, hιC, hιC] at hKid
    linear_combination -hKid
  · have hH0 : H ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at hKid
      rcases mul_eq_zero.1 hKid with h | h
      · exact hK.ne_zero (IsFractionRing.injective (Poly2 k) (FunField k) (h.trans (map_zero _).symm))
      · exact pow_ne_zero _ ht0 h
    obtain ⟨Cp, hCirr, hCH⟩ := WfDvdMonoid.exists_irreducible_factor hHu hH0
    have hCp : Prime Cp := UniqueFactorizationMonoid.irreducible_iff_prime.1 hCirr
    have htAS : AS F t := ⟨A, N, hN, htN⟩
    have htiAS : AS F t⁻¹ := ⟨B, s₁, hs₁, htinv⟩
    obtain ⟨Q, s, hs, hzQ⟩ := AS_mul hFtr
      (AS_aeval hFtr htAS (X * derivative p - C (n : baseField F) * p)) (AS_pow hFtr htiAS n)
    have htt : t ^ n * (t⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
    have hJs : jac F G * aeval F s = H * Q := by
      apply IsFractionRing.injective (Poly2 k) (FunField k)
      rw [map_mul, map_mul, ← hzQ]
      linear_combination ((algebraMap (Poly2 k) (FunField k)) (aeval F s) * t⁻¹ ^ n) * hKid - ((algebraMap (Poly2 k) (FunField k)) (jac F G) * (algebraMap (Poly2 k) (FunField k)) (aeval F s)) * htt
    have hdvd : Cp ∣ jac F G * aeval F s := hJs ▸ dvd_mul_of_dvd_left hCH Q
    rcases hCp.dvd_or_dvd hdvd with h | h
    · exact absurd (isUnit_of_dvd_unit h hK) hCp.not_unit
    · obtain ⟨c, hc⟩ := exists_dvd_sub_of_dvd_aeval' hCp hs h
      exact ⟨H, Cp, c, hCp, hCH, hc, hKid⟩

end CharZero

end RationalFibre
