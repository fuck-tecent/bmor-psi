import Conjectures.PlanarJacobian.AuditGeneratorOnePole

/-
Copyright 2026 Daniil Kiselev. Licensed under Apache-2.0.
Adapted from Plane Keller maps whose first coordinate is a field generator,
https://doi.org/10.5281/zenodo.24946576, revision 06d7838.
Modified for the 4.36 toolchain. Selected and regrouped auxiliary results, expanded
local symbols and adjusted proofs. Original files are identified below.
-/

-- RationalFibre/C/Global.lean
section
open Polynomial

namespace PJOnePole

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
  exact hp0 ((map_eq_zero (algebraMap (baseField F) (FunField k))).1 hG.symm)

theorem laurent_transcendental {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k} {n : ℕ}
    {p : (baseField F)[X]} (hn : 1 ≤ n) (hp0 : p.coeff 0 ≠ 0) (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p) :
    Transcendental (baseField F) t := by
  intro halg
  have hGtr : Transcendental (baseField F) ((algebraMap (Poly2 k) (FunField k)) G) :=
    transcendental_baseField_of_algebraicIndependent (algebraicIndependent_of_isKeller hK)
  have ht0 := laurent_ne_zero hn hp0 hG
  let E := algebraicClosure (baseField F) (FunField k)
  have ht : t ∈ E := mem_algebraicClosure_iff.mpr halg
  have he : aeval t p ∈ E := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (E.algebraMap_mem _) (pow_mem ht i)
  apply hGtr
  apply mem_algebraicClosure_iff.mp
  rw [(eq_div_iff (pow_ne_zero _ ht0)).mpr hG]
  exact div_mem he (pow_mem ht n)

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

end CharZero
end PJOnePole
end

-- RationalFibre/C/CVLaurent.lean
section
open Polynomial PJOnePole.IC

namespace PJOnePole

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
  -- Both terms of a Bezout identity would have positive order.
  have small : V.valuation (aeval t (liftPL F n p P)) < 1 := by
    rw [hb, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left'
      ((V.valuation_le_one_iff _).2 (pow_mem htV _))) hPv
  obtain ⟨u, w, huw⟩ := hμirr.coprime_iff_not_dvd.mpr hndvd
  have hlt : V.valuation (aeval t (u * μ + w * liftPL F n p P)) < 1 := by
    rw [map_add, map_mul, map_mul]
    refine lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hVt u))) hμV
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hVt w))) small
  rw [huw, map_one, map_one] at hlt
  exact lt_irrefl _ hlt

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

end PJOnePole
end
