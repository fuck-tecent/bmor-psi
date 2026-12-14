import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.Local
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.PoleExists
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/OnePole/Vertical.lean
-/

open Polynomial

namespace RationalFibre

variable {k : Type*} [Field k]


lemma exists_reduced (z : FunField k) :
    ∃ a b : Poly2 k, IsRelPrime a b ∧ b ≠ 0 ∧ z * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a := by
  obtain ⟨a, ⟨b, hb⟩, hab, hmk⟩ := IsFractionRing.exists_reduced_fraction (Poly2 k) z
  refine ⟨a, b, hab, nonZeroDivisors.ne_zero hb, ?_⟩
  have := IsLocalization.mk'_spec (FunField k) a ⟨b, hb⟩
  rw [hmk] at this
  exact this

section Vert

variable {C : Poly2 k} (hC : Prime C)
include hC

lemma Mq_zero' : Mq C 0 := ⟨0, 1, hC.not_dvd_one, by simp⟩

lemma Mq_neg' {z : FunField k} (hz : Mq C z) : Mq C (-z) := by
  obtain ⟨a, b, hb, h⟩ := hz
  exact ⟨-a, b, hb, by rw [map_neg, ← h]; ring⟩

lemma Mq_inv_of {z : FunField k} (hz : z ≠ 0) {a b : Poly2 k} (h : z * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a) (ha : ¬ C ∣ a) :
    Mq C z⁻¹ :=
  ⟨b, a, ha, by rw [← h, inv_mul_cancel_left₀ hz]⟩

lemma Mq_or_inv (z : FunField k) : Mq C z ∨ Mq C z⁻¹ := by
  obtain ⟨a, b, hab, hb0, h⟩ := exists_reduced z
  by_cases hCb : C ∣ b
  · right
    have hCa : ¬ C ∣ a := fun hCa => hC.not_unit (hab hCa hCb)
    by_cases hz : z = 0
    · exfalso; apply hCa
      rw [hz, zero_mul] at h
      have : a = 0 := IsFractionRing.injective (Poly2 k) (FunField k) (by rw [← h, map_zero])
      rw [this]; exact dvd_zero _
    · exact Mq_inv_of hC hz h hCa
  · left; exact ⟨a, b, hCb, h⟩

end Vert

 
def vertVal {C : Poly2 k} (hC : Prime C) : ValuationSubring (FunField k) :=
  { carrier := {z | Mq C z},
    mul_mem' := fun ha hb => Mq_mul hC ha hb,
    one_mem' := Mq_one hC, add_mem' := fun ha hb => Mq_add hC ha hb,
    zero_mem' := Mq_zero' hC,
    neg_mem' := fun ha => Mq_neg' hC ha,
    mem_or_inv_mem' := Mq_or_inv hC }

section Vert2

variable {C : Poly2 k} (hC : Prime C)
include hC

lemma mem_vertVal {z : FunField k} : z ∈ vertVal hC ↔ Mq C z := Iff.rfl

lemma valuation_lt_one_iff_mq (z : FunField k) : (vertVal hC).valuation z < 1 ↔ mq C z := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  constructor
  · rintro (rfl | hinv)
    · exact mq_zero hC
    · have hz : z ≠ 0 := by
        rintro rfl; apply hinv; rw [inv_zero]; exact (vertVal hC).zero_mem
      obtain ⟨a, b, hab, hb0, h⟩ := exists_reduced z
      by_cases hCa : C ∣ a
      · by_cases hCb : C ∣ b
        · exact absurd (hab hCa hCb) hC.not_unit
        · exact ⟨a, b, hCa, hCb, h⟩
      · exact absurd (Mq_inv_of hC hz h hCa) hinv
  · intro hm
    by_cases hz : z = 0
    · left; exact hz
    · right; intro hinv
      have := mq_mul_left hC hinv hm
      rw [inv_mul_cancel₀ hz] at this
      exact not_mq_one hC this

lemma valuation_eq_one_of_not_dvd {p : Poly2 k} (hp : ¬ C ∣ p) : (vertVal hC).valuation ((algebraMap (Poly2 k) (FunField k)) p) = 1 := by
  have hp0 : (algebraMap (Poly2 k) (FunField k)) p ≠ 0 := by
    intro h; apply hp
    rw [show p = 0 from IsFractionRing.injective (Poly2 k) (FunField k) (by rw [h, map_zero])]
    exact dvd_zero _
  exact valuation_eq_one_of_mul_eq_one (vertVal hC)
    (((vertVal hC).valuation_le_one_iff _).2 (Mq_poly hC p))
    (((vertVal hC).valuation_le_one_iff _).2 ⟨1, p, hp, by rw [map_one, inv_mul_cancel₀ hp0]⟩)
    (mul_inv_cancel₀ hp0)

lemma valuation_C_lt_one : (vertVal hC).valuation ((algebraMap (Poly2 k) (FunField k)) C) < 1 :=
  (valuation_lt_one_iff_mq hC _).2 (mq_poly hC (dvd_refl C))

lemma valuation_C_ne_zero : (vertVal hC).valuation ((algebraMap (Poly2 k) (FunField k)) C) ≠ 0 := by
  rw [Valuation.ne_zero_iff]
  intro h
  exact hC.ne_zero (IsFractionRing.injective (Poly2 k) (FunField k) (by rw [h, map_zero]))

 
lemma discrete_C {z : FunField k} (hz : z ≠ 0) :
    ∃ m : ℤ, (vertVal hC).valuation z = (vertVal hC).valuation ((algebraMap (Poly2 k) (FunField k)) C) ^ m := by
  obtain ⟨a, b, -, hb0, h⟩ := exists_reduced z
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact hb0 (IsFractionRing.injective (Poly2 k) (FunField k)
      (by rw [map_zero]; exact (mul_eq_zero.1 h).resolve_left hz))
  obtain ⟨n, a', ha', rfl⟩ := WfDvdMonoid.max_power_factor' ha0 hC.not_unit
  obtain ⟨m, b', hb', rfl⟩ := WfDvdMonoid.max_power_factor' hb0 hC.not_unit
  have e := congrArg (vertVal hC).valuation h
  simp only [map_mul, map_pow, valuation_eq_one_of_not_dvd hC ha',
    valuation_eq_one_of_not_dvd hC hb', mul_one] at e
  refine ⟨(n : ℤ) - m, ?_⟩
  have h0 : (vertVal hC).valuation ((algebraMap (Poly2 k) (FunField k)) C) ≠ 0 := valuation_C_ne_zero hC
  rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ h0)]
  exact e

end Vert2

 

 
theorem exists_root_dvd_sub [IsAlgClosed k] {q H : Poly2 k} (hq : Prime q) :
    ∀ (n : ℕ) (s : k[X]), s.natDegree = n → s ≠ 0 → q ∣ aeval H s →
      ∃ c : k, s.IsRoot c ∧ q ∣ H - MvPolynomial.C c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs hdvd
    by_cases h0 : s.natDegree = 0
    · exfalso
      rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hdvd
      have hc : s.coeff 0 ≠ 0 := by
        intro h; apply hs; rw [eq_C_of_natDegree_eq_zero h0, h, C_0]
      exact hq.not_unit (isUnit_of_dvd_unit hdvd ((isUnit_iff_ne_zero.mpr hc).map _))
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root s (by
        rw [degree_eq_natDegree hs]; exact_mod_cast h0)
      have hsplit : s = (X - C c) * (s /ₘ (X - C c)) := (mul_divByMonic_eq_iff_isRoot.mpr hc).symm
      have hs1 : s /ₘ (X - C c) ≠ 0 := by
        intro h; rw [h, mul_zero] at hsplit; exact hs hsplit
      have hdeg : (s /ₘ (X - C c)).natDegree < n := by
        rw [← hn, natDegree_divByMonic _ (monic_X_sub_C c), natDegree_X_sub_C]; omega
      rw [hsplit, map_mul, aeval_X_sub_C] at hdvd
      rcases hq.dvd_or_dvd hdvd with h | h
      · exact ⟨c, hc, h⟩
      · obtain ⟨c', hc', hd⟩ := ih _ hdeg _ rfl hs1 h
        refine ⟨c', ?_, hd⟩
        rw [hsplit, IsRoot, eval_mul, hc'.eq_zero, mul_zero]

 
lemma not_dvd_aeval_of_eval_ne_zero [IsAlgClosed k] {F C : Poly2 k} (hC : Prime C) {c : k}
    (hCF : C ∣ F - MvPolynomial.C c) {q : k[X]} (hq : q.eval c ≠ 0) : ¬ C ∣ aeval F q := by
  intro h
  have hq0 : q ≠ 0 := by rintro rfl; exact hq (eval_zero)
  obtain ⟨c', hc', hd⟩ := exists_root_dvd_sub hC _ q rfl hq0 h
  have hcc : c' ≠ c := by rintro rfl; exact hq hc'
  have : C ∣ MvPolynomial.C (c - c') := by
    have := dvd_sub hd hCF
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this
  exact hC.not_unit (isUnit_of_dvd_unit this ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 hcc.symm)).map _))

section Fibre

variable [CharZero k] {F : Poly2 k} (hF : Transcendental k F)
include hF

 
lemma exists_coprime_of_mem_baseField {z : FunField k} (hz : z ∈ baseField F) :
    ∃ p q : k[X], q ≠ 0 ∧ IsCoprime p q ∧ z * (algebraMap (Poly2 k) (FunField k)) (aeval F q) = (algebraMap (Poly2 k) (FunField k)) (aeval F p) := by
  classical
  obtain ⟨p, q, rfl⟩ := mem_baseField_iff.1 hz
  by_cases hq : q = 0
  · exact ⟨0, 1, one_ne_zero, isCoprime_zero_left.2 isUnit_one, by simp [hq]⟩
  set d := GCDMonoid.gcd p q
  have hd : d ≠ 0 := fun h => hq ((gcd_eq_zero_iff p q).1 h).2
  have ep : p = d * (p / d) := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left p q)).symm
  have eq : q = d * (q / d) := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right p q)).symm
  refine ⟨p / d, q / d, ?_, isCoprime_div_gcd_div_gcd hq, ?_⟩
  · intro h0; apply hq; rw [eq, h0, mul_zero]
  · have hqF := aeval_ne_zero_of_transcendental hF hq
    have hdF := aeval_ne_zero_of_transcendental hF hd
    rw [div_mul_eq_mul_div, div_eq_iff hqF]
    conv_rhs => rw [eq]
    conv_lhs => rw [ep]
    simp only [map_mul]
    ring

variable [IsAlgClosed k] {C : Poly2 k} (hC : Prime C) {c : k} (hCF : C ∣ F - MvPolynomial.C c)
include hC hCF

 
lemma mem_vertVal_iff_of_mem_baseField {z : FunField k} (hz : z ∈ baseField F) :
    z ∈ vertVal hC ↔ ∃ p q : k[X], q.eval c ≠ 0 ∧ z * (algebraMap (Poly2 k) (FunField k)) (aeval F q) = (algebraMap (Poly2 k) (FunField k)) (aeval F p) := by
  constructor
  · intro hzV
    obtain ⟨p, q, hq0, hcop, h⟩ := exists_coprime_of_mem_baseField hF hz
    refine ⟨p, q, fun hqc => ?_, h⟩
    
    have hpc : p.eval c ≠ 0 := by
      intro hpc
      have h1 : X - Polynomial.C c ∣ p := dvd_iff_isRoot.2 hpc
      have h2 : X - Polynomial.C c ∣ q := dvd_iff_isRoot.2 hqc
      exact (X_sub_C_ne_zero c) (by
        have := hcop.isUnit_of_dvd' h1 h2
        exact absurd this (not_isUnit_X_sub_C c))
    have hp0 : p ≠ 0 := by rintro rfl; exact hpc (eval_zero)
    have hpF := aeval_ne_zero_of_transcendental hF hp0
    have hqF := aeval_ne_zero_of_transcendental hF hq0
    have hz0 : z ≠ 0 := by
      rintro rfl; rw [zero_mul] at h; exact hpF h.symm
    have hm : mq C z⁻¹ := by
      refine ⟨aeval F q, aeval F p, ?_, not_dvd_aeval_of_eval_ne_zero hC hCF hpc, ?_⟩
      · obtain ⟨r, hr⟩ := dvd_iff_isRoot.2 hqc
        rw [hr, map_mul, aeval_X_sub_C]
        exact dvd_mul_of_dvd_left hCF _
      · rw [← h, inv_mul_cancel_left₀ hz0]
    have := mq_mul_left hC hzV hm
    rw [mul_inv_cancel₀ hz0] at this
    exact not_mq_one hC this
  · rintro ⟨p, q, hqc, h⟩
    exact ⟨aeval F p, aeval F q, not_dvd_aeval_of_eval_ne_zero hC hCF hqc, h⟩

 
lemma exists_residue {z : FunField k} (hz : z ∈ baseField F) (hzV : z ∈ vertVal hC) :
    ∃ γ : k, (vertVal hC).valuation (z - algebraMap k (FunField k) γ) < 1 := by
  obtain ⟨p, q, hqc, h⟩ := (mem_vertVal_iff_of_mem_baseField hF hC hCF hz).1 hzV
  refine ⟨p.eval c / q.eval c, (valuation_lt_one_iff_mq hC _).2 ?_⟩
  refine ⟨aeval F (p - Polynomial.C (p.eval c / q.eval c) * q), aeval F q, ?_,
    not_dvd_aeval_of_eval_ne_zero hC hCF hqc, ?_⟩
  · have hroot : (p - Polynomial.C (p.eval c / q.eval c) * q).IsRoot c := by
      simp only [IsRoot, eval_sub, eval_mul, eval_C]
      field_simp
      ring
    obtain ⟨r, hr⟩ := dvd_iff_isRoot.2 hroot
    rw [hr, map_mul, aeval_X_sub_C]
    exact dvd_mul_of_dvd_left hCF _
  · simp only [map_sub, map_mul, aeval_C, sub_mul, h]
    rw [IsScalarTower.algebraMap_apply k (Poly2 k) (FunField k)]

omit hF in
 
lemma G_not_lt_one {G : Poly2 k} (hK : IsKeller F G) (γ : k) :
    ¬ (vertVal hC).valuation ((algebraMap (Poly2 k) (FunField k)) G - algebraMap k (FunField k) γ) < 1 := by
  rw [valuation_lt_one_iff_mq]
  rintro ⟨a, b, ha, hb, h⟩
  have h' : (G - MvPolynomial.C γ) * b = a := by
    apply IsFractionRing.injective (Poly2 k) (FunField k)
    rw [map_mul, map_sub, ← h, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have : C ∣ G - MvPolynomial.C γ := by
    rcases hC.dvd_or_dvd (h' ▸ ha) with h1 | h1
    · exact h1
    · exact absurd h1 hb
  exact hC.not_unit (isUnit_of_dvd_sub_of_isKeller hK hCF this)

omit hF in
 
lemma valuation_fibre_eq {G : Poly2 k} (hK : IsKeller F G) :
    (vertVal hC).valuation ((algebraMap (Poly2 k) (FunField k)) (F - MvPolynomial.C c)) = (vertVal hC).valuation ((algebraMap (Poly2 k) (FunField k)) C) := by
  obtain ⟨E, hE⟩ := hCF
  have hCE : ¬ C ∣ E := by
    rintro ⟨E', rfl⟩
    exact hC.not_unit (isUnit_of_sq_dvd_sub_of_isKeller (G := G) hK ⟨E', by rw [hE]; ring⟩)
  rw [hE, map_mul, map_mul, valuation_eq_one_of_not_dvd hC hCE, mul_one]

end Fibre

 
lemma vertVal_ne {C₁ C₂ : Poly2 k} (h₁ : Prime C₁) (h₂ : Prime C₂) (hna : ¬ Associated C₁ C₂) :
    vertVal h₁ ≠ vertVal h₂ := by
  intro he
  have hnd : ¬ C₁ ∣ C₂ := fun hd => hna (h₁.associated_of_dvd h₂ hd)
  have e1 := valuation_eq_one_of_not_dvd h₁ hnd
  have e2 := valuation_C_lt_one h₂
  have : (vertVal h₁).valuation ((algebraMap (Poly2 k) (FunField k)) C₂) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, he, ValuationSubring.mem_nonunits_iff]; exact e2
  rw [e1] at this
  exact lt_irrefl _ this

end RationalFibre
