import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.Generator
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.Fibres
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/B/Local.lean
-/

open Polynomial

namespace RationalFibre

variable {k : Type*} [Field k]


lemma aeval_X_sub_C (H : Poly2 k) (c : k) :
    aeval H (X - C c) = H - MvPolynomial.C c := by
  rw [map_sub, aeval_X, aeval_C, MvPolynomial.algebraMap_eq]

 
theorem exists_dvd_sub_of_dvd_aeval [IsAlgClosed k] {q H : Poly2 k} (hq : Prime q) :
    ∀ (n : ℕ) (s : k[X]), s.natDegree = n → s ≠ 0 → q ∣ aeval H s →
      ∃ c : k, q ∣ H - MvPolynomial.C c := by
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
      · exact ⟨c, h⟩
      · exact ih _ hdeg _ rfl hs1 h

theorem exists_dvd_sub_of_dvd_aeval' [IsAlgClosed k] {q H : Poly2 k} (hq : Prime q) {s : k[X]}
    (hs : s ≠ 0) (hdvd : q ∣ aeval H s) : ∃ c : k, q ∣ H - MvPolynomial.C c :=
  exists_dvd_sub_of_dvd_aeval hq _ s rfl hs hdvd

 
theorem dvd_aeval_of_vertical (F : Poly2 k) {b : Poly2 k} (hb : b ≠ 0)
    (h : ∀ q, Prime q → q ∣ b → ∃ c : k, q ∣ F - MvPolynomial.C c) :
    ∃ s : k[X], s ≠ 0 ∧ b ∣ aeval F s := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hb
  | h₂ x hx => exact ⟨1, one_ne_zero, by rw [map_one]; exact hx.dvd⟩
  | h₃ a p ha hp ih =>
    obtain ⟨c, hc⟩ := h p hp (dvd_mul_right p a)
    obtain ⟨s, hs, hsd⟩ := ih ha (fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p))
    refine ⟨(X - C c) * s, mul_ne_zero (X_sub_C_ne_zero c) hs, ?_⟩
    rw [map_mul, aeval_X_sub_C]
    exact mul_dvd_mul hc hsd


 
theorem associated_aeval_of_vertical {F : Poly2 k}
    (hirr : ∀ c : k, Irreducible (F - MvPolynomial.C c)) {b : Poly2 k} (hb : b ≠ 0)
    (h : ∀ q, Prime q → q ∣ b → ∃ c : k, q ∣ F - MvPolynomial.C c) :
    ∃ s : k[X], Associated b (aeval F s) := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hb
  | h₂ x hx => exact ⟨1, by rw [map_one]; exact associated_one_iff_isUnit.mpr hx⟩
  | h₃ a p ha hp ih =>
    obtain ⟨c, hc⟩ := h p hp (dvd_mul_right p a)
    obtain ⟨s, hs⟩ := ih ha (fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p))
    refine ⟨(X - C c) * s, ?_⟩
    rw [map_mul, aeval_X_sub_C]
    exact (hp.irreducible.associated_of_dvd (hirr c) hc).mul_mul hs

 

 
def Mq (q : Poly2 k) (z : FunField k) : Prop := ∃ a b : Poly2 k, ¬ q ∣ b ∧ z * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a

 
def mq (q : Poly2 k) (z : FunField k) : Prop :=
  ∃ a b : Poly2 k, q ∣ a ∧ ¬ q ∣ b ∧ z * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a

section Local

variable {q : Poly2 k} (hq : Prime q)
include hq

lemma Mq_poly (a : Poly2 k) : Mq q ((algebraMap (Poly2 k) (FunField k)) a) := ⟨a, 1, hq.not_dvd_one, by simp⟩

lemma mq_poly {a : Poly2 k} (ha : q ∣ a) : mq q ((algebraMap (Poly2 k) (FunField k)) a) := ⟨a, 1, ha, hq.not_dvd_one, by simp⟩

lemma Mq_of_mq {z : FunField k} (hz : mq q z) : Mq q z := by
  obtain ⟨a, b, -, hb, h⟩ := hz; exact ⟨a, b, hb, h⟩

lemma Mq_add {z w : FunField k} (hz : Mq q z) (hw : Mq q w) : Mq q (z + w) := by
  obtain ⟨a, b, hb, h⟩ := hz
  obtain ⟨a', b', hb', h'⟩ := hw
  refine ⟨a * b' + a' * b, b * b', fun hd => (hq.dvd_or_dvd hd).elim hb hb', ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring

lemma Mq_mul {z w : FunField k} (hz : Mq q z) (hw : Mq q w) : Mq q (z * w) := by
  obtain ⟨a, b, hb, h⟩ := hz
  obtain ⟨a', b', hb', h'⟩ := hw
  refine ⟨a * a', b * b', fun hd => (hq.dvd_or_dvd hd).elim hb hb', ?_⟩
  rw [map_mul, map_mul, ← h, ← h']; ring

lemma mq_add {z w : FunField k} (hz : mq q z) (hw : mq q w) : mq q (z + w) := by
  obtain ⟨a, b, ha, hb, h⟩ := hz
  obtain ⟨a', b', ha', hb', h'⟩ := hw
  refine ⟨a * b' + a' * b, b * b', dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left ha' _),
    fun hd => (hq.dvd_or_dvd hd).elim hb hb', ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring

lemma mq_neg {z : FunField k} (hz : mq q z) : mq q (-z) := by
  obtain ⟨a, b, ha, hb, h⟩ := hz
  exact ⟨-a, b, (dvd_neg).2 ha, hb, by rw [map_neg, ← h]; ring⟩

lemma mq_mul_left {z w : FunField k} (hz : Mq q z) (hw : mq q w) : mq q (z * w) := by
  obtain ⟨a, b, hb, h⟩ := hz
  obtain ⟨a', b', ha', hb', h'⟩ := hw
  refine ⟨a * a', b * b', dvd_mul_of_dvd_right ha' _, fun hd => (hq.dvd_or_dvd hd).elim hb hb', ?_⟩
  rw [map_mul, map_mul, ← h, ← h']; ring

lemma mq_zero : mq q 0 := ⟨0, 1, dvd_zero _, hq.not_dvd_one, by simp⟩

lemma Mq_one : Mq q 1 := ⟨1, 1, hq.not_dvd_one, by simp⟩

lemma not_mq_one : ¬ mq q 1 := by
  rintro ⟨a, b, ha, hb, h⟩
  rw [one_mul] at h
  exact hb (IsFractionRing.injective (Poly2 k) (FunField k) h ▸ ha)

lemma Mq_pow {z : FunField k} (hz : Mq q z) (n : ℕ) : Mq q (z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Mq_one hq
  | succ n ih => rw [pow_succ]; exact Mq_mul hq ih hz

lemma mq_pow {z : FunField k} (hz : mq q z) {n : ℕ} (hn : 1 ≤ n) : mq q (z ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]
  exact mq_mul_left hq (Mq_pow hq (Mq_of_mq hq hz) m) hz

lemma mq_sum {ι' : Type*} (s : Finset ι') (f : ι' → FunField k) (hf : ∀ i ∈ s, mq q (f i)) :
    mq q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact mq_zero hq
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact mq_add hq (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Local

 

 
def Horizontal (F q : Poly2 k) : Prop := ∀ c : k, ¬ q ∣ F - MvPolynomial.C c

lemma not_dvd_aeval_of_horizontal [IsAlgClosed k] {F q : Poly2 k} (hq : Prime q)
    (hh : Horizontal F q) {s : k[X]} (hs : s ≠ 0) : ¬ q ∣ aeval F s := fun h => by
  obtain ⟨c, hc⟩ := exists_dvd_sub_of_dvd_aeval' hq hs h
  exact hh c hc

lemma Mq_of_mem_baseField [IsAlgClosed k] {F q : Poly2 k} (hq : Prime q) (hh : Horizontal F q)
    {z : FunField k} (hz : z ∈ baseField F) : Mq q z := by
  obtain ⟨a, b, rfl⟩ := mem_baseField_iff.1 hz
  by_cases hb : aeval F b = 0
  · rw [hb, map_zero, div_zero]; exact ⟨0, 1, hq.not_dvd_one, by simp⟩
  · have hb' : b ≠ 0 := fun h => hb (by rw [h, map_zero])
    refine ⟨aeval F a, aeval F b, not_dvd_aeval_of_horizontal hq hh hb', ?_⟩
    rw [div_mul_cancel₀]
    exact fun h => hb (IsFractionRing.injective (Poly2 k) (FunField k) (by rw [h, map_zero]))

lemma not_mq_of_mem_baseField [IsAlgClosed k] {F q : Poly2 k} (hq : Prime q) (hh : Horizontal F q)
    {z : FunField k} (hz : z ∈ baseField F) (hz0 : z ≠ 0) : ¬ mq q z := by
  rintro ⟨c, d, hc, hd, h⟩
  obtain ⟨a, b, rfl⟩ := mem_baseField_iff.1 hz
  have hb : aeval F b ≠ 0 := fun h0 => hz0 (by rw [h0, map_zero, div_zero])
  have ha : aeval F a ≠ 0 := fun h0 => hz0 (by rw [h0, map_zero, zero_div])
  have ha' : a ≠ 0 := fun h0 => ha (by rw [h0, map_zero])
  have hbι : (algebraMap (Poly2 k) (FunField k)) (aeval F b) ≠ 0 :=
    fun h0 => hb (IsFractionRing.injective (Poly2 k) (FunField k) (by rw [h0, map_zero]))
  
  have key : aeval F a * d = c * aeval F b := by
    apply IsFractionRing.injective (Poly2 k) (FunField k)
    rw [map_mul, map_mul, ← h]
    field_simp
  have : q ∣ aeval F a * d := key ▸ dvd_mul_of_dvd_left hc _
  rcases hq.dvd_or_dvd this with h1 | h1
  · exact not_dvd_aeval_of_horizontal hq hh ha' h1
  · exact hd h1

 

 
def AS (F : Poly2 k) (z : FunField k) : Prop :=
  ∃ (a : Poly2 k) (s : k[X]), s ≠ 0 ∧ z * (algebraMap (Poly2 k) (FunField k)) (aeval F s) = (algebraMap (Poly2 k) (FunField k)) a

section AS

variable [CharZero k] {F : Poly2 k} (hF : Transcendental k F)
include hF

lemma aeval_ne_zero_of_transcendental {s : k[X]} (hs : s ≠ 0) : (algebraMap (Poly2 k) (FunField k)) (aeval F s) ≠ 0 := by
  intro h
  apply hF
  refine ⟨s, hs, IsFractionRing.injective (Poly2 k) (FunField k) (by rw [h, map_zero])⟩

lemma AS_poly (a : Poly2 k) : AS F ((algebraMap (Poly2 k) (FunField k)) a) := ⟨a, 1, one_ne_zero, by simp⟩

lemma AS_add {z w : FunField k} (hz : AS F z) (hw : AS F w) : AS F (z + w) := by
  obtain ⟨a, s, hs, h⟩ := hz
  obtain ⟨a', s', hs', h'⟩ := hw
  refine ⟨a * aeval F s' + a' * aeval F s, s * s', mul_ne_zero hs hs', ?_⟩
  rw [map_mul, map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring

lemma AS_mul {z w : FunField k} (hz : AS F z) (hw : AS F w) : AS F (z * w) := by
  obtain ⟨a, s, hs, h⟩ := hz
  obtain ⟨a', s', hs', h'⟩ := hw
  refine ⟨a * a', s * s', mul_ne_zero hs hs', ?_⟩
  rw [map_mul, map_mul, map_mul, ← h, ← h']; ring

lemma AS_of_mem_baseField {z : FunField k} (hz : z ∈ baseField F) : AS F z := by
  obtain ⟨a, b, rfl⟩ := mem_baseField_iff.1 hz
  by_cases hb : b = 0
  · rw [hb, map_zero, map_zero, div_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
  · exact ⟨aeval F a, b, hb, div_mul_cancel₀ _ (aeval_ne_zero_of_transcendental hF hb)⟩

 
lemma Mq_of_AS [IsAlgClosed k] {q : Poly2 k} (hq : Prime q) (hh : Horizontal F q) {z : FunField k}
    (hz : AS F z) : Mq q z := by
  obtain ⟨a, s, hs, h⟩ := hz
  exact ⟨a, aeval F s, not_dvd_aeval_of_horizontal hq hh hs, h⟩

 
lemma AS_aeval {t : FunField k} (ht : AS F t) (f : (baseField F)[X]) : AS F (aeval t f) := by
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact AS_of_mem_baseField hF a.2
  | add p r hp hr => rw [map_add]; exact AS_add hF hp hr
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact AS_mul hF ih ht

end AS

end RationalFibre
