import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.PoleExists
import Mathlib.RingTheory.Valuation.LocalSubring

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Bridge/Forms.lean
-/

open Polynomial

namespace RationalFibre.Bridge

open RationalFibre

section Nonunits

variable {L : Type*} [Field L] (V : ValuationSubring L)

lemma one_not_mem_nonunits : (1 : L) ∉ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_one]; exact lt_irrefl _

lemma mul_mem_nonunits {x y : L} (hx : x ∈ V.nonunits) (hy : y ∈ V) : x * y ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hy)) hx

lemma mem_of_mem_nonunits {x : L} (hx : x ∈ V.nonunits) : x ∈ V := V.nonunits_subset hx

lemma inv_mem_of_not_mem_nonunits {x : L} (hx : x ∉ V.nonunits) : x⁻¹ ∈ V := by
  rw [ValuationSubring.mem_nonunits_iff_or, not_or] at hx
  exact not_not.1 hx.2

lemma inv_mem_nonunits_of_not_mem {x : L} (hx : x ∉ V) : x⁻¹ ∈ V.nonunits :=
  V.inv_mem_nonunits_iff.2 (Or.inr hx)


 
lemma mem_nonunits_of_mul {x y : L} (hxy : x * y ∈ V.nonunits) (hy : y ∉ V.nonunits) (hy0 : y ≠ 0) :
    x ∈ V.nonunits := by
  have := mul_mem_nonunits V hxy (inv_mem_of_not_mem_nonunits V hy)
  rwa [mul_assoc, mul_inv_cancel₀ hy0, mul_one] at this

end Nonunits

variable {k : Type*} [Field k] {F : Poly2 k}

section Base

variable {V : ValuationSubring (FunField k)}

lemma baseField_not_mem_nonunits (hKV : ∀ z ∈ baseField F, z ∈ V) {c : FunField k}
    (hc : c ∈ baseField F) (hc0 : c ≠ 0) : c ∉ V.nonunits := by
  intro h
  have := mul_mem_nonunits V h (hKV _ (inv_mem hc))
  rw [mul_inv_cancel₀ hc0] at this
  exact one_not_mem_nonunits V this

 
lemma add_not_mem_nonunits (hKV : ∀ z ∈ baseField F, z ∈ V) {x c : FunField k}
    (hx : x ∈ V.nonunits) (hc : c ∈ baseField F) (hc0 : c ≠ 0) : x + c ∉ V.nonunits := by
  intro h
  apply baseField_not_mem_nonunits hKV hc hc0
  have := sub_mem h hx
  rwa [add_sub_cancel_left] at this

end Base

 
lemma exists_place_of_irreducible {w : FunField k} (htr : Transcendental (baseField F) w)
    {q : (baseField F)[X]} (hq : Irreducible q) :
    ∃ V : ValuationSubring (FunField k), (∀ z ∈ baseField F, z ∈ V) ∧ w ∈ V ∧
      aeval w q ∈ V.nonunits := by
  classical
  set A : Subring (FunField k) :=
    (aeval w : (baseField F)[X] →ₐ[baseField F] FunField k).range.toSubring with hA
  have hmemA : ∀ p : (baseField F)[X], aeval w p ∈ A := fun p =>
    Subalgebra.mem_toSubring.2 (AlgHom.mem_range_self _ p)
  set qa : A := ⟨aeval w q, hmemA q⟩
  have hI : Ideal.span ({qa} : Set A) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu
    obtain ⟨p, hp⟩ := (AlgHom.mem_range (aeval w : (baseField F)[X] →ₐ[baseField F] FunField k)).1 (Subalgebra.mem_toSubring.1 b.2)
    have h1 : aeval w (q * p) = aeval w (1 : (baseField F)[X]) := by
      rw [map_mul, map_one, hp]; exact congrArg Subtype.val hb
    have hinj := (transcendental_iff_injective).1 htr
    exact hq.not_isUnit (isUnit_iff_exists_inv.2 ⟨p, hinj h1⟩)
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨V, fun z hz => ?_, ?_, ?_⟩
  · have e : aeval w (C (⟨z, hz⟩ : baseField F)) = z := by rw [aeval_C]; rfl
    rw [← e]; exact hAV (hmemA _)
  · have e : aeval w (X : (baseField F)[X]) = w := aeval_X w
    rw [← e]; exact hAV (hmemA _)
  · exact hIV (Set.mem_image_of_mem A.subtype (Ideal.subset_span (Set.mem_singleton qa)))

 
lemma not_mem_of_dvd_denom {V : ValuationSubring (FunField k)} (hKV : ∀ z ∈ baseField F, z ∈ V)
    {w : FunField k} (hwV : w ∈ V) {q : (baseField F)[X]} (hq : Irreducible q)
    (hqV : aeval w q ∈ V.nonunits) {z : FunField k} {f g : (baseField F)[X]} (hcop : IsCoprime f g)
    (hz : z * aeval w g = aeval w f) (hdvd : q ∣ g) : z ∉ V :=
  fun h => ((mem_iff_not_dvd V hKV hwV hq ((V.mem_nonunits_iff).1 hqV) hcop hz).1 h) hdvd

 
theorem poly_of_no_finite_pole {w z : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {w} = ⊤) (htr : Transcendental (baseField F) w)
    (hno : ∀ V : ValuationSubring (FunField k), (∀ c ∈ baseField F, c ∈ V) → w ∈ V → z ∈ V) :
    ∃ P : (baseField F)[X], z = aeval w P := by
  classical
  obtain ⟨f, g, hg0, hcop, hfg⟩ := exists_coprime_ratio htop htr z
  by_cases hu : IsUnit g
  · obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 hu
    refine ⟨C r⁻¹ * f, ?_⟩
    have hr0 : algebraMap (baseField F) (FunField k) r ≠ 0 := by
      rw [Ne, map_eq_zero]; exact hr.ne_zero
    rw [aeval_C] at hfg
    rw [map_mul, aeval_C, ← hfg, map_inv₀, mul_comm z, inv_mul_cancel_left₀ hr0]
  · obtain ⟨q, hq, hqg⟩ := WfDvdMonoid.exists_irreducible_factor hu hg0
    obtain ⟨V, hKV, hwV, hqV⟩ := exists_place_of_irreducible htr hq
    exact absurd (hno V hKV hwV) (not_mem_of_dvd_denom hKV hwV hq hqV hcop hfg hqg)

 
lemma aeval_mul_inv_pow_mem {V : ValuationSubring (FunField k)} (hKV : ∀ c ∈ baseField F, c ∈ V)
    {w : FunField k} (hw0 : w ≠ 0) (hwinv : w⁻¹ ∈ V) {p : (baseField F)[X]} {n : ℕ}
    (hn : p.natDegree ≤ n) : aeval w p * w⁻¹ ^ n ∈ V := by
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hin : i ≤ n := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hn
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hin
  rw [hj, Algebra.smul_def, mul_assoc, pow_add, ← mul_assoc (w ^ i), ← mul_pow,
    mul_inv_cancel₀ hw0, one_pow, one_mul]
  exact mul_mem (hKV _ (p.coeff i).2) (pow_mem hwinv j)

 
theorem laurent_of_poles_zero_inf {w z : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {w} = ⊤) (htr : Transcendental (baseField F) w)
    (h0 : ∀ V : ValuationSubring (FunField k), (∀ c ∈ baseField F, c ∈ V) → w ∈ V → z ∉ V →
      w ∈ V.nonunits)
    (hV0 : ∃ V : ValuationSubring (FunField k), (∀ c ∈ baseField F, c ∈ V) ∧ w ∈ V.nonunits ∧ z ∉ V)
    (hVinf : ∃ V : ValuationSubring (FunField k), (∀ c ∈ baseField F, c ∈ V) ∧ w ∉ V ∧ z ∉ V) :
    ∃ (n : ℕ) (p : (baseField F)[X]), 1 ≤ n ∧ n < p.natDegree ∧ p.coeff 0 ≠ 0 ∧
      z * w ^ n = aeval w p := by
  classical
  have hw0 : w ≠ 0 := by rintro rfl; exact htr isAlgebraic_zero
  obtain ⟨f, g, hg0, hcop, hfg⟩ := exists_coprime_ratio htop htr z
  obtain ⟨g1, hg1, hXg1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg0 0
  simp only [C_0, sub_zero] at hg1 hXg1
  have hu : IsUnit g1 := by
    by_contra hu
    have hg10 : g1 ≠ 0 := by
      rintro rfl; rw [mul_zero] at hg1; exact hg0 hg1
    obtain ⟨q, hq, hqg1⟩ := WfDvdMonoid.exists_irreducible_factor hu hg10
    obtain ⟨V, hKV, hwV, hqV⟩ := exists_place_of_irreducible htr hq
    have hqg : q ∣ g := by rw [hg1]; exact dvd_mul_of_dvd_right hqg1 _
    have hzV := not_mem_of_dvd_denom hKV hwV hq hqV hcop hfg hqg
    have hwn := h0 V hKV hwV hzV
    obtain ⟨h, hh⟩ := (X_dvd_sub_C : X ∣ q - C (q.coeff 0))
    have e : algebraMap (baseField F) (FunField k) (q.coeff 0) = aeval w q - w * aeval w h := by
      have := congrArg (aeval w) hh
      rw [map_sub, aeval_C, map_mul, aeval_X] at this
      rw [← this]; ring
    have hc : algebraMap (baseField F) (FunField k) (q.coeff 0) ∈ V.nonunits := by
      rw [e]; exact sub_mem hqV (mul_mem_nonunits V hwn (aeval_mem_of_mem V hKV hwV h))
    have hc0 : q.coeff 0 = 0 := by
      by_contra hc0
      refine baseField_not_mem_nonunits hKV (q.coeff 0).2 ?_ hc
      exact fun h => hc0 (by exact_mod_cast h)
    exact hXg1 (dvd_trans (X_dvd_iff.2 hc0) hqg1)
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hu
  set n := g.rootMultiplicity 0 with hn
  have hc0 : algebraMap (baseField F) (FunField k) c ≠ 0 := by
    rw [Ne, map_eq_zero]; exact hc.ne_zero
  set p : (baseField F)[X] := C c⁻¹ * f with hp
  have hzp : z * w ^ n = aeval w p := by
    rw [hg1, map_mul, map_pow, aeval_X, aeval_C] at hfg
    rw [hp, map_mul, aeval_C, ← hfg, map_inv₀, ← mul_assoc z, mul_comm _ (algebraMap _ _ c),
      inv_mul_cancel_left₀ hc0]
  obtain ⟨V0, hK0, hw0n, hz0⟩ := hV0
  obtain ⟨Vi, hKi, hwi, hzi⟩ := hVinf
  have hn1 : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    rw [hn0, pow_zero, mul_one] at hzp
    apply hz0
    rw [hzp]
    exact aeval_mem_of_mem V0 hK0 (mem_of_mem_nonunits V0 hw0n) p
  refine ⟨n, p, hn1, ?_, ?_, hzp⟩
  · by_contra hle
    rw [not_lt] at hle
    apply hzi
    have e : z = aeval w p * w⁻¹ ^ n := by
      rw [← hzp, mul_assoc, ← mul_pow, mul_inv_cancel₀ hw0, one_pow, mul_one]
    rw [e]
    exact aeval_mul_inv_pow_mem hKi hw0
      (mem_of_mem_nonunits Vi (inv_mem_nonunits_of_not_mem Vi hwi)) hle
  · have hXg : (X : (baseField F)[X]) ∣ g := by
      rw [hg1]; exact dvd_mul_of_dvd_left (dvd_pow_self X (by omega)) _
    have hXf : ¬ (X : (baseField F)[X]) ∣ f := fun hXf => not_isUnit_X (hcop.isUnit_of_dvd' hXf hXg)
    rw [hp, coeff_C_mul]
    exact mul_ne_zero (inv_ne_zero hc.ne_zero) (fun h => hXf (X_dvd_iff.2 h))

end RationalFibre.Bridge
