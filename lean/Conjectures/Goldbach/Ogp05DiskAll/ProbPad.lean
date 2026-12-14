import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Recorded
import Conjectures.Goldbach.Ogp05DiskAll.PrimeFamily
import Conjectures.Goldbach.Ogp05DiskAll.Fresh
import Conjectures.Goldbach.Ogp00ElliottAll.Trace24

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MWalksWitnessProbabilityWeight

open Finset
open scoped Classical

lemma wordDivisorPrimeSupport_append (v w : List SignedStep) :
    wordDivisorPrimeSupport (v ++ w) =
      wordDivisorPrimeSupport v ∪ wordDivisorPrimeSupport w := by
  simp only [wordDivisorPrimeSupport, List.toFinset_append, union_biUnion]

lemma recordedWitnessWord_support {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    wordDivisorPrimeSupport (recordedWitnessWord main word) =
      wordDivisorPrimeSupport main ∪ univ.biUnion (fun j => wordDivisorPrimeSupport (word j)) := by
  rw [recordedWitnessWord, wordDivisorPrimeSupport_append]
  congr 1
  ext p
  simp only [wordDivisorPrimeSupport, mem_biUnion, List.mem_toFinset,
    List.mem_flatten, List.mem_ofFn, mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨_, ⟨i, rfl⟩, ha⟩, hp⟩
    exact ⟨i, a, ha, hp⟩
  · rintro ⟨i, a, ha, hp⟩
    exact ⟨a, ⟨word i, ⟨i, rfl⟩, ha⟩, hp⟩

lemma coordinate_reciprocal_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → G) (hinj : Function.Injective p) (Q : Finset G)
    (hcover : ∀ q ∈ Q, ∃ i, p i = q) :
    (∏ i ∈ univ.filter (fun i => p i ∈ Q), (gnorm (p i) : ℝ)⁻¹) =
      ∏ q ∈ Q, (gnorm q : ℝ)⁻¹ := by
  have he : (univ.filter (fun i => p i ∈ Q)).image p = Q := by
    ext q
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hq
      obtain ⟨i, rfl⟩ := hcover q hq
      exact ⟨i, hq, rfl⟩
  conv_rhs => rw [← he, prod_image (fun i _ j _ hij => hinj hij)]

end MWalksWitnessProbabilityWeight

section MBoundsEncodedWitnessProbability

open Finset
open scoped Classical

def WitnessRecord.Realizes {R T n : ℕ} {P Q : Finset G}
    (d : WitnessRecord n R) (e : PrimeWordEncoding R T P Q) (main : List SignedStep) : Prop :=
  e.decode.take d.1.1.val = main ∧
    e.decode = recordedWitnessWord main
      (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val) ∧
    e.weight = ∏ q ∈ wordDivisorPrimeSupport e.decode, (gnorm q : ℝ)⁻¹

end MBoundsEncodedWitnessProbability

section MBoundsPaddingWitnessProbability

open Finset
open scoped Classical

def RetainedMainTests {ι : Type*} [DecidableEq ι] (p : ι → G) (S : Finset ι)
    (h : G) (B : ℕ) (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ k : Fin main.length,
    p i ∈ ((main.get k).padding * (main.get k).tuple).primeFactors →
      (resDigit (p i) ((x i).val)) = -(gModMk (p i) ((wordDisplacement h (main.take k.val) : G)))

theorem retainedMainTests_congr {ι : Type*} [DecidableEq ι]
    (p : ι → G) (S : Finset ι) (h : G) (B : ℕ) (main : List SignedStep)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    RetainedMainTests p S h B main x ↔ RetainedMainTests p S h B main y := by
  constructor
  · intro hx i hi k hk
    rw [← hxy i hi]
    exact hx i hi k hk
  · intro hy i hi k hk
    rw [hxy i hi]
    exact hy i hi k hk

theorem tuple_weight_mul_padding_hybrid_probability_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n B : ℕ) (h : G) (p : ι → G)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (S : Finset ι) (main : List SignedStep) (word : Fin n → List SignedStep)
    (attachment : Fin n → G)
    (hS : ∀ i ∈ S, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport (recordedWitnessWord main word), ∃ i, p i = q) :
    (∏ i ∈ S, (gnorm (p i) : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).probability
        (fun x => RetainedMainTests p S h B main x ∧
          ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
            ∀ j, AttachedResiduePositiveWord p h (word j) (attachment j) B y) ≤
      ∏ q ∈ wordDivisorPrimeSupport (recordedWitnessWord main word), (gnorm q : ℝ)⁻¹ := by
  let words : Fin (n + 1) → List SignedStep := Fin.cases main word
  let atts : Fin (n + 1) → G := Fin.cases 0 attachment
  have hmono :
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).probability
        (fun x => RetainedMainTests p S h B main x ∧
          ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
            ∀ j, AttachedResiduePositiveWord p h (word j) (attachment j) B y) ≤
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).probability
        (RetainedWitnessTests p S h B words atts) := by
    apply FiniteLaw.probability_mono_of_imp
    rintro x ⟨hm, y, hy, hw⟩ i hi j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [words, atts, Fin.cases_zero, zero_add] using hm i hi
    · intro k hk
      rw [← hy i hi]
      exact hw j k i hk
  have hb := hmono.trans (retained_witness_probability_le (n + 1) B h p hp hpB S words atts)
  apply (mul_le_mul_of_nonneg_left hb (prod_nonneg (fun _ _ => by positivity))).trans_eq
  rw [main_witness_reciprocal_product]
  have hw (q : G) : (∃ j, q ∈ wordDivisorPrimeSupport (words j)) ↔
      q ∈ wordDivisorPrimeSupport (recordedWitnessWord main word) := by
    rw [recordedWitnessWord_support, mem_union, mem_biUnion]
    constructor
    · rintro ⟨j, hj⟩
      refine Fin.cases ?_ (fun i => ?_) j hj
      · exact fun hj => Or.inl hj
      · exact fun hj => Or.inr ⟨i, mem_univ _, hj⟩
    · rintro (hm | ⟨j, _, hj⟩)
      · exact ⟨0, hm⟩
      · exact ⟨j.succ, hj⟩
  have he : S ∪ univ.filter (fun i => ∃ j, p i ∈ wordDivisorPrimeSupport (words j)) =
      univ.filter (fun i => p i ∈ wordDivisorPrimeSupport (recordedWitnessWord main word)) := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, hw]
    constructor
    · rintro (hi | hi)
      · rw [recordedWitnessWord_support]
        exact mem_union_left _ (hS i hi)
      · exact hi
    · intro hi
      exact Or.inr hi
  rw [he]
  exact coordinate_reciprocal_product p hinj _ hcover

end MBoundsPaddingWitnessProbability

section MBoundsEncodedPaddingWitness

open Finset
open scoped Classical

def EncodedPaddingWitnessEvent {R T n : ℕ} {P Q : Finset G} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (d : WitnessRecord n R) (e : PrimeWordEncoding R T P Q)
    (main : List SignedStep) (p : ι → G) (B : ℕ) (h : G) (s J : ℕ)
    (supply : G → G → Prop) (x : ι → Fin B) : Prop :=
  e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
      h s J supply ∧ d.Realizes e main ∧ RetainedMainTests p S h B main x ∧
    ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
      ∀ j, AttachedResiduePositiveWord p h
        ((e.decode.drop (d.1.2.1 j).val).take (d.1.2.2 j).val)
        (wordDisplacement h (main.take (d.2 j).val)) B y

lemma EncodedPaddingWitnessEvent.congr {R T n : ℕ} {P Q : Finset G}
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : WitnessRecord n R)
    (e : PrimeWordEncoding R T P Q) (main : List SignedStep) (p : ι → G)
    (B : ℕ) (h : G) (s J : ℕ) (supply : G → G → Prop) (x z : ι → Fin B)
    (hxz : ∀ i, i ∉ S → x i = z i) :
    EncodedPaddingWitnessEvent S d e main p B h s J supply x ↔
      EncodedPaddingWitnessEvent S d e main p B h s J supply z := by
  constructor
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (retainedMainTests_congr p S h B main x z hxz).mp hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi)
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (retainedMainTests_congr p S h B main x z hxz).mpr hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi).symm

theorem encoded_padding_witness_probability_le {R T n : ℕ} {P Q : Finset G}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (d : WitnessRecord n R) (e : PrimeWordEncoding R T P Q)
    (main : List SignedStep) (p : ι → G) (hinj : Function.Injective p)
    (B : ℕ) (h : G) (s J : ℕ) (supply : G → G → Prop)
    (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (hS : ∀ i ∈ S, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport e.decode, ∃ i, p i = q) :
    (∏ i ∈ S, (gnorm (p i) : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).probability
        (EncodedPaddingWitnessEvent S d e main p B h s J supply) ≤
      if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
        h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))
  have hnonneg : 0 ≤ ∏ i ∈ S, (gnorm (p i) : ℝ)⁻¹ := by positivity
  by_cases hw : e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
      (fun i => (d.1.2.2 i).val) h s J supply
  · rw [ite_eq_left hw]
    by_cases hr : d.Realizes e main
    · have hc : ∀ q ∈ wordDivisorPrimeSupport (recordedWitnessWord main
          (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val)),
          ∃ i, p i = q := by
        simpa only [← hr.2.1] using hcover
      have hb := tuple_weight_mul_padding_hybrid_probability_le n B h p hinj hp hpB S main
        (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val)
        (fun i => wordDisplacement h (main.take (d.2 i).val)) hS hc
      have hmono := μ.probability_mono_of_imp
        (fun x (he : EncodedPaddingWitnessEvent S d e main p B h s J supply x) => he.2.2)
      apply (mul_le_mul_of_nonneg_left hmono hnonneg).trans
      simpa only [← hr.2.1, ← hr.2.2] using hb
    · have he : ∀ x, ¬EncodedPaddingWitnessEvent S d e main p B h s J supply x :=
        fun _ hx => hr hx.2.1
      simp only [FiniteLaw.probability, FiniteLaw.average, he, ite_false, mul_zero,
        sum_const_zero]
      exact e.weight_nonneg
  · rw [ite_eq_right hw]
    have he : ∀ x, ¬EncodedPaddingWitnessEvent S d e main p B h s J supply x :=
      fun _ hx => hw hx.1
    simp only [FiniteLaw.probability, FiniteLaw.average, he, ite_false, mul_zero,
      sum_const_zero, le_refl]

end MBoundsEncodedPaddingWitness

section MBoundsEncodedPaddingUnion

open Finset
open scoped Classical

theorem sum_main_encoded_padding_probability_le {R T n : ℕ} {P Q : Finset G}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : WitnessRecord n R) (e : PrimeWordEncoding R T P Q)
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → G) (hinj : Function.Injective p)
    (B : ℕ) (h : G) (s J : ℕ) (supply : G → G → Prop)
    (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport e.decode, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ wordDivisorPrimeSupport main) :
    (∑ main ∈ F, (∏ i ∈ S main, (gnorm (p i) : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).probability
        (EncodedPaddingWitnessEvent (S main) d e main p B h s J supply)) ≤
      if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
        h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))
  let g (main : List SignedStep) :=
    (∏ i ∈ S main, (gnorm (p i) : ℝ)⁻¹) *
      μ.probability (EncodedPaddingWitnessEvent (S main) d e main p B h s J supply)
  have hzero (main : List SignedStep) (hne : main ≠ e.decode.take d.1.1.val) : g main = 0 := by
    have hfalse : ∀ x, ¬EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x := by
      intro x hx
      exact hne hx.2.1.1.symm
    simp only [g, FiniteLaw.probability, FiniteLaw.average, hfalse, ite_false,
      mul_zero, sum_const_zero]
  change ∑ main ∈ F, g main ≤ _
  by_cases hm : e.decode.take d.1.1.val ∈ F
  · rw [sum_eq_single_of_mem (e.decode.take d.1.1.val) hm (fun main _ hne => hzero main hne)]
    exact encoded_padding_witness_probability_le (S _) d e _ p hinj B h s J supply hp hpB (hS _ hm) hcover
  · rw [sum_eq_zero (fun main hmain => hzero main (fun he => hm (he ▸ hmain)))]
    split_ifs
    · exact e.weight_nonneg
    · exact le_refl 0

theorem main_sum_padding_witness_union_probability_le {R T n : ℕ} {P Q : Finset G}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → G) (hinj : Function.Injective p)
    (B : ℕ) (h : G) (s J : ℕ) (supply : G → G → Prop)
    (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (hP : ∀ q ∈ P, IsPrimaryPrime q) (hQ : ∀ q ∈ Q, IsPrimaryPrime q)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ wordDivisorPrimeSupport main) :
    (∑ main ∈ F, (∏ i ∈ S main, (gnorm (p i) : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).probability
        (fun x => ∃ d : WitnessRecord n R, ∃ e : PrimeWordEncoding R T P Q,
          EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x)) ≤
      ∑ d : WitnessRecord n R, ∑ e : PrimeWordEncoding R T P Q,
        if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
          h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))
  calc
    _ ≤ ∑ main ∈ F, ∑ d : WitnessRecord n R, ∑ e : PrimeWordEncoding R T P Q,
        (∏ i ∈ S main, (gnorm (p i) : ℝ)⁻¹) *
          μ.probability (EncodedPaddingWitnessEvent (S main) d e main p B h s J supply) := by
      apply sum_le_sum
      intro main _
      simp only [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => by positivity))
      apply (μ.probability_exists_le _).trans
      exact sum_le_sum (fun d _ => μ.probability_exists_le _)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro d _
      rw [sum_comm]
      apply sum_le_sum
      intro e _
      exact sum_main_encoded_padding_probability_le d e F S p hinj B h s J supply hp hpB
        (fun q hq => hcover q (e.divisor_support_subset hP hQ hq)) hS

end MBoundsEncodedPaddingUnion

section MBoundsBoundedPaddingUnion

open Finset
open scoped Classical

theorem main_sum_bounded_padding_union_probability_le {D n : ℕ} (T : ℕ → ℕ) {P Q : Finset G}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → G) (hinj : Function.Injective p)
    (B : ℕ) (h : G) (s J : ℕ) (supply : G → G → Prop)
    (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (hP : ∀ q ∈ P, IsPrimaryPrime q) (hQ : ∀ q ∈ Q, IsPrimaryPrime q)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ wordDivisorPrimeSupport main) :
    (∑ main ∈ F, (∏ i ∈ S main, (gnorm (p i) : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).probability
        (fun x => ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
          ∃ e : PrimeWordEncoding R.val (T R.val) P Q,
            EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x)) ≤
      ∑ R : Fin (D + 1), ∑ d : WitnessRecord n R.val,
        ∑ e : PrimeWordEncoding R.val (T R.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
            h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))
  calc
    _ ≤ ∑ main ∈ F, ∑ R : Fin (D + 1),
        (∏ i ∈ S main, (gnorm (p i) : ℝ)⁻¹) * μ.probability
          (fun x => ∃ d : WitnessRecord n R.val, ∃ e : PrimeWordEncoding R.val (T R.val) P Q,
            EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x) := by
      apply sum_le_sum
      intro main _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (μ.probability_exists_le _)
        (prod_nonneg (fun _ _ => by positivity))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro R _
      exact main_sum_padding_witness_union_probability_le F S p hinj B h s J supply hp hpB hP hQ hcover hS

theorem weighted_supported_padding_averages_le_catalog {D n : ℕ} (T : ℕ → ℕ) {P Q : Finset G}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → G) (hinj : Function.Injective p)
    (B : ℕ) (h : G) (s J : ℕ) (supply : G → G → Prop)
    (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (hP : ∀ q ∈ P, IsPrimaryPrime q) (hQ : ∀ q ∈ Q, IsPrimaryPrime q)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ wordDivisorPrimeSupport main)
    (f : List SignedStep → (ι → Fin B) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ main ∈ F, ∀ x, |f main x| ≤ C)
    (hsupport : ∀ main ∈ F, ∀ x, f main x ≠ 0 →
      ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
        ∃ e : PrimeWordEncoding R.val (T R.val) P Q,
          EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x) :
    (∑ main ∈ F, (∏ i ∈ S main, (gnorm (p i) : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
        (fun x => |f main x|)) ≤
      C * ∑ R : Fin (D + 1), ∑ d : WitnessRecord n R.val,
        ∑ e : PrimeWordEncoding R.val (T R.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
            h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))
  let E (main : List SignedStep) (x : ι → Fin B) :=
    ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
      ∃ e : PrimeWordEncoding R.val (T R.val) P Q, EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x
  calc
    _ ≤ ∑ main ∈ F, (∏ i ∈ S main, (gnorm (p i) : ℝ)⁻¹) *
        (C * μ.probability (E main)) := by
      apply sum_le_sum
      intro main hm
      exact mul_le_mul_of_nonneg_left
        (μ.average_abs_le_support (f main) (E main) C (hf main hm) (hsupport main hm))
        (prod_nonneg (fun _ _ => by positivity))
    _ = C * ∑ main ∈ F, (∏ i ∈ S main, (gnorm (p i) : ℝ)⁻¹) *
        μ.probability (E main) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro main _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (main_sum_bounded_padding_union_probability_le T F S p hinj B h s J supply hp hpB hP hQ hcover hS) hC

end MBoundsBoundedPaddingUnion
