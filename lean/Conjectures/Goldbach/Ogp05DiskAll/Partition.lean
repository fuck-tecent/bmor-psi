import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Forest
import Conjectures.Goldbach.Ogp00ElliottAll.Trace25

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

section MWalksProhibitedSingletonCatalog

open Finset
open scoped Classical

theorem prohibited_singleton_words_le_catalog {h : G} {J M : ℕ} {τ : Type*} [Fintype τ]
    (data : ProhibitedPrimeFamily h J M) (B s n D : ℕ)
    (F : Finset (List SignedStep))
    (label : List SignedStep → τ → ↥(data.P ∪ data.Q))
    (target : List SignedStep → τ → Fin B) (base : ↥(data.P ∪ data.Q) → Fin B)
    (R : List SignedStep → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (C : List SignedStep → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (htarget : ∀ main ∈ F, ∀ t, (target main t).val < gnorm (label main t).val)
    (hR : ∀ main ∈ F, ∀ x, 0 ≤ R main x)
    (hRC : ∀ main ∈ F, ∀ x, R main x ≤ C main)
    (hC : ∀ main ∈ F, 0 ≤ C main)
    (hcost : ∀ main ∈ F,
      C main * 2 ^ (Fintype.card τ + (singletonLabels (label main)).card) ≤ A)
    (hRdep : ∀ main ∈ F, ∀ x y,
      (∀ i, i ∉ univ.image (label main) → x i = y i) → R main x = R main y)
    (hseen : ∀ main ∈ F, ∀ i ∈ univ.image (label main), i.val ∈ wordDivisorPrimeSupport main)
    (hlabelP : ∀ main ∈ F, ∀ i ∈ univ.image (label main), i.val ∈ data.P)
    (hmainpairs : ∀ main ∈ F, ∀ t ∈ main, (t.tuple, t.padding) ∈ data.pairs)
    (htupleCover : ∀ main ∈ F, ∀ (k : Fin main.length) (i : ↥(data.P ∪ data.Q)),
      i.val ∈ (main.get k).tuple.primeFactors → i ∈ univ.image (label main))
    (position : ∀ main, singletonLabels (label main) → ℕ)
    (hposition : ∀ main ∈ F, ∀ i : singletonLabels (label main), ∀ v,
      TuplePrimeAt main i.val v → v = position main i)
    (hD : ∀ main ∈ F, main.length + n * s ≤ D)
    (hn : ∀ main ∈ F, n * (s * J) < (singletonLabels (label main)).card) :
    (∑ main ∈ F,
      |(data.residueLaw B hB).average (fun x =>
        paddingWeightedFunction (fun p : ↥(data.P ∪ data.Q) => p.val) h B main (R main) x *
        (∏ t, ((if x (label main t) = target main t then (1 : ℝ) else 0) -
          (gnorm (label main t).val : ℝ)⁻¹)) * attachedCatalogAvoidance data s B D main x)|) ≤
      A * ∑ r : Fin (D + 1), ∑ d : WitnessRecord n r.val,
        ∑ e : PrimeWordEncoding r.val (r.val * (J + M)) data.P data.Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
            (fun i => (d.1.2.2 i).val) h s J (fun d q => (d, q) ∈ data.pairs)
          then e.weight else 0 := by
  let p : ↥(data.P ∪ data.Q) → G := Subtype.val
  let R' (main : List SignedStep) := paddingWeightedFunction p h B main (R main)
  let word (_main : List SignedStep) (a : Fin (D + 1) × ProhibitedCatalog data.pairs h s) :=
    decodeStepWord a.2.val
  let attachment (main : List SignedStep) (a : Fin (D + 1) × ProhibitedCatalog data.pairs h s) :=
    min a.1.val main.length
  have hsingle (main : List SignedStep) (hm : main ∈ F)
      (i : ↥(data.P ∪ data.Q)) (hi : i ∈ singletonLabels (label main)) : i.val ∈ data.P := by
    obtain ⟨t, ht⟩ := singleton_occurrence_exists (label main) ⟨i, hi⟩
    exact hlabelP main hm i (mem_image.mpr ⟨t, mem_univ _, ht⟩)
  apply singleton_centered_words_le_catalog p data.prime Subtype.val_injective B h s J n M D
    data.P data.Q (fun d q => (d, q) ∈ data.pairs) F label target base R' word attachment C A hA
    (fun i => hB i.val i.property) data.primeP data.primeQ data.disjoint
    (fun q hq => ⟨⟨q, hq⟩, rfl⟩) htarget
    (fun main hm => paddingWeightedFunction_nonneg p h B main (R main) (hR main hm))
    (fun main hm => paddingWeightedFunction_le p h B main (R main) (C main)
      (hC main hm) (hRC main hm)) hC hcost ?_ hseen
    (fun _ _ a => Nat.min_le_right a.1.val _) (fun _ _ a => a.2.property)
    (fun _ _ a => a.2.property.1.2.1)
    (fun _ _ a => data.catalog_whole_squarefree s a.2)
    (fun _ _ a => data.catalog_tuple_card s a.2)
    (fun _ _ a => data.catalog_prime_support s a.2)
    (fun main hm i hi a => data.catalog_padding_excluded s a.2 i.val (hsingle main hm i hi))
    (fun _ _ a q hq => ⟨⟨q, data.support_subset s a.2 hq⟩, rfl⟩)
    position hposition ?_ ?_ (fun _ _ a => data.catalog_admissible s a.2) hD hn
  · intro main hm x y hxy
    apply paddingWeightedFunction_invariant p (univ.image (label main)) h B main (R main)
      _ (hRdep main hm) x y hxy
    intro k i hi his
    have hq := data.padding_pool _ (hmainpairs main hm _ (List.get_mem main k)) hi
    exact disjoint_left.mp data.disjoint (hlabelP main hm i his) hq
  · intro main hm x hx
    exact paddingWeightedFunction_retained p (univ.image (label main)) h B main (R main) x
      (fun t ht => (data.padding_squarefree _ (hmainpairs main hm t ht)).ne_zero)
      (fun t ht => (data.tuple_squarefree _ (hmainpairs main hm t ht)).ne_zero)
      (htupleCover main hm) hx
  · intro main hm t ht
    have ht' := hmainpairs main hm t ht
    exact ⟨data.tuple_squarefree _ ht', data.padding_squarefree _ ht',
      (data.tuple_card _ ht').le, data.padding_card _ ht', data.tuple_pool _ ht',
      data.padding_pool _ ht'⟩

end MWalksProhibitedSingletonCatalog

section MWalksProhibitedTraceTerms

open Finset
open scoped Classical

noncomputable def prohibitedCenteredAverage {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) : ℝ :=
  (data.residueLaw B hB).average (fun x => weight x * (∏ t,
    ((if ((label t).val : G) ∣ liftDigit (label t).val (x (label t)).val + wordDisplacement h (word.take t.1.val)
      then (1 : ℝ) else 0) - (gnorm (label t).val : ℝ)⁻¹)) *
        attachedCatalogAvoidance data s B D word x)

noncomputable def prohibitedDesignatedTerm {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) : ℝ :=
  if LitConsistent (nonsingletonSlots label \ U) label (tupleForcedTarget data hB word label) then
    designatedReciprocal (fun p : ↥(data.P ∪ data.Q) => gnorm p.val)
      (singletonLabels label) (nonsingletonSlots label \ U) U label *
        (data.residueLaw B hB).average
          (fun x => weight x * |prohibitedWordDifference data hB s D word label base U x|)
  else 0

lemma prohibitedDesignatedTerm_nonneg {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (U : Finset (Fin R × Fin J)) :
    0 ≤ prohibitedDesignatedTerm data hB s D word label base weight U := by
  unfold prohibitedDesignatedTerm
  split_ifs
  · apply mul_nonneg
    · unfold designatedReciprocal
      positivity
    · exact (data.residueLaw B hB).average_nonneg (fun x => mul_nonneg (hw x) (abs_nonneg _))
  · exact le_rfl

theorem prohibited_centering_bound {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (hdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → weight x = weight y) :
    |prohibitedCenteredAverage data hB s D word label weight| ≤
      ∑ U ∈ (nonsingletonSlots label).powerset,
        prohibitedDesignatedTerm data hB s D word label base weight U := by
  have hb := uniform_weighted_centered_word_majorant B
    (fun p : ↥(data.P ∪ data.Q) => p.val) (fun p => (data.prime p).pos)
    (fun p => hB _ p.property) label (tupleForcedTarget data hB word label) base
    (fun t => forcedResidue_lt B (label t).val (data.prime _).pos
      (hB _ (label t).property) (wordDisplacement h (word.take t.1.val)))
    weight (attachedCatalogAvoidance data s B D word) hw hdep
  unfold prohibitedCenteredAverage
  change |(FiniteLaw.independent _).average _| ≤ _
  rw [uniform_weighted_divisor_word_average B
    (fun p : ↥(data.P ∪ data.Q) => p.val) (fun p => (data.prime p).pos)
    (fun p => hB _ p.property) label
    (fun t => wordDisplacement h (word.take t.1.val)) weight
    (attachedCatalogAvoidance data s B D word)]
  apply hb.trans_eq
  apply sum_congr rfl
  intro U _
  unfold prohibitedDesignatedTerm prohibitedWordDifference
  simp only [designation_sdiff_decidable (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin R × Fin J))]
  rfl

end MWalksProhibitedTraceTerms

section MBoundsTraceClassPartition

open Finset
open scoped Classical

theorem prohibited_trace_class_bound {α : Type*} {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hdep : ∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) →
      weight a x = weight a y)
    (Smax Umax : ℕ) (rankBad : α → Finset (Fin R × Fin J) → Prop) :
    (∑ a ∈ F, |prohibitedCenteredAverage data hB s D (word a) (label a) (weight a)|) ≤
      (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card),
        |prohibitedCenteredAverage data hB s D (word a) (label a) (weight a)|) +
      (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
        ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (fun U => Umax < U.card),
          prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) +
      (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
        ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
          (fun U => U.card ≤ Umax ∧ rankBad a U),
          prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) +
      (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
        ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
          (fun U => U.card ≤ Umax ∧ ¬rankBad a U),
          prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) := by
  let A (a : α) := |prohibitedCenteredAverage data hB s D (word a) (label a) (weight a)|
  let T (a : α) (U : Finset (Fin R × Fin J)) :=
    prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U
  have hp (a : α) : (∑ U ∈ (nonsingletonSlots (label a)).powerset, T a U) =
      (∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (fun U => Umax < U.card), T a U) +
      (∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ rankBad a U), T a U) +
      (∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ ¬rankBad a U), T a U) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro U _
    by_cases hu : Umax < U.card <;> by_cases hr : rankBad a U
    · simp [hu, Nat.not_le.mpr hu]
    · simp [hu, Nat.not_le.mpr hu]
    · simp [hu, Nat.le_of_not_gt hu, hr]
    · simp [hu, Nat.le_of_not_gt hu, hr]
  change (∑ a ∈ F, A a) ≤ _
  calc
    _ = (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card), A a) +
        (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax), A a) := by
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      by_cases ha : Smax < (singletonLabels (label a)).card
      · simp [ha, Nat.not_le.mpr ha]
      · simp [ha, Nat.le_of_not_gt ha]
    _ ≤ (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card), A a) +
        (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
          ∑ U ∈ (nonsingletonSlots (label a)).powerset, T a U) := by
      apply add_le_add_right
      apply sum_le_sum
      intro a ha
      exact prohibited_centering_bound data hB s D (word a) (label a) base
        (weight a) (hw a (mem_filter.mp ha).1) (hdep a (mem_filter.mp ha).1)
    _ = _ := by
      simp_rw [hp, sum_add_distrib]
      ring

end MBoundsTraceClassPartition
