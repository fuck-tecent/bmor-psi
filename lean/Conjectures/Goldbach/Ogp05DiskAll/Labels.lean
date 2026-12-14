import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.DecayWeighted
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

theorem uniform_weighted_centered_word_envelope {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → G) (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < gnorm (p (label t)))
    (R Gfun : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x)
    (hRdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → R x = R y) :
    |(FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
      (fun x => R x * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (gnorm (p (label t)) : ℝ)⁻¹)) * Gfun x)| ≤
      (∏ i ∈ univ.image label, (gnorm (p i) : ℝ)⁻¹) *
        (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
          (centeredWordEnvelope label target base R Gfun) := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))
  apply (uniform_weighted_centered_word_majorant B p hp hpB label target base
    htarget R Gfun hR hRdep).trans
  calc
    _ ≤ ∑ U ∈ (nonsingletonSlots label).powerset,
        (∏ i ∈ univ.image label, (gnorm (p i) : ℝ)⁻¹) * μ.average
          (fun x => if LitConsistent (nonsingletonSlots label \ U) label target then
            R x * |selectedMixedDifference (singletonLabels label)
              (singletonTarget label target base)
              (fun y => Gfun (forceCoordinates ((nonsingletonSlots label \ U).image label)
                (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|
          else 0) := by
      apply sum_le_sum
      intro U hU
      split_ifs
      · apply mul_le_mul_of_nonneg_right
        · simpa only [inv_one, one_pow, mul_one] using
            full_word_designated_reciprocal_bound label U (mem_powerset.mp hU) (fun i => gnorm (p i)) 1
              (by norm_num) (fun i => by exact_mod_cast hp i)
        · exact μ.average_nonneg (fun x => mul_nonneg (hR x) (abs_nonneg _))
      · simp only [FiniteLaw.average_const, mul_zero, le_refl]
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simp only [centeredWordEnvelope, FiniteLaw.average, mul_sum]
      rw [sum_comm]

section MBoundsCenteredWitnessCatalog

open Finset
open scoped Classical

theorem centered_words_le_witness_catalog {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι] {D n : ℕ} (slots : ℕ → ℕ)
    (P Q : Finset G) (F : Finset (List SignedStep))
    (p : ι → G) (hinj : Function.Injective p) (B : ℕ) (h : G) (s J : ℕ)
    (supply : G → G → Prop) (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (hP : ∀ q ∈ P, IsPrimaryPrime q) (hQ : ∀ q ∈ Q, IsPrimaryPrime q)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (label : List SignedStep → τ → ι) (target : List SignedStep → τ → Fin B)
    (base : ι → Fin B) (R Gfun : List SignedStep → (ι → Fin B) → ℝ)
    (C : List SignedStep → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (htarget : ∀ main ∈ F, ∀ t, (target main t).val < gnorm (p (label main t)))
    (hR : ∀ main ∈ F, ∀ x, 0 ≤ R main x)
    (hRC : ∀ main ∈ F, ∀ x, R main x ≤ C main)
    (hC : ∀ main ∈ F, 0 ≤ C main)
    (hG : ∀ main ∈ F, ∀ x, |Gfun main x| ≤ 1)
    (hcost : ∀ main ∈ F,
      C main * 2 ^ (Fintype.card τ + (singletonLabels (label main)).card) ≤ K)
    (hRdep : ∀ main ∈ F, ∀ x y,
      (∀ i, i ∉ univ.image (label main) → x i = y i) → R main x = R main y)
    (hS : ∀ main ∈ F, ∀ i ∈ univ.image (label main), p i ∈ wordDivisorPrimeSupport main)
    (hsupport : ∀ main ∈ F, ∀ x,
      centeredWordEnvelope (label main) (target main) base (R main) (Gfun main) x ≠ 0 →
      ∃ r : Fin (D + 1), ∃ d : WitnessRecord n r.val,
        ∃ e : PrimeWordEncoding r.val (slots r.val) P Q,
          EncodedPaddingWitnessEvent (univ.image (label main)) d e main p B h s J supply x) :
    (∑ main ∈ F,
      |(FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
        (fun x => R main x * (∏ t,
          ((if x (label main t) = target main t then (1 : ℝ) else 0) -
            (gnorm (p (label main t)) : ℝ)⁻¹)) * Gfun main x)|) ≤
      K * ∑ r : Fin (D + 1), ∑ d : WitnessRecord n r.val,
        ∑ e : PrimeWordEncoding r.val (slots r.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
            (fun i => (d.1.2.2 i).val) h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))
  let envelope (main : List SignedStep) :=
    centeredWordEnvelope (label main) (target main) base (R main) (Gfun main)
  calc
    _ ≤ ∑ main ∈ F, (∏ i ∈ univ.image (label main), (gnorm (p i) : ℝ)⁻¹) *
        μ.average (fun x => |envelope main x|) := by
      apply sum_le_sum
      intro main hm
      have hb := uniform_weighted_centered_word_envelope B p hp hpB (label main)
        (target main) base (htarget main hm) (R main) (Gfun main) (hR main hm) (hRdep main hm)
      have he : (fun x => |envelope main x|) = envelope main := by
        funext x
        exact abs_of_nonneg (centeredWordEnvelope_nonneg _ _ _ _ _ (hR main hm) x)
      rw [he]
      exact hb
    _ ≤ _ := by
      apply weighted_supported_padding_averages_le_catalog slots F
        (fun main => univ.image (label main)) p hinj B h s J supply hp hpB hP hQ
        hcover hS envelope K hK _ hsupport
      intro main hm x
      rw [abs_of_nonneg (centeredWordEnvelope_nonneg _ _ _ _ _ (hR main hm) x)]
      exact (centeredWordEnvelope_le (label main) (target main) base (R main) (Gfun main)
        (C main) (hC main hm) (hRC main hm) (hG main hm) x).trans (hcost main hm)

end MBoundsCenteredWitnessCatalog

section MWalksTupleResidueLabels

open Finset
open scoped Classical

lemma tuple_label_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset G} (w : ColumnPrimeAssignment J R P)
    (p : ι → G) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) (c : ι) :
    c ∈ univ.image label ↔ p c ∈ tuplePrimeSupport w := by
  rw [mem_tuplePrimeSupport]
  constructor
  · rintro hc
    obtain ⟨⟨i, j⟩, _, hc⟩ := mem_image.mp hc
    exact ⟨j, i, (hlabel i j).symm.trans (congrArg p hc)⟩
  · rintro ⟨j, i, hi⟩
    exact mem_image.mpr ⟨(i, j), mem_univ _, hinj ((hlabel i j).trans hi)⟩

end MWalksTupleResidueLabels

section MBoundsAmbientTupleLabels

open Finset
open scoped Classical

lemma columnPrimeValue_injective {J : ℕ} {P : Fin J → Finset G}
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun c : (j : Fin J) × P j => c.2.val) := by
  rintro ⟨j, p⟩ ⟨l, q⟩ hpq
  change p.val = q.val at hpq
  have hjl : j = l := by
    by_contra hne
    exact disjoint_left.mp (hdisjoint j l (Ne.symm hne)) p.property (hpq.symm ▸ q.property)
  subst l
  exact congrArg (Sigma.mk j) (Subtype.ext hpq)

lemma tuple_label_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset G} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → G) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) (t u : Fin R × Fin J) :
    label t = label u ↔ tupleSlotLabel w t = tupleSlotLabel w u := by
  rw [← hinj.eq_iff, ← (columnPrimeValue_injective hdisjoint).eq_iff]
  change p (label t) = p (label u) ↔ (w t.2 t.1).val = (w u.2 u.1).val
  rw [show p (label t) = (w t.2 t.1).val from hlabel t.1 t.2,
    show p (label u) = (w u.2 u.1).val from hlabel u.1 u.2]

lemma tuple_label_singletonSlots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset G} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → G) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    singletonSlots label = singletonSlots (tupleSlotLabel w) := by
  have he (t : Fin R × Fin J) : labelOccurrences label (label t) =
      labelOccurrences (tupleSlotLabel w) (tupleSlotLabel w t) := by
    ext u
    simp only [labelOccurrences, mem_filter, mem_univ, true_and]
    exact tuple_label_eq_iff w hdisjoint p hinj label hlabel u t
  ext t
  simp only [singletonSlots, singletonLabels, mem_filter, mem_univ, true_and, he]

lemma tuple_label_singleton_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset G} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → G) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    (singletonLabels label).card = columnSingletonCount w := by
  calc
    _ = (singletonSlots label).card := (singleton_slot_count label).symm
    _ = (singletonSlots (tupleSlotLabel w)).card :=
      congrArg Finset.card (tuple_label_singletonSlots w hdisjoint p hinj label hlabel)
    _ = _ := (singleton_slot_count (tupleSlotLabel w)).trans (tupleSlotLabel_singletons w)

lemma tuple_label_perfectRows {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset G} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → G) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) (U : Finset (Fin R × Fin J)) :
    perfectRows label U = perfectRows (tupleSlotLabel w) U := by
  simp only [perfectRows, tuple_label_singletonSlots w hdisjoint p hinj label hlabel]

lemma tuple_label_reciprocal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset G} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → G) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    (∏ i ∈ univ.image label, (gnorm (p i) : ℝ)⁻¹) = columnReciprocalWeight w := by
  have he : (univ.image label).image p = tuplePrimeSupport w := by
    ext q
    simp only [mem_image, mem_univ, true_and, mem_tuplePrimeSupport]
    constructor
    · rintro ⟨i, ⟨t, rfl⟩, rfl⟩
      exact ⟨t.2, t.1, (hlabel t.1 t.2).symm⟩
    · rintro ⟨j, i, rfl⟩
      exact ⟨label (i, j), ⟨(i, j), rfl⟩, hlabel i j⟩
  rw [← tuplePrimeSupport_reciprocal w hdisjoint, ← he]
  exact (prod_image (g := p) (f := fun q : G => (gnorm q : ℝ)⁻¹)
    (fun _ _ _ _ h => hinj h)).symm

theorem designatedReciprocal_le_tuple {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset G} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → G) (hinj : Function.Injective p) (hp : ∀ i, 0 < gnorm (p i))
    (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val)
    (U : Finset (Fin R × Fin J)) (hU : U ⊆ nonsingletonSlots label) :
    designatedReciprocal (fun i => gnorm (p i)) (singletonLabels label) (nonsingletonSlots label \ U) U label ≤
      columnReciprocalWeight w := by
  have hb := full_word_designated_reciprocal_bound label U hU (fun i => gnorm (p i)) 1
    (by norm_num) (fun i => by exact_mod_cast hp i)
  rw [designation_sdiff_decidable (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin R × Fin J)) _ _] at hb
  simpa only [inv_one, one_pow, mul_one, tuple_label_reciprocal w hdisjoint p hinj label hlabel]
    using hb

end MBoundsAmbientTupleLabels

section MBoundsSuppliedTupleWords

open Finset
open scoped Classical

lemma columnTupleWord_pairs {h : G} {J M R : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → G)
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs) :
    ∀ a ∈ columnTupleWord w forward padding, (a.tuple, a.padding) ∈ data.pairs := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hpairs i

lemma ProhibitedPrimeFamily.supplied_word_support_subset {h : G} {J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (word : List SignedStep)
    (hpairs : ∀ a ∈ word, (a.tuple, a.padding) ∈ data.pairs) :
    wordDivisorPrimeSupport word ⊆ data.P ∪ data.Q := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
  have hpair := hpairs a (List.mem_toFinset.mp ha)
  rw [primeFactors_mul (data.padding_squarefree _ hpair).ne_zero
    (data.tuple_squarefree _ hpair).ne_zero, mem_union] at hpa
  rcases hpa with hp | hp
  · exact mem_union_right _ (data.padding_pool _ hpair hp)
  · exact mem_union_left _ (data.tuple_pool _ hpair hp)

lemma supplied_tuple_support {h : G} {J M R : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (padding : Fin R → G) (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    tuplePrimeSupport w ⊆ data.P ∧ paddingPrimeSupport padding ⊆ data.Q := by
  constructor
  · intro p hp
    obtain ⟨j, i, rfl⟩ := (mem_tuplePrimeSupport w p).mp hp
    apply data.tuple_pool _ (hpairs i)
    rw [columnTuple_primeFactors w i hprime hdisjoint]
    exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
  · intro p hp
    obtain ⟨i, _, hp⟩ := mem_biUnion.mp hp
    exact data.padding_pool _ (hpairs i) hp

lemma supplied_tuple_padding_disjoint {h : G} {J M R : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (padding : Fin R → G) (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Disjoint (tuplePrimeSupport w) (paddingPrimeSupport padding) := by
  have hs := supplied_tuple_support data w padding hpairs hprime hdisjoint
  exact data.disjoint.mono hs.1 hs.2

lemma supplied_tuple_label_seen {h : G} {J M R : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → G)
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) :
    ∀ i ∈ univ.image label, i.val ∈ wordDivisorPrimeSupport (columnTupleWord w forward padding) := by
  intro i hi
  rw [tupleWord_primeSupport w forward padding hprime hdisjoint
    (fun i => (data.padding_squarefree _ (hpairs i)).ne_zero)]
  exact mem_union_left _ ((tuple_label_support w Subtype.val Subtype.val_injective label hlabel i).mp hi)

lemma supplied_tuple_label_cover {h : G} {J M R : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) :
    ∀ (k : Fin (columnTupleWord w forward padding).length) (p : ↥(data.P ∪ data.Q)),
      p.val ∈ ((columnTupleWord w forward padding).get k).tuple.primeFactors →
        p ∈ univ.image label := by
  intro k p hp
  have hk : k.val < R := by simpa only [columnTupleWord, List.length_ofFn] using k.isLt
  let i : Fin R := ⟨k.val, hk⟩
  have hi : ((columnTupleWord w forward padding).get k).tuple = columnTuple w i := by
    change ((List.ofFn (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)))[k.val]).tuple = _
    simp only [List.getElem_ofFn]
    rfl
  rw [hi, columnTuple_primeFactors w i hprime hdisjoint] at hp
  obtain ⟨j, _, hj⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨(i, j), mem_univ _, Subtype.ext ((hlabel i j).trans hj)⟩

theorem supplied_tuple_padding_retained {h : G} {J M R B : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → G)
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : MainPaddingTests Subtype.val h B (columnTupleWord w forward padding) x) :
    RetainedMainTests Subtype.val (univ.image label) h B (columnTupleWord w forward padding) x := by
  apply mainPaddingTests_retained Subtype.val (univ.image label) h B
    (columnTupleWord w forward padding) x
    (fun a ha => (data.padding_squarefree _
      (columnTupleWord_pairs data w forward padding hpairs a ha)).ne_zero)
    (fun a ha => (data.tuple_squarefree _
      (columnTupleWord_pairs data w forward padding hpairs a ha)).ne_zero)
    (supplied_tuple_label_cover data w forward padding hprime hdisjoint label hlabel) hx

end MBoundsSuppliedTupleWords

section MBoundsNumericalTupleLabels

open Finset
open scoped Classical

lemma ofFn_step_get {R : ℕ} (step : Fin R → SignedStep) (k : Fin (List.ofFn step).length) :
    (List.ofFn step).get k = step ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩ := by
  change (List.ofFn step)[k.val] = _
  simp only [List.getElem_ofFn]

lemma numerical_label_cover {h : G} {J M R : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ k : Fin (List.ofFn step).length, ∀ p : ↥(data.P ∪ data.Q),
      p.val ∈ ((List.ofFn step).get k).tuple.primeFactors → p ∈ univ.image label := by
  intro k p hp
  rw [ofFn_step_get, hlabel] at hp
  obtain ⟨j, _, hj⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨(_, j), mem_univ _, Subtype.ext hj⟩

lemma numerical_label_pool {h : G} {J M R : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ p ∈ univ.image label, p.val ∈ data.P := by
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hp
  apply data.tuple_pool _ (hpairs i)
  rw [hlabel]
  exact mem_image.mpr ⟨j, mem_univ _, rfl⟩

lemma numerical_word_pairs {h : G} {J M R : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep)
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs) :
    ∀ a ∈ List.ofFn step, (a.tuple, a.padding) ∈ data.pairs := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hpairs i

lemma numerical_label_seen {h : G} {J M R : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ p ∈ univ.image label, p.val ∈ wordDivisorPrimeSupport (List.ofFn step) := by
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hp
  apply mem_biUnion.mpr
  refine ⟨step i, List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
  rw [primeFactors_mul (data.padding_squarefree _ (hpairs i)).ne_zero
    (data.tuple_squarefree _ (hpairs i)).ne_zero]
  apply mem_union_right
  rw [hlabel]
  exact mem_image.mpr ⟨j, mem_univ _, rfl⟩

lemma numerical_padding_retained {h : G} {J M R B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val))
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : MainPaddingTests Subtype.val h B (List.ofFn step) x) :
    RetainedMainTests Subtype.val (univ.image label) h B (List.ofFn step) x := by
  apply mainPaddingTests_retained Subtype.val _ h B (List.ofFn step) x
    (fun a ha => (data.padding_squarefree _ (numerical_word_pairs data step hpairs a ha)).ne_zero)
    (fun a ha => (data.tuple_squarefree _ (numerical_word_pairs data step hpairs a ha)).ne_zero)
    (numerical_label_cover data step label hlabel) hx

lemma numerical_singleton_position {h : G} {J M R : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val))
    (c : singletonLabels label) (v : ℕ)
    (hv : TuplePrimeAt (List.ofFn step) c.val.val v) :
    v = (singletonRepresentative label c).1.val := by
  have hvR : v < R := by simpa only [List.length_ofFn] using hv.index_lt
  let i : Fin R := ⟨v, hvR⟩
  have hd := ((tuplePrimeAt_iff_getElem _ _ _ hv.index_lt).mp hv).2
  have hd' : c.val.val ∣ (step i).tuple := by
    simpa only [List.getElem_ofFn] using hd
  have hm : c.val.val ∈ (step i).tuple.primeFactors :=
    mem_primeFactors.mpr ⟨hv.1, hd', (data.tuple_squarefree _ (hpairs i)).ne_zero⟩
  rw [hlabel] at hm
  obtain ⟨j, _, hj⟩ := mem_image.mp hm
  have he : label (i, j) = c.val := Subtype.ext hj
  exact congrArg (fun t : Fin R × Fin J => t.1.val)
    (singleton_occurrence_unique label c (i, j) he)

end MBoundsNumericalTupleLabels
