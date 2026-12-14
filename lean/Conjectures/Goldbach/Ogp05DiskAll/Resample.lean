import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.MetaWitness
import Conjectures.Goldbach.Ogp05DiskAll.Fresh
import Conjectures.Goldbach.Ogp05DiskAll.StepCode
import Conjectures.Goldbach.Ogp00ElliottAll.Trace21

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

section MWalksWordResampling

open Finset

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

structure PatternEquiv (w v : LabeledPrimeWord ι) where
  index : Fin w.word.length ≃ Fin v.word.length
  index_val : ∀ i, (index i).val = i.val
  monomial : ∀ h i, v.monomial h (index i) = w.monomial h i

omit [DecidableEq ι] in
lemma PatternEquiv.interval {w v : LabeledPrimeWord ι} (e : PatternEquiv w v)
    (h : G) (a b : ℕ) (i : Fin w.word.length) :
    v.intervalRelation h a b (e.index i) = w.intervalRelation h a b i := by
  simp only [intervalRelation, e.index_val, e.monomial]

def resample (w : LabeledPrimeWord ι) (value : ι → G) : LabeledPrimeWord ι where
  word := List.ofFn (fun i : Fin w.word.length =>
    ⟨(w.word[i.val]'i.isLt).forward, ∏ z ∈ w.labels i, value z,
      (w.word[i.val]'i.isLt).padding⟩)
  labels i := w.labels ⟨i.val, by simpa using i.isLt⟩

omit [DecidableEq ι] in
@[simp] lemma resample_length (w : LabeledPrimeWord ι) (value : ι → G) :
    (w.resample value).word.length = w.word.length := by
  simp [resample]

omit [DecidableEq ι] in
lemma resample_realizes (w : LabeledPrimeWord ι) (value : ι → G) :
    (w.resample value).Realizes value := by
  intro i
  simp [resample, List.getElem_ofFn]

def resamplePattern (w : LabeledPrimeWord ι) (value : ι → G) :
    PatternEquiv w (w.resample value) where
  index := finCongr (w.resample_length value).symm
  index_val _ := rfl
  monomial h i := by
    simp only [monomial, resample, List.getElem_ofFn]
    rfl

end LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

def comparisonIndexEquiv {main wi wj main' wi' wj' : LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hi : LabeledPrimeWord.PatternEquiv wi wi')
    (hj : LabeledPrimeWord.PatternEquiv wj wj') :
    (Fin main.word.length ⊕ (Fin wi.word.length ⊕ Fin wj.word.length)) ≃
      (Fin main'.word.length ⊕ (Fin wi'.word.length ⊕ Fin wj'.word.length)) :=
  Equiv.sumCongr hm.index (Equiv.sumCongr hi.index hj.index)

lemma comparisonRelation_pattern {main wi wj main' wi' wj' : LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hi : LabeledPrimeWord.PatternEquiv wi wi')
    (hj : LabeledPrimeWord.PatternEquiv wj wj') (h : G) (a b r s : ℕ)
    (i : Fin main.word.length ⊕ (Fin wi.word.length ⊕ Fin wj.word.length)) :
    comparisonRelation main' wi' wj' h a b r s (comparisonIndexEquiv hm hi hj i) =
      comparisonRelation main wi wj h a b r s i := by
  rcases i with i | i | i
  · exact hm.interval h a b i
  · exact hi.interval h 0 r i
  · change PrimeMonomial.mk (-(wj'.intervalRelation h 0 s (hj.index i)).coefficient)
        (wj'.intervalRelation h 0 s (hj.index i)).labels = _
    rw [hj.interval h 0 s i]
    rfl

namespace WitnessSystemData

variable {n N : ℕ}

theorem relationPattern (d : WitnessSystemData n N ι)
    {main main' : LabeledPrimeWord ι} {word word' : Fin n → LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hw : ∀ i, LabeledPrimeWord.PatternEquiv (word i) (word' i)) (h : G) (i : d.chosen) :
    (∃ e : (d.relation main word h i).Term ≃ (d.relation main' word' h i).Term,
      ∀ t, (d.relation main' word' h i).monomial (e t) = (d.relation main word h i).monomial t) := by
  rcases d with ⟨mode, chosen, slot⟩
  fin_cases mode
  · exact ⟨(hw i).index, fun t => (hw i).interval _ _ _ t⟩
  · exact ⟨(hw i).index, fun t => (hw i).interval _ _ _ t⟩
  · exact ⟨comparisonIndexEquiv hm (hw i) (hw (slot i).2.2.1),
      comparisonRelation_pattern hm (hw i) (hw (slot i).2.2.1) _ _ _ _ _⟩
  · exact ⟨comparisonIndexEquiv hm (hw (slot i).2.2.1) (hw i),
      comparisonRelation_pattern hm (hw (slot i).2.2.1) (hw i) _ _ _ _ _⟩

lemma holds_pattern (d : WitnessSystemData n N ι)
    {main main' : LabeledPrimeWord ι} {word word' : Fin n → LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hw : ∀ i, LabeledPrimeWord.PatternEquiv (word i) (word' i)) (h : G) (x : ι → G) :
    d.Holds main' word' h x ↔ d.Holds main word h x := by
  unfold Holds
  apply forall_congr'
  intro i
  obtain ⟨e, he⟩ := d.relationPattern hm hw h i
  exact primeRelationEvent_reindex e _ _ he _ _ _

lemma triangular_pattern (d : WitnessSystemData n N ι)
    {main main' : LabeledPrimeWord ι} {word word' : Fin n → LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hw : ∀ i, LabeledPrimeWord.PatternEquiv (word i) (word' i)) (h : G) :
    d.Triangular main' word' h ↔ d.Triangular main word h := by
  have hs (i : d.chosen) : primeRelationSupport (d.relation main' word' h i).monomial =
      primeRelationSupport (d.relation main word h i).monomial := by
    obtain ⟨e, he⟩ := d.relationPattern hm hw h i
    exact primeRelationSupport_reindex e _ _ he
  simp only [Triangular, hs]

end WitnessSystemData

end MWalksWordResampling

section MBoundsLabeledWordSegments
namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

def segment (w : LabeledPrimeWord ι) (a n : ℕ) : LabeledPrimeWord ι where
  word := (w.word.drop a).take n
  labels i := w.labels ⟨a + i.val, by
    have hi : i.val < min n (w.word.length - a) := by
      simpa only [List.length_take, List.length_drop] using i.isLt
    have := (lt_min_iff.mp hi).2
    omega⟩

omit [DecidableEq ι] in
@[simp] lemma segment_length (w : LabeledPrimeWord ι) (a n : ℕ) :
    (w.segment a n).word.length = min n (w.word.length - a) := by
  simp only [segment, List.length_take, List.length_drop]

omit [DecidableEq ι] in
lemma segment_resample_word (w : LabeledPrimeWord ι) (a n : ℕ) (value : ι → G) :
    ((w.segment a n).resample value).word = ((w.resample value).word.drop a).take n := by
  apply List.ext_getElem
  · simp only [resample_length, segment_length, List.length_take, List.length_drop]
  · intro i hi hj
    have hi' : i < ((w.word.drop a).take n).length := by
      simpa only [resample_length, segment] using hi
    have hj' : a + i < w.word.length := by
      have ht : i < min n (w.word.length - a) := by
        simpa only [List.length_take, List.length_drop] using hi'
      have := (lt_min_iff.mp ht).2
      omega
    rw [List.getElem_take, List.getElem_drop]
    simp only [resample, List.getElem_ofFn]
    change (⟨(((w.word.drop a).take n)[i]'hi').forward,
      ∏ z ∈ w.labels ⟨a + i, hj'⟩, value z,
      (((w.word.drop a).take n)[i]'hi').padding⟩ : SignedStep) =
      ⟨(w.word[a + i]'hj').forward, ∏ z ∈ w.labels ⟨a + i, hj'⟩, value z,
        (w.word[a + i]'hj').padding⟩
    simp only [List.getElem_take, List.getElem_drop]

end LabeledPrimeWord
end MBoundsLabeledWordSegments

section MBoundsPrimeSlotClasses

open Finset
open scoped Classical

namespace CrudeWordCode

variable {R N : ℕ}

def recordedSlots (c : CrudeWordCode R N R) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = b)

def KindConsistent (c : CrudeWordCode R N R) : Prop :=
  ∀ j, c.2.2.2 (c.2.1 j) = c.2.2.2 j

def RowInjective (c : CrudeWordCode R N R) : Prop :=
  ∀ i b, Set.InjOn c.2.1 (c.recordedSlots i b)

def tupleClasses (c : CrudeWordCode R N R) : Finset c.usedClasses :=
  univ.filter (fun z => c.2.2.2 z.val = false)

def tupleLabels (c : CrudeWordCode R N R) (i : Fin R) : Finset c.tupleClasses :=
  ((c.recordedSlots i false).image c.classAt).subtype (fun z => z ∈ c.tupleClasses)

lemma classAt_mem_tupleClasses (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (j : Fin N) (hj : c.2.2.2 j = false) : c.classAt j ∈ c.tupleClasses := by
  simp only [tupleClasses, mem_filter, mem_univ, true_and, classAt]
  exact (hc j).trans hj

lemma classAt_notMem_tupleClasses (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (j : Fin N) (hj : c.2.2.2 j = true) : c.classAt j ∉ c.tupleClasses := by
  simp only [tupleClasses, mem_filter, mem_univ, true_and, classAt]
  rw [hc j, hj]
  decide

lemma tuple_product (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (hi : c.RowInjective) (i : Fin R) (a : c.tupleClasses → G)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → G) :
    (∏ j ∈ c.recordedSlots i false,
      joinCoordinates c.tupleClasses a b (c.classAt j)) =
        ∏ z ∈ c.tupleLabels i, a z := by
  let f (j : Fin N) (hj : j ∈ c.recordedSlots i false) : c.tupleClasses :=
    ⟨c.classAt j, c.classAt_mem_tupleClasses hc j (mem_filter.mp hj).2.2⟩
  apply prod_bij f
  · intro j hj
    exact mem_subtype.mpr (mem_image.mpr ⟨j, hj, rfl⟩)
  · intro j hj k hk he
    exact hi i false hj hk (congrArg (fun z : c.tupleClasses => z.val.val) he)
  · intro z hz
    obtain ⟨j, hj, he⟩ := mem_image.mp (mem_subtype.mp hz)
    exact ⟨j, hj, Subtype.ext he⟩
  · intro j hj
    exact joinCoordinates_mem c.tupleClasses a b (f j hj)

lemma padding_product (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (i : Fin R) (a a' : c.tupleClasses → G)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → G) :
    (∏ j ∈ c.recordedSlots i true, joinCoordinates c.tupleClasses a b (c.classAt j)) =
      ∏ j ∈ c.recordedSlots i true, joinCoordinates c.tupleClasses a' b (c.classAt j) := by
  apply prod_congr rfl
  intro j hj
  have hn := c.classAt_notMem_tupleClasses hc j (mem_filter.mp hj).2.2
  simp only [joinCoordinates, hn, dite_false]

def labeledWord (c : CrudeWordCode R N R)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → G) : LabeledPrimeWord c.tupleClasses where
  word := c.numericalWord (joinCoordinates c.tupleClasses (fun _ => 1) b)
  labels i := c.tupleLabels ⟨i.val, by
    exact lt_of_lt_of_eq i.isLt (numericalWord_length c _)⟩

lemma labeledWord_length (c : CrudeWordCode R N R)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → G) :
    (c.labeledWord b).word.length = R := c.numericalWord_length _

theorem labeledWord_resample (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (hi : c.RowInjective) (a : c.tupleClasses → G)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → G) :
    ((c.labeledWord b).resample a).word =
      c.numericalWord (joinCoordinates c.tupleClasses a b) := by
  apply List.ext_getElem
  · rw [LabeledPrimeWord.resample_length, labeledWord_length, numericalWord_length]
  · intro i hi₁ hi₂
    have hiR : i < R := by simpa only [numericalWord_length] using hi₂
    let j : Fin R := ⟨i, hiR⟩
    have hp := c.padding_product hc j (fun _ => 1) a b
    have ht := c.tuple_product hc hi j a b
    have hf := c.numericalWord_get (joinCoordinates c.tupleClasses (fun _ => 1) b) j
    simp only [LabeledPrimeWord.resample, List.getElem_ofFn, labeledWord]
    rw [c.numericalWord_get _ j]
    congr 1
    · exact congrArg SignedStep.forward hf
    · exact ht.symm
    · exact (congrArg SignedStep.padding hf).trans hp

end CrudeWordCode

end MBoundsPrimeSlotClasses

section MBoundsActualSlotClasses

open Finset
open scoped Classical

namespace PrimeSlotData

variable {R N : ℕ}

lemma code_value_injective (a : PrimeSlotData R N) :
    Function.Injective (fun z : a.code.usedClasses => a.prime z.val) := by
  intro z t h
  obtain ⟨i, _, hi⟩ := mem_image.mp z.property
  obtain ⟨j, _, hj⟩ := mem_image.mp t.property
  apply Subtype.ext
  rw [← hi, ← hj]
  apply (a.code_class_eq_iff i j).mpr
  have he : a.prime (a.code.2.1 i) = a.prime (a.code.2.1 j) := by
    simpa only [hi, hj] using h
  exact (a.code_class_prime i).symm.trans (he.trans
    (a.code_class_prime j))

lemma code_value_image (a : PrimeSlotData R N) :
    (univ.image (fun z : a.code.usedClasses => a.prime z.val)) = univ.image a.prime := by
  ext p
  constructor
  · rintro hp
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨z.val, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨a.code.classAt i, mem_univ _, a.code_class_prime i⟩

lemma code_kindConsistent (a : PrimeSlotData R N)
    (hk : ∀ i j, a.prime i = a.prime j → a.isPadding i = a.isPadding j) :
    a.code.KindConsistent := by
  intro j
  exact hk _ _ (a.code_class_prime j)

lemma code_rowInjective (a : PrimeSlotData R N)
    (hi : ∀ i j, a.row i = a.row j → a.isPadding i = a.isPadding j →
      a.prime i = a.prime j → i = j) : a.code.RowInjective := by
  intro r b i hi' j hj' he
  have hir := (mem_filter.mp hi').2
  have hjr := (mem_filter.mp hj').2
  exact hi i j (hir.1.trans hjr.1.symm) (hir.2.trans hjr.2.symm)
    ((a.code_class_eq_iff i j).mp he)

end PrimeSlotData

variable {R : ℕ}

lemma actualSlot_eq_of_data (w : Fin R → SignedStep) (s t : ActualPrimeSlot w)
    (hr : s.1 = t.1) (hk : actualSlotKind w s = actualSlotKind w t)
    (hp : actualSlotPrime w s = actualSlotPrime w t) : s = t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩ <;> cases hr
  · congr 2
    exact Subtype.ext hp
  · cases hk
  · cases hk
  · congr 2
    exact Subtype.ext hp

lemma actualSlot_kind_of_prime (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (s t : ActualPrimeSlot w) (hp : actualSlotPrime w s = actualSlotPrime w t) :
    actualSlotKind w s = actualSlotKind w t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩
  · rfl
  · change p.val = q.val at hp
    exact False.elim ((disjoint_left.mp (hd i j)) p.property
      (by simpa only [hp] using q.property))
  · change p.val = q.val at hp
    exact False.elim ((disjoint_left.mp (hd j i)) q.property
      (by simpa only [← hp] using p.property))
  · rfl

theorem actualPrimeSlotData_code_kindConsistent (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (actualPrimeSlotData w).code.KindConsistent := by
  apply PrimeSlotData.code_kindConsistent
  intro i j hp
  exact actualSlot_kind_of_prime w hd _ _ hp

theorem actualPrimeSlotData_code_rowInjective (w : Fin R → SignedStep) :
    (actualPrimeSlotData w).code.RowInjective := by
  apply PrimeSlotData.code_rowInjective
  intro i j hr hk hp
  apply (actualPrimeSlotEquiv w).symm.injective
  exact actualSlot_eq_of_data w _ _ hr hk hp

end MBoundsActualSlotClasses

section MBoundsActualCodeAssignments

open Finset
open scoped Classical

variable {R : ℕ}

lemma actualSlotPrime_mem_tuplePool (w : Fin R → SignedStep) (P : Finset G)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = false) : actualSlotPrime w s ∈ P := by
  rcases s with ⟨i, p | p⟩
  · exact hP i p.property
  · cases hs

lemma actualSlotPrime_mem_paddingPool (w : Fin R → SignedStep) (Q : Finset G)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = true) : actualSlotPrime w s ∈ Q := by
  rcases s with ⟨i, p | p⟩
  · cases hs
  · exact hQ i p.property

lemma actualPrimeSlotData_prime_image (w : Fin R → SignedStep) :
    univ.image (actualPrimeSlotData w).prime = univ.image (actualSlotPrime w) := by
  ext p
  constructor
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨(actualPrimeSlotEquiv w).symm i, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨s, _, rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨actualPrimeSlotEquiv w s, mem_univ _, ?_⟩
    change actualSlotPrime w ((actualPrimeSlotEquiv w).symm (actualPrimeSlotEquiv w s)) = _
    rw [Equiv.symm_apply_apply]

lemma actualPrimeSlot_support (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    wordDivisorPrimeSupport (List.ofFn w) = univ.image (actualSlotPrime w) := by
  ext p
  simp only [wordDivisorPrimeSupport, mem_biUnion, List.mem_toFinset, List.mem_ofFn]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hp⟩
    rw [primeFactors_mul (hq i) (ht i), mem_union] at hp
    rcases hp with hp | hp
    · exact mem_image.mpr ⟨⟨i, Sum.inr ⟨p, hp⟩⟩, mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨⟨i, Sum.inl ⟨p, hp⟩⟩, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨⟨i, p | p⟩, _, rfl⟩ := mem_image.mp hp
    · refine ⟨w i, ⟨i, rfl⟩, ?_⟩
      rw [primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inr p.property
    · refine ⟨w i, ⟨i, rfl⟩, ?_⟩
      rw [primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inl p.property

theorem actual_code_reciprocal_weight (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    (∏ z : (actualPrimeSlotData w).code.usedClasses,
      (gnorm ((actualPrimeSlotData w).prime z.val) : ℝ)⁻¹) =
      ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (gnorm p : ℝ)⁻¹ := by
  rw [actualPrimeSlot_support w ht hq, ← actualPrimeSlotData_prime_image]
  rw [← PrimeSlotData.code_value_image, prod_image]
  exact fun z _ t _ h => (actualPrimeSlotData w).code_value_injective h

theorem actual_code_pool_assignments (w : Fin R → SignedStep) (P Q : Finset G)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) :
    ∃ a : (actualPrimeSlotData w).code.tupleClasses → P,
      ∃ b : {z : (actualPrimeSlotData w).code.usedClasses //
        z ∉ (actualPrimeSlotData w).code.tupleClasses} → Q,
      joinCoordinates (actualPrimeSlotData w).code.tupleClasses
        (fun z => (a z).val) (fun z => (b z).val) =
          fun z => (actualPrimeSlotData w).prime z.val := by
  let c := (actualPrimeSlotData w).code
  have htuple (z : c.tupleClasses) : (actualPrimeSlotData w).prime z.val.val ∈ P := by
    apply actualSlotPrime_mem_tuplePool w P hP
      ((actualPrimeSlotEquiv w).symm z.val.val)
    exact (mem_filter.mp z.property).2
  have hpadding (z : {z : c.usedClasses // z ∉ c.tupleClasses}) :
      (actualPrimeSlotData w).prime z.val.val ∈ Q := by
    apply actualSlotPrime_mem_paddingPool w Q hQ
      ((actualPrimeSlotEquiv w).symm z.val.val)
    have hn : ¬c.2.2.2 z.val.val = false := by
      intro hz
      exact z.property (mem_filter.mpr ⟨mem_univ _, hz⟩)
    change c.2.2.2 z.val.val = true
    cases he : c.2.2.2 z.val.val <;> simp_all
  refine ⟨(fun z => ⟨_, htuple z⟩), (fun z => ⟨_, hpadding z⟩), ?_⟩
  funext z
  dsimp only [joinCoordinates]
  split_ifs <;> rfl

end MBoundsActualCodeAssignments
