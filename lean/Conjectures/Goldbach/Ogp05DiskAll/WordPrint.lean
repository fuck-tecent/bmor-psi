import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Resample
import Conjectures.Goldbach.Ogp00ElliottAll.Trace22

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

section MBoundsPrimeWordEncoding

open Finset
open scoped Classical

abbrev PrimeWordEncoding (R T : ℕ) (P Q : Finset G) :=
  (n : Fin (T + 1)) × (c : CrudeWordCode R n.val R) ×
    (c.tupleClasses → P) × ({z : c.usedClasses // z ∉ c.tupleClasses} → Q)

namespace PrimeWordEncoding

variable {R T : ℕ} {P Q : Finset G}

def decode (e : PrimeWordEncoding R T P Q) : List SignedStep :=
  e.2.1.numericalWord (joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val))

noncomputable def weight (e : PrimeWordEncoding R T P Q) : ℝ :=
  ∏ z : e.2.1.usedClasses, (gnorm (joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val) z) : ℝ)⁻¹

lemma weight_nonneg (e : PrimeWordEncoding R T P Q) : 0 ≤ e.weight := by
  unfold weight
  exact prod_nonneg (fun _ _ => by positivity)

theorem covers (w : Fin R → SignedStep)
    (hT : Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ i, Canonical (w i).tuple) (hq : ∀ i, Canonical (w i).padding)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    ∃ e : PrimeWordEncoding R T P Q, e.decode = List.ofFn w ∧
      e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
      Function.Injective (fun z => (e.2.2.1 z).val) ∧
      e.weight = ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (gnorm p : ℝ)⁻¹ := by
  obtain ⟨a, b, hab⟩ := actual_code_pool_assignments w P Q hP hQ
  let c := (actualPrimeSlotData w).code
  let e : PrimeWordEncoding R T P Q :=
    ⟨⟨Fintype.card (ActualPrimeSlot w), by omega⟩, c, a, b⟩
  refine ⟨e, ?_, actualPrimeSlotData_code_kindConsistent w hd,
    actualPrimeSlotData_code_rowInjective w, ?_, ?_⟩
  · change c.numericalWord (joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val)) = _
    rw [hab, CrudeWordCode.numericalWord_encode]
    exact actualPrimeSlotData_word w ht hq
  · have ha (z : c.tupleClasses) : (a z).val = (actualPrimeSlotData w).prime z.val.val := by
      have hz := congrFun hab z.val
      simpa only [joinCoordinates_mem] using hz
    intro u v huv
    apply Subtype.ext
    apply (actualPrimeSlotData w).code_value_injective
    change (actualPrimeSlotData w).prime u.val.val = (actualPrimeSlotData w).prime v.val.val
    exact (ha u).symm.trans (huv.trans (ha v))
  · change (∏ z : c.usedClasses, (gnorm (joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val) z) : ℝ)⁻¹) = _
    rw [hab]
    exact actual_code_reciprocal_weight w (fun i => (ht i).ne_zero) (fun i => (hq i).ne_zero)

end PrimeWordEncoding

theorem finite_decoding_weight_bound {W C : Type*} [DecidableEq W] [Fintype C]
    (F : Finset W) (decode : C → W) (weight : W → ℝ) (cost : C → ℝ)
    (hcost : ∀ c, 0 ≤ cost c)
    (hcover : ∀ w ∈ F, ∃ c, decode c = w ∧ weight w ≤ cost c) :
    (∑ w ∈ F, weight w) ≤ ∑ c, cost c := by
  let choose (w : F) : C := Classical.choose (hcover w.val w.property)
  have hchoose (w : F) : decode (choose w) = w.val ∧ weight w.val ≤ cost (choose w) :=
    Classical.choose_spec (hcover w.val w.property)
  have hinj : Function.Injective choose := by
    intro u v h
    apply Subtype.ext
    exact (hchoose u).1.symm.trans ((congrArg decode h).trans (hchoose v).1)
  calc
    _ = ∑ w : F, weight w.val := (Finset.sum_coe_sort F weight).symm
    _ ≤ ∑ c, cost c := sum_le_sum_of_injOn choose
      (fun u _ v _ h => hinj h) (subset_univ _)
      (fun w _ => (hchoose w).2) (fun c _ _ => hcost c)

end MBoundsPrimeWordEncoding

section MBoundsEncodedPrimeSupport

open Finset
open scoped Classical

theorem PrimeWordEncoding.divisor_support_subset {R T : ℕ} {P Q : Finset G}
    (e : PrimeWordEncoding R T P Q)
    (hP : ∀ p ∈ P, IsPrimaryPrime p) (hQ : ∀ q ∈ Q, IsPrimaryPrime q) :
    wordDivisorPrimeSupport e.decode ⊆ P ∪ Q := by
  let c := e.2.1
  let value := joinCoordinates c.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val)
  have hv (z : c.usedClasses) : value z ∈ P ∪ Q := by
    by_cases hz : z ∈ c.tupleClasses
    · exact mem_union_left _ (by simpa only [value, joinCoordinates, hz, dite_true]
        using (e.2.2.1 ⟨z, hz⟩).property)
    · exact mem_union_right _ (by simpa only [value, joinCoordinates, hz, dite_false]
        using (e.2.2.2 ⟨z, hz⟩).property)
  have hpv (z : c.usedClasses) : IsPrimaryPrime (value z) := by
    rcases mem_union.mp (hv z) with hz | hz
    · exact hP _ hz
    · exact hQ _ hz
  intro q hq
  have hm : ∃ i : Fin R, q ∈
      ((c.primeData value).factor i true * (c.primeData value).factor i false).primeFactors := by
    change q ∈ wordDivisorPrimeSupport (c.primeData value).word at hq
    simpa only [wordDivisorPrimeSupport, PrimeSlotData.word, mem_biUnion,
      List.mem_toFinset, List.mem_ofFn, exists_exists_eq_and] using hq
  obtain ⟨i, hi⟩ := hm
  have hprime := (mem_primeFactors.mp hi).1
  have hdvd := (mem_primeFactors.mp hi).2.1
  have hf (b : Bool) (hd : q ∣ (c.primeData value).factor i b) : q ∈ P ∪ Q := by
    obtain ⟨j, _, hj⟩ := (hprime.2.dvd_finsetProd_iff
      (c.primeData value).prime).mp hd
    have he : q = value (c.classAt j) :=
      (prime_dvd_prime_iff_eq hprime (hpv (c.classAt j))).mp hj
    rw [he]
    exact hv _
  rcases hprime.2.dvd_or_dvd hdvd with hd | hd
  · exact hf true hd
  · exact hf false hd

end MBoundsEncodedPrimeSupport

section MBoundsResampledWitnesses

open Finset
open scoped Classical

def ResampledWitnessEvent {n : ℕ} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (h : G) (s J : ℕ) (supply : G → G → Prop)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ) (value : ι → G) : Prop :=
  Function.Injective value ∧
  (∀ j, IsPrimaryPrime (value j)) ∧
  (∀ i, MinimalWord (ForwardProhibited h s supply) ((word i).resample value).word) ∧
  (∀ i t, t ∈ ((word i).resample value).word → Canonical t.tuple) ∧
  (∀ i t, t ∈ ((word i).resample value).word → t.tuple.primeFactors.card = J) ∧
  (∀ i p j, TuplePrimeAt ((word i).resample value).word p j →
    ¬p ∣ h ∧ ∀ t ∈ ((word i).resample value).word, ¬p ∣ t.padding) ∧
  (∀ i, value (mark i) ∈ wordPrimeSupport ((word i).resample value).word) ∧
  (∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport ((word j).resample value).word) ∧
  (∀ i v, TuplePrimeAt (main.resample value).word (value (mark i)) v → v = position i) ∧
  ∃ x : G, ∀ i, PositiveWord h
    (x + wordDisplacement h ((main.resample value).word.take (attachment i)))
    ((word i).resample value).word

lemma resampled_witness_metadata {n K : ℕ} {h : G} {s J N : ℕ} {supply : G → G → Prop}
    {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (hsize : 4 * K ≤ n + 3) (horder : Monotone attachment)
    (hbound : ∀ i, attachment i ≤ main.word.length)
    (hmainLength : main.word.length ≤ N) (hwordLength : ∀ i, (word i).word.length ≤ N)
    (value : ι → G) (hevent : ResampledWitnessEvent main word h s J supply mark attachment position value) :
    ∃ d : WitnessSystemData n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : G)) := by
  rcases hevent with ⟨hinj, hprime, hminimal, hsq, hcard, hsupport, hmark, hprivate, hmain, x, hpositive⟩
  obtain ⟨d, hd, ht, hh⟩ := witness_system_metadata
    (main.resample value) (fun i => (word i).resample value) value hinj hprime
    (main.resample_realizes value) (fun i => (word i).resample_realizes value)
    mark attachment position hsize hminimal hsq hcard hsupport hmark hprivate horder
    (by simpa only [LabeledPrimeWord.resample_length] using hbound) hmain
    (by simpa only [LabeledPrimeWord.resample_length] using hmainLength)
    (by simpa only [LabeledPrimeWord.resample_length] using hwordLength) x hpositive
  exact ⟨d, hd,
    (d.triangular_pattern (main.resamplePattern value) (fun i => (word i).resamplePattern value) h).mp ht,
    (d.holds_pattern (main.resamplePattern value) (fun i => (word i).resamplePattern value) h _).mp hh⟩

end MBoundsResampledWitnesses

section MBoundsExistentialWitnesses

open Finset
open scoped Classical

def HasResampledWitnesses {n : ℕ} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (h : G) (s J : ℕ) (supply : G → G → Prop) (value : ι → G) : Prop :=
  ∃ (mark : Fin n → ι) (attachment position : Fin n → ℕ),
    Monotone attachment ∧ (∀ i, attachment i ≤ main.word.length) ∧
      ResampledWitnessEvent main word h s J supply mark attachment position value

theorem has_resampled_witnesses_reciprocal_bound {n K : ℕ} {h : G} {s J N : ℕ}
    {supply : G → G → Prop} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (hsize : 4 * K ≤ n + 3) (hmainLength : main.word.length ≤ N)
    (hwordLength : ∀ i, (word i).word.length ≤ N)
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ gnorm p) (hhi : ∀ p ∈ P, gnorm p ≤ B)
    (hdelta : 141 * (1 + Real.log B) / (H : ℝ) ≤ 1) :
    (∑ a : ι → P, if HasResampledWitnesses main word h s J supply
      (fun z => (a z).val) then ∏ z, (gnorm ((a z).val) : ℝ)⁻¹ else 0) ≤
      (Fintype.card (WitnessSystemData n N ι) : ℝ) * primeHarmonicMass P ^ Fintype.card ι *
        (141 * (1 + Real.log B) / (H : ℝ)) ^ K := by
  apply le_trans _ (witness_metadata_reciprocal_bound n N K h main word P hP hV
    H B hH hB hlo hhi hdelta)
  apply sum_le_sum
  intro a _
  by_cases he : HasResampledWitnesses main word h s J supply (fun z => (a z).val)
  · obtain ⟨mark, attachment, position, horder, hbound, hevent⟩ := he
    have hd := resampled_witness_metadata main word mark attachment position hsize horder
      hbound hmainLength hwordLength (fun z => (a z).val) hevent
    have hd' : ∃ d : WitnessSystemData n N ι, K ≤ d.chosen.card ∧
        d.Triangular main word h ∧ d.Holds main word h (integerPrimeAssignment Subtype.val a) := hd
    simp only [ite_eq_left (show HasResampledWitnesses main word h s J supply
      (fun z => (a z).val) from ⟨mark, attachment, position, horder, hbound, hevent⟩),
      ite_eq_left hd']
    exact le_rfl
  · simp only [he, ite_false]
    split_ifs <;> positivity

end MBoundsExistentialWitnesses

section MBoundsNumericalWitnessEvent

def NumericalWitnessEvent {n : ℕ} {ι : Type*}
    (main : List SignedStep) (word : Fin n → List SignedStep) (value : ι → G)
    (h : G) (s J : ℕ) (supply : G → G → Prop) : Prop :=
  ∃ (mark : Fin n → ι) (attachment position : Fin n → ℕ),
    Monotone attachment ∧ (∀ i, attachment i ≤ main.length) ∧
    Function.Injective value ∧ (∀ j, IsPrimaryPrime (value j)) ∧
    (∀ i, MinimalWord (ForwardProhibited h s supply) (word i)) ∧
    (∀ i t, t ∈ word i → Canonical t.tuple) ∧
    (∀ i t, t ∈ word i → t.tuple.primeFactors.card = J) ∧
    (∀ i p j, TuplePrimeAt (word i) p j → ¬p ∣ h ∧ ∀ t ∈ word i, ¬p ∣ t.padding) ∧
    (∀ i, value (mark i) ∈ wordPrimeSupport (word i)) ∧
    (∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport (word j)) ∧
    (∀ i v, TuplePrimeAt main (value (mark i)) v → v = position i) ∧
    ∃ x : G, ∀ i, PositiveWord h
      (x + wordDisplacement h (main.take (attachment i))) (word i)

lemma has_resampled_witnesses_iff {n : ℕ} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (h : G) (s J : ℕ) (supply : G → G → Prop) (value : ι → G) :
    HasResampledWitnesses main word h s J supply value ↔
      NumericalWitnessEvent (main.resample value).word
        (fun i => ((word i).resample value).word) value h s J supply := by
  simp only [HasResampledWitnesses, NumericalWitnessEvent, ResampledWitnessEvent,
    LabeledPrimeWord.resample_length]

lemma CrudeWordCode.segment_resample_word {R N : ℕ} (c : CrudeWordCode R N R)
    (hc : c.KindConsistent) (hi : c.RowInjective)
    (a : c.tupleClasses → G) (b : {z : c.usedClasses // z ∉ c.tupleClasses} → G)
    (start len : ℕ) :
    (((c.labeledWord b).segment start len).resample a).word =
      ((c.numericalWord (joinCoordinates c.tupleClasses a b)).drop start).take len := by
  rw [LabeledPrimeWord.segment_resample_word, c.labeledWord_resample hc hi]

end MBoundsNumericalWitnessEvent

section MBoundsResidueWitnessHybrid

open Finset
open scoped Classical

theorem selected_residue_witnesses_and_hybrid {ι W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (S : Finset ι) (p : ι → G) (hprime : ∀ i, IsPrimaryPrime (p i)) (hinj : Function.Injective p)
    (B : ℕ) (h : G) (s J T : ℕ) (supply : G → G → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (a x : ι → Fin B)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (ForwardProhibited h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hsq : ∀ w t, t ∈ word w → Canonical t.tuple)
    (hdivsq : ∀ w t, t ∈ word w → Canonical (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ S, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ wordDivisorPrimeSupport (word w) → ∃ i, p i = q)
    (position : S → ℕ)
    (hmain : ∀ i : S, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (hnonzero : selectedMixedDifference S a
      (witnessAvoidance (fun w z => decide (AttachedResiduePositiveWord p h (word w)
        (wordDisplacement h (main.take (attachment w))) B z))) x ≠ 0)
    (hT : T * (s * J) < S.card) :
    ∃ index : Fin T → W, Function.Injective index ∧
      NumericalWitnessEvent main (fun i => word (index i)) p h s J supply ∧
      ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
        ∀ i, AttachedResiduePositiveWord p h (word (index i))
          (wordDisplacement h (main.take (attachment (index i)))) B y := by
  let I : W → (S → Fin B) → Bool := fun w z => decide
    (AttachedResiduePositiveWord p h (word w)
      (wordDisplacement h (main.take (attachment w))) B
      (joinCoordinates S z (fun i => x i)))
  have hdepends (w) : DependsOn (wordCoordinateSupport (fun i : S => p i) (word w)) (I w) :=
    attached_residue_test_depends S p h B (word w) _ (hsq w)
      (fun i _ => hprime i) (fun i hi => hpad i hi w) _
  have hn : mixedDifference (fun i : S => a i) (witnessAvoidance I) (fun i : S => x i) ≠ 0 :=
    hnonzero
  obtain ⟨index, hindex, horder, H, hI, mark, _hmark, hprivate⟩ :=
    ordered_numerical_witness_cover (fun i : S => p i) (hinj.comp Subtype.val_injective)
      word attachment I (fun i : S => a i) (fun i : S => x i) hdepends hn s J T hlen hsq
      (fun w t ht => (hcard w t ht).le) (by simpa only [Fintype.card_coe] using hT)
  let hybrid := joinCoordinates S (forceCoordinates H (fun i : S => a i) (fun i : S => x i))
    (fun i => x i)
  have htests (i : Fin T) : AttachedResiduePositiveWord p h (word (index i))
      (wordDisplacement h (main.take (attachment (index i)))) B hybrid := by
    have hi := hI i
    exact of_decide_eq_true hi
  obtain ⟨origin, horigin⟩ := attached_residue_words_common_origin T B h p hprime hinj hybrid
    (fun i => word (index i)) (fun i => wordDisplacement h (main.take (attachment (index i))))
    (fun i => hdivsq (index i)) (fun i => hcover (index i)) htests
  refine ⟨index, hindex, ?_, hybrid, ?_, htests⟩
  · refine ⟨(fun i => (mark i).val), (fun i => attachment (index i)),
      (fun i => position (mark i)), horder, (fun i => hatt (index i)), hinj, hprime,
      (fun i => hminimal (index i)), (fun i => hsq (index i)), (fun i => hcard (index i)),
      (fun i => hsupport (index i)), ?_, ?_, ?_, origin, horigin⟩
    · intro i
      exact (mem_wordPrimeSupport_iff _ _ (hsq (index i))).mpr (hprivate i).1
    · intro i j hji hmem
      exact (hprivate i).2 j hji ((mem_wordPrimeSupport_iff _ _ (hsq (index j))).mp hmem)
    · intro i v hv
      exact hmain (mark i) v hv
  · intro i hi
    simp only [hybrid, joinCoordinates, hi, dite_false]

end MBoundsResidueWitnessHybrid
