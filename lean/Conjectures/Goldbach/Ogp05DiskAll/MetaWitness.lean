import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Relations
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

abbrev WitnessSystemData := DyadicChowlaOai007.TwoPointCorrelations.WitnessSystemData

section MWalksWitnessSystemDecoding

structure PackedPrimeRelation (ι : Type*) where
  Term : Type
  [termFintype : Fintype Term]
  monomial : Term → PrimeMonomial ι

instance {ι : Type*} (R : PackedPrimeRelation ι) : Fintype R.Term := R.termFintype

namespace WitnessSystemData

variable {n N : ℕ} {ι : Type*} [DecidableEq ι]

abbrev selected (d : WitnessSystemData n N ι) (i : d.chosen) : ι := (d.slot i).1
abbrev control (d : WitnessSystemData n N ι) (i : d.chosen) : ι := (d.slot i).2.1
abbrev partner (d : WitnessSystemData n N ι) (i : d.chosen) : Fin n := (d.slot i).2.2.1
abbrev left (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.1
abbrev right (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.1
abbrev departure (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.2.1
abbrev partnerDeparture (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.2.2

def relation (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : G) (i : d.chosen) : PackedPrimeRelation ι :=
  if d.mode.val < 2 then {
    Term := Fin (word i).word.length
    termFintype := inferInstance
    monomial := (word i).intervalRelation h (d.left i) (d.right i) }
  else if d.mode.val = 2 then {
    Term := Fin main.word.length ⊕ (Fin (word i).word.length ⊕ Fin (word (d.partner i)).word.length)
    termFintype := inferInstance
    monomial := comparisonRelation main (word i) (word (d.partner i)) h
      (d.left i) (d.right i) (d.departure i) (d.partnerDeparture i) }
  else {
    Term := Fin main.word.length ⊕ (Fin (word (d.partner i)).word.length ⊕ Fin (word i).word.length)
    termFintype := inferInstance
    monomial := comparisonRelation main (word (d.partner i)) (word i) h
      (d.left i) (d.right i) (d.partnerDeparture i) (d.departure i) }

noncomputable abbrev chosenOrder (d : WitnessSystemData n N ι) : LinearOrder d.chosen :=
  if d.mode.val % 2 = 0 then inferInstance
  else (inferInstance : LinearOrder (OrderDual d.chosen))

def Triangular (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : G) : Prop :=
  (∀ i, d.control i ≠ d.selected i) ∧
    ∀ i j, @LT.lt d.chosen d.chosenOrder.toLT i j →
      d.selected j ∉ primeRelationSupport (d.relation main word h i).monomial ∧
        d.control i ≠ d.selected j

def Holds (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : G) (x : ι → G) : Prop :=
  ∀ i, primeRelationEvent (d.relation main word h i).monomial (d.selected i) (d.control i) x

noncomputable def toSystem (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : G) (ht : d.Triangular main word h) :
    OrderedPrimeSystem ι where
  Index := d.chosen
  indexFintype := inferInstance
  indexOrder := d.chosenOrder
  Term i := (d.relation main word h i).Term
  termFintype i := (d.relation main word h i).termFintype
  relation i := (d.relation main word h i).monomial
  selected := d.selected
  control := d.control
  control_ne := ht.1
  triangular := ht.2

@[simp] lemma toSystem_size (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : G) (ht : d.Triangular main word h) :
    (d.toSystem main word h ht).size = d.chosen.card := by
  exact Fintype.card_coe d.chosen

end WitnessSystemData

end MWalksWitnessSystemDecoding

section MWalksWitnessMetadata

open Finset

lemma internal_witness_metadata {n N : ℕ} {h : G} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (R : Finset (Fin n)) (reverse : Bool)
    (selected control : R → ι) (left right : R → ℕ)
    (hleft : ∀ i, left i ≤ N) (hright : ∀ i, right i ≤ N)
    (hcontrol : ∀ i, control i ≠ selected i)
    (htriangular : ∀ i j : R, (if reverse then j.val < i.val else i.val < j.val) →
      selected j ∉ primeRelationSupport ((word i).intervalRelation h (left i) (right i)) ∧
        control i ≠ selected j)
    (value : ι → G)
    (hholds : ∀ i : R, primeRelationEvent ((word i).intervalRelation h (left i) (right i))
      (selected i) (control i) (fun z => (value z : G))) :
    ∃ d : WitnessSystemData n N ι, d.chosen = R ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : G)) := by
  let d : WitnessSystemData n N ι := {
    mode := if reverse then 1 else 0
    chosen := R
    slot := fun i => (selected i, control i, i.val,
      ⟨left i, Nat.lt_succ_of_le (hleft i)⟩, ⟨right i, Nat.lt_succ_of_le (hright i)⟩, 0, 0) }
  refine ⟨d, rfl, ?_, ?_⟩
  · cases reverse <;> exact ⟨hcontrol, htriangular⟩
  · cases reverse <;> exact hholds

theorem witness_system_metadata {n K : ℕ} {h : G} {s J N : ℕ} {supply : G → G → Prop}
    {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (value : ι → G) (hinj : Function.Injective value) (hprime : ∀ j, IsPrimaryPrime (value j))
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (hsize : 4 * K ≤ n + 3)
    (hminimal : ∀ i, MinimalWord (ForwardProhibited h s supply) (word i).word)
    (hsq : ∀ i t, t ∈ (word i).word → Canonical t.tuple)
    (hcard : ∀ i t, t ∈ (word i).word → t.tuple.primeFactors.card = J)
    (hsupport : ∀ i p j, TuplePrimeAt (word i).word p j →
      ¬p ∣ h ∧ ∀ t ∈ (word i).word, ¬p ∣ t.padding)
    (hmark : ∀ i, value (mark i) ∈ wordPrimeSupport (word i).word)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport (word j).word)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (hmainLength : main.word.length ≤ N) (hwordLength : ∀ i, (word i).word.length ≤ N)
    (x : G) (hpositive : ∀ i, PositiveWord h (x + wordDisplacement h
      (main.word.take (attachment i))) (word i).word) :
    ∃ d : WitnessSystemData n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : G)) := by
  classical
  obtain ⟨R, hRK, hcase⟩ := select_witness_relations (fun i => (word i).word)
    (fun i => value (mark i)) attachment position hsize hminimal hsq hcard hsupport hmark hprivate
  rcases hcase with hbefore | hafter | hearlier | hlater
  · obtain ⟨active, _, hactive, hfresh⟩ := select_fresh_before_labels (fun i => (word i).word)
      R hsq hbefore
    obtain ⟨selected, control, left, right, _, _, hd, ht⟩ :=
      select_internal_relations (fun i : R => word i) h value hinj hprime
        (fun i => hw i) (fun i => hsq i) active hactive (fun i j hij => hfresh i j hij)
    obtain ⟨d, hR, htri, hholds⟩ := internal_witness_metadata main word R false selected control left right
      (fun i : R => (hd i).2.1.trans ((hd i).2.2.1.trans (hwordLength i)))
      (fun i : R => (hd i).2.2.1.trans (hwordLength i)) (fun i : R => (hd i).1)
      ht value (fun i : R => (hd i).2.2.2)
    exact ⟨d, by simpa only [hR] using hRK, htri, hholds⟩
  · obtain ⟨active, _, hactive, hfresh⟩ := select_fresh_after_labels (fun i => (word i).word)
      R hsq hafter
    obtain ⟨selected, control, left, right, _, _, hd, ht⟩ :=
      select_internal_relations (fun i : OrderDual R => word (OrderDual.ofDual i).val) h value hinj hprime
        (fun i => hw (OrderDual.ofDual i).val) (fun i => hsq (OrderDual.ofDual i).val)
        active hactive (fun i j hij => hfresh i j hij)
    obtain ⟨d, hR, htri, hholds⟩ := internal_witness_metadata main word R true selected control left right
      (fun i : R => (hd i).2.1.trans ((hd i).2.2.1.trans (hwordLength i)))
      (fun i : R => (hd i).2.2.1.trans (hwordLength i)) (fun i : R => (hd i).1)
      ht value (fun i : R => (hd i).2.2.2)
    exact ⟨d, by simpa only [hR] using hRK, htri, hholds⟩
  · have hdata (i : R) := (hearlier i i.property).2
    choose prime ri partner hpartner _ hocc hnonzero hshared using hdata
    have hpos (i : R) := (hearlier i i.property).1
    have hex (i : R) : ∃ rj, TuplePrimeAt (word (partner i)).word (prime i) rj :=
      (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mp (hshared i)
    choose rj hocc' using hex
    obtain ⟨control, hc, ht⟩ := select_earlier_comparison_relations main word value hinj hprime hm hw
      hsq mark attachment position horder hbound hprivate hmain x hpositive R partner hpartner
      ri rj prime hpos hocc hocc' hnonzero
    let d : WitnessSystemData n N ι := {
      mode := 2
      chosen := R
      slot := fun i => (mark i, control i, partner i,
        ⟨attachment (partner i), Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨attachment i, Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨ri i, Nat.lt_succ_of_le ((hocc i).index_lt.le.trans (hwordLength i))⟩,
        ⟨rj i, Nat.lt_succ_of_le ((hocc' i).index_lt.le.trans (hwordLength (partner i)))⟩) }
    refine ⟨d, hRK, ?_, ?_⟩
    · constructor
      · exact fun i => (hc i).2.1
      · intro i j hij
        apply ht i j
        with_unfolding_all exact hij
    · exact fun i => (hc i).2.2
  · have hdata (i : R) := (hlater i i.property).2
    choose prime ri partner hpartner _ hocc hnonzero hshared using hdata
    have hpos (i : R) := (hlater i i.property).1
    have hex (i : R) : ∃ rj, TuplePrimeAt (word (partner i)).word (prime i) rj :=
      (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mp (hshared i)
    choose rj hocc' using hex
    obtain ⟨control, hc, ht⟩ := select_later_comparison_relations main word value hinj hprime hm hw
      hsq mark attachment position horder hbound hprivate hmain x hpositive R partner hpartner
      ri rj prime hpos hocc hocc' hnonzero
    let d : WitnessSystemData n N ι := {
      mode := 3
      chosen := R
      slot := fun i => (mark i, control i, partner i,
        ⟨attachment i, Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨attachment (partner i), Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨ri i, Nat.lt_succ_of_le ((hocc i).index_lt.le.trans (hwordLength i))⟩,
        ⟨rj i, Nat.lt_succ_of_le ((hocc' i).index_lt.le.trans (hwordLength (partner i)))⟩) }
    refine ⟨d, hRK, ?_, ?_⟩
    · constructor
      · exact fun i => (hc i).2.1
      · intro i j hij
        apply ht i j
        with_unfolding_all exact hij
    · exact fun i => (hc i).2.2

end MWalksWitnessMetadata

section MWalksWitnessMetadataBounds

open Finset
open scoped Classical

private lemma nonnegative_cover_sum {A I : Type*} [Fintype A] [Fintype I]
    (weight : A → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (E : A → Prop) (F : I → A → Prop) (hcover : ∀ x, E x → ∃ i, F i x) :
    (∑ x, if E x then weight x else 0) ≤
      ∑ i, ∑ x, if F i x then weight x else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hx : E x
  · obtain ⟨i, hi⟩ := hcover x hx
    simp only [hx, ite_true]
    have hs := single_le_sum (f := fun i => if F i x then weight x else 0)
      (fun j _ => by split_ifs; exact hw x; exact le_rfl) (mem_univ i)
    simpa only [hi, ite_true] using hs
  · simp only [hx, ite_false]
    exact sum_nonneg (fun i _ => by split_ifs; exact hw x; exact le_rfl)

theorem witness_metadata_reciprocal_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n N K : ℕ) (h : G) (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ gnorm p) (hhi : ∀ p ∈ P, gnorm p ≤ B)
    (hdelta : 141 * (1 + Real.log B) / (H : ℝ) ≤ 1) :
    (∑ x : ι → P, if ∃ d : WitnessSystemData n N ι,
      K ≤ d.chosen.card ∧ d.Triangular main word h ∧
        d.Holds main word h (integerPrimeAssignment Subtype.val x)
      then ∏ z, (gnorm ((x z).val) : ℝ)⁻¹ else 0) ≤
      (Fintype.card (WitnessSystemData n N ι) : ℝ) * primeHarmonicMass P ^ Fintype.card ι *
        (141 * (1 + Real.log B) / (H : ℝ)) ^ K := by
  let D := {d : WitnessSystemData n N ι // K ≤ d.chosen.card ∧ d.Triangular main word h}
  let system (d : D) : OrderedPrimeSystem ι := d.val.toSystem main word h d.property.2
  have hcover (x : ι → P)
      (hx : ∃ d : WitnessSystemData n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
        d.Holds main word h (integerPrimeAssignment Subtype.val x)) :
      ∃ d : D, (system d).Holds (integerPrimeAssignment Subtype.val x) := by
    obtain ⟨d, hd, ht, hh⟩ := hx
    exact ⟨⟨d, hd, ht⟩, hh⟩
  have hu := nonnegative_cover_sum (fun x : ι → P => ∏ z, (gnorm ((x z).val) : ℝ)⁻¹)
    (fun _ => by positivity) _
    (fun d : D => fun x : ι → P => (system d).Holds (integerPrimeAssignment Subtype.val x)) hcover
  have hs := singleton_family_bound system K
    (fun d => by simpa only [system, WitnessSystemData.toSystem_size] using d.property.1)
    P hP hV H B hH hB hlo hhi hdelta (fun _ => 1) (fun _ => by positivity)
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  refine le_trans ?_ (hs.trans ?_)
  · convert hu using 1
    apply sum_congr rfl
    intro x _
    split_ifs <;> rfl
  · have hc : Fintype.card D ≤ Fintype.card (WitnessSystemData n N ι) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
    apply mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (by linarith) _))
      (by positivity)

end MWalksWitnessMetadataBounds
