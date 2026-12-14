import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Coefficients
import Conjectures.Goldbach.Ogp00ElliottAll.Trace28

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

section MBoundsActualWordInputs

open Finset
open scoped Classical

abbrev ActualWordInput {h : G} {J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) :=
  (Fin (R + 1) × Fin m) ⊕
    ((Fin R × Fin J) ⊕ (Fin (R + 1) × Fin (Fintype.card (ProhibitedInputs data.pairs h s))))

noncomputable def actualWordInputEquiv {h : G} {J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) : ActualWordInput data s R m ≃ Fin (Fintype.card (ActualWordInput data s R m)) :=
  Fintype.equivFin _

noncomputable def actualWordLiterals {h : G} {J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) :
    Fin (Fintype.card (ActualWordInput data s R m)) → ↥(data.P ∪ data.Q) × G := fun i =>
  match (actualWordInputEquiv data s R m).symm i with
  | .inl (r, j) => (⟨(e j).val, mem_union_right _ (e j).property⟩, wordVertexSite h step 0 r)
  | .inr (.inl (r, j)) => (label (r, j), wordVertexSite h step 0 r.castSucc)
  | .inr (.inr (r, j)) =>
      ((data.prohibitedLiteral s j).1, wordVertexSite h step 0 r + (data.prohibitedLiteral s j).2)

noncomputable def actualWordQIndex {h : G} {J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) (r : Fin (R + 1)) (j : Fin m) :
    Fin (Fintype.card (ActualWordInput data s R m)) :=
  actualWordInputEquiv data s R m (.inl (r, j))

noncomputable def actualWordPIndex {h : G} {J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) (k : Fin (R * J)) : Fin (Fintype.card (ActualWordInput data s R m)) :=
  actualWordInputEquiv data s R m (.inr (.inl (finProdFinEquiv.symm k)))

noncomputable def actualWordBadIndex {h : G} {J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) (r : Fin (R + 1)) (j : Fin (Fintype.card (ProhibitedInputs data.pairs h s))) :
    Fin (Fintype.card (ActualWordInput data s R m)) :=
  actualWordInputEquiv data s R m (.inr (.inr (r, j)))

noncomputable def actualWordIntegerBits {h : G} {J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : G) :
    BooleanCube (Fintype.card (ActualWordInput data s R m)) :=
  fun i => decide ((actualWordLiterals data s e step label i).1.val ∣
    n + (actualWordLiterals data s e step label i).2)

lemma actualWordQIndex_eval {h : G} {J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : G) (r : Fin (R + 1)) (j : Fin m) :
    actualWordIntegerBits data s e step label n (actualWordQIndex data s R m r j) =
      decide (((e j).val : G) ∣ wordVertexSite h step n r) := by
  rw [actualWordIntegerBits]
  simp only [actualWordLiterals, actualWordQIndex, Equiv.symm_apply_apply, wordVertexSite,
    zero_add]
  rfl

lemma actualWordBadIndex_eval {h : G} {J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : G) (r : Fin (R + 1))
    (j : Fin (Fintype.card (ProhibitedInputs data.pairs h s))) :
    actualWordIntegerBits data s e step label n (actualWordBadIndex data s R m r j) =
      prohibitedInputAt data.pairs h s (wordVertexSite h step n r) j := by
  rw [actualWordIntegerBits]
  simp only [actualWordLiterals, actualWordBadIndex, Equiv.symm_apply_apply,
    ProhibitedPrimeFamily.prohibitedLiteral, prohibitedInputAt, wordVertexSite, zero_add, add_assoc]

lemma actualWordPIndex_eval {h : G} {J M R m : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (e : Fin m ≃ data.Q)
    (w : ColumnPrimeAssignment J R P) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) (n : G) (k : Fin (R * J)) :
    actualWordIntegerBits data s e step label n (actualWordPIndex data s R m k) =
      wordCenteredBits w h step n k := by
  rw [actualWordIntegerBits]
  simp only [actualWordLiterals, actualWordPIndex, Equiv.symm_apply_apply]
  simp only [hlabel, wordCenteredBits, wordVertexSite, zero_add]
  rfl

end MBoundsActualWordInputs
section MWalksClosedWordStateMask

open Finset
open scoped Classical

lemma wordVertexSite_closed {R : ℕ} (h : G) (step : Fin R → SignedStep) (n : G)
    (hclosed : wordDisplacement h (List.ofFn step) = 0) :
    wordVertexSite h step n (Fin.last R) = wordVertexSite h step n 0 := by
  simp [wordVertexSite, List.take_of_length_le (by simp : (List.ofFn step).length ≤ R), hclosed]

lemma closed_word_vertex_iff {R : ℕ} (hR : 0 < R) (h : G)
    (step : Fin R → SignedStep) (n : G)
    (hclosed : wordDisplacement h (List.ofFn step) = 0) (keep : G → Prop) :
    (∀ i : Fin R, keep (wordVertexSite h step n i.castSucc)) ↔
      ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) := by
  constructor
  · intro hi i
    by_cases hb : i.val < R
    · have he : (⟨i.val, hb⟩ : Fin R).castSucc = i := Fin.ext rfl
      simpa only [he] using hi ⟨i.val, hb⟩
    · have he : i = Fin.last R := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [he, wordVertexSite_closed h step n hclosed]
      exact hi ⟨0, hR⟩
  · intro hi i
    exact hi i.castSucc

lemma closed_word_mask {R : ℕ} (hR : 0 < R) (h : G)
    (step : Fin R → SignedStep) (n : G)
    (hclosed : wordDisplacement h (List.ofFn step) = 0) (keep : G → Prop) :
    scalarWalkProduct h (fun _ z => vertexIndicator keep z) n (List.ofFn step) =
      if ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) then 1 else 0 := by
  rw [scalarWalkProduct_ofFn]
  change (∏ i : Fin R, vertexIndicator keep (wordVertexSite h step n i.castSucc)) = _
  by_cases hv : ∀ i : Fin R, keep (wordVertexSite h step n i.castSucc)
  · have hv' := (closed_word_vertex_iff hR h step n hclosed keep).mp hv
    simp [vertexIndicator, hv, hv']
  · have hv' : ¬∀ i : Fin (R + 1), keep (wordVertexSite h step n i) :=
      fun hh => hv ((closed_word_vertex_iff hR h step n hclosed keep).mpr hh)
    rw [ite_eq_right hv']
    obtain ⟨i, hi⟩ := not_forall.mp hv
    exact prod_eq_zero (mem_univ i) (by simp [vertexIndicator, hi])

lemma closed_actual_word_state {J R m : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Qp Q : Finset G) (hQp : ∀ p ∈ Qp, IsPrimaryPrime p) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : G → G → Prop) (L K : ℝ) (h : G) (n : G)
    (hR : 0 < R) (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0)
    (keep : G → Prop) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    scalarWalkProduct h
      (maskedSignedIntegerWeight Q actualPaddingCoefficient eligible (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L K (fun _ => actualPaddingDegreeCut Qp L) h keep)
      n (List.ofFn step) =
      if ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) then
        actualWordCoefficient Qp Q e (fun t => eligible t.tuple) L K step (fun i j => (w j i).val)
          (fun i => paddingActiveState Qp e (wordVertexSite h step n i)) (wordCenteredBits w h step n)
      else 0 := by
  dsimp only
  rw [show maskedSignedIntegerWeight Q actualPaddingCoefficient eligible (actualPaddingVertex Qp)
      (fun d => centeredTuple d.primeFactors) L K (fun _ => actualPaddingDegreeCut Qp L) h keep =
      fun t z => vertexIndicator keep z *
        signedIntegerWeight Q actualPaddingCoefficient (eligible t.tuple) (actualPaddingVertex Qp)
          (centeredTuple t.tuple.primeFactors) L K (actualPaddingDegreeCut Qp L) h t z *
        vertexIndicator keep (z + t.displacement h) from rfl]
  rw [closed_masked_scalar_word hR h _ n hclosed _ _
    (fun z => by unfold vertexIndicator; split_ifs <;> simp)]
  rw [closed_signed_word_factorization Q actualPaddingCoefficient (fun t => eligible t.tuple)
    (actualPaddingVertex Qp) (fun t => centeredTuple t.tuple.primeFactors) L K
    (fun _ => actualPaddingDegreeCut Qp L) h n
    (List.ofFn (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)))
    (actualPaddingVertex_ne_zero Qp)
    (fun t q _ z => centeredTuple_padding_periodic t.tuple.primeFactors h t.tuple
      (fun p hp => (mem_primeFactors.mp hp).2.1) q z) hclosed]
  rw [← actualWordCoefficient_integer_identity w forward padding hprime hdisjoint Qp Q hQp hQ e]
  rw [closed_word_mask hR h _ n hclosed keep]
  split_ifs <;> simp

end MWalksClosedWordStateMask

section MWalksWordDegreeSupport

open Finset
open scoped Classical

lemma paddingStateDeparture_degree_of_ne_zero {m : ℕ} (Qp Q : Finset G)
    (e : Fin m ≃ Qp) (eligible : SignedStep → G → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hn : paddingStateDeparture Qp Q e eligible L K t S T ≠ 0) :
    (S.card : ℝ) ≤ 400 * Real.log L ∧ (T.card : ℝ) ≤ 400 * Real.log L := by
  unfold paddingStateDeparture at hn
  split_ifs at hn with hh
  · exact ⟨hh.2.2.2.1.2, hh.2.2.2.2.2⟩
  · contradiction

lemma all_vertices_of_endpoint_pairs {R : ℕ} (hR : 0 < R)
    (P : Fin (R + 1) → Prop) (hP : ∀ i : Fin R, P i.castSucc ∧ P i.succ) :
    ∀ i, P i := by
  cases R with
  | zero => omega
  | succ R =>
    intro i
    by_cases hi : i.val < R + 1
    · have he : (⟨i.val, hi⟩ : Fin (R + 1)).castSucc = i := Fin.ext rfl
      simpa only [he] using (hP ⟨i.val, hi⟩).1
    · have he : (Fin.last R).succ = i := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      simpa only [he] using (hP (Fin.last R)).2

lemma actualWordCoefficient_degree_of_ne_zero {R J m : ℕ}
    (Qp Q : Finset G) (e : Fin m ≃ Qp) (eligible : SignedStep → G → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → G)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J))
    (hR : 0 < R) (hn : actualWordCoefficient Qp Q e eligible L K step p S bits ≠ 0) :
    ∀ i, ((S i).card : ℝ) ≤ 400 * Real.log L := by
  have hprod : (∏ i : Fin R, paddingStateDeparture Qp Q e eligible L K (step i)
      (S i.castSucc) (S i.succ)) ≠ 0 := (mul_ne_zero_iff.mp hn).1
  apply all_vertices_of_endpoint_pairs hR
  intro i
  apply paddingStateDeparture_degree_of_ne_zero Qp Q e eligible L K (step i)
  exact (prod_ne_zero_iff.mp hprod) i (mem_univ i)

lemma actualWordCoefficient_truncation {R J m : ℕ}
    (Qp Q : Finset G) (e : Fin m ≃ Qp) (eligible : SignedStep → G → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → G)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J))
    (hR : 0 < R) (hL : 1 ≤ L) :
    (if ∀ i, (S i).card ≤ ⌊400 * Real.log L⌋₊
      then actualWordCoefficient Qp Q e eligible L K step p S bits else 0) =
      actualWordCoefficient Qp Q e eligible L K step p S bits := by
  by_cases hn : actualWordCoefficient Qp Q e eligible L K step p S bits = 0
  · simp [hn]
  · have hcard := actualWordCoefficient_degree_of_ne_zero Qp Q e eligible L K step p S bits hR hn
    have hm : ∀ i, (S i).card ≤ ⌊400 * Real.log L⌋₊ := fun i =>
      (Nat.le_floor_iff (mul_nonneg (by norm_num) (Real.log_nonneg hL))).mpr (hcard i)
    exact ite_eq_left hm

end MWalksWordDegreeSupport

section MBoundsActualWordBoolean

open Finset
open scoped Classical

noncomputable def actualWordBoolean {h : G} {J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (Q : Finset G) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (p : Fin R → Fin J → G) (eligible : G → G → Prop) (L K : ℝ)
    (x : BooleanCube (Fintype.card (ActualWordInput data s R m))) : ℝ :=
  let S := fun r => activeState (fun i => x (actualWordQIndex data s R m r i))
  if (∀ r, (S r).card ≤ ⌊400 * Real.log L⌋₊) ∧
      (prohibitedWordKeepCircuit data.pairs h s (actualWordBadIndex data s R m)).eval x = true
    then actualWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step p S
      (fun k => x (actualWordPIndex data s R m k))
    else 0

lemma actualWordBoolean_integer {h : G} {J M R m : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (Q : Finset G)
    (hQ : Q ⊆ retainedPrimeDivisors data.Q) (e : Fin m ≃ data.Q)
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (eligible : G → G → Prop) (L K : ℝ) (hL : 1 ≤ L) (n : G)
    (hR : 0 < R) (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    actualWordBoolean data s Q e step (fun i j => (w j i).val) eligible L K
      (actualWordIntegerBits data s e step label n) =
    scalarWalkProduct h
      (maskedSignedIntegerWeight Q actualPaddingCoefficient eligible (actualPaddingVertex data.Q)
        (fun d => centeredTuple d.primeFactors) L K (fun _ => actualPaddingDegreeCut data.Q L)
        h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z))
      n (List.ofFn step) := by
  dsimp only
  let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
  let x := actualWordIntegerBits data s e step label n
  have hS (r : Fin (R + 1)) :
      activeState (fun i => x (actualWordQIndex data s R m r i)) =
        paddingActiveState data.Q e (wordVertexSite h step n r) := by
    unfold paddingActiveState
    congr 1
    funext i
    exact actualWordQIndex_eval data s e step label n r i
  have hbits : (fun k => x (actualWordPIndex data s R m k)) = wordCenteredBits w h step n :=
    funext (actualWordPIndex_eval data s e w step label hlabel n)
  have hmask : (prohibitedWordKeepCircuit data.pairs h s
      (actualWordBadIndex data s R m)).eval x = true ↔
      ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (wordVertexSite h step n r) :=
    prohibitedWordKeepCircuit_eval data.pairs h s data.whole_squarefree _ _ x
      (actualWordBadIndex_eval data s e step label n)
  rw [closed_actual_word_state w forward padding hprime hdisjoint data.Q Q
    data.primeQ hQ e eligible L K h n hR hclosed]
  change actualWordBoolean data s Q e step (fun i j => (w j i).val) eligible L K x = _
  simp only [actualWordBoolean, hS, hbits, hmask]
  let S := fun r => paddingActiveState data.Q e (wordVertexSite h step n r)
  let coeff := actualWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step
    (fun i j => (w j i).val) S (wordCenteredBits w h step n)
  have ht : (if ∀ r, (S r).card ≤ ⌊400 * Real.log L⌋₊ then coeff else 0) = coeff :=
    actualWordCoefficient_truncation data.Q Q e (fun t => eligible t.tuple) L K step
      (fun i j => (w j i).val) S _ hR hL
  dsimp only [S, coeff, step] at ht ⊢
  by_cases hm : ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
      (wordVertexSite h (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)) n r)
  · simpa [hm] using ht
  · simp [hm]

end MBoundsActualWordBoolean

section MBoundsActualWordComparison

open Finset Filter
open scoped Classical

lemma ProhibitedPrimeFamily.pair_primeFactors_card {h : G} {J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (dq : G × G) (hdq : dq ∈ data.pairs) :
    (dq.2 * dq.1).primeFactors.card ≤ J + M := by
  rw [primeFactors_mul (data.padding_squarefree _ hdq).ne_zero
    (data.tuple_squarefree _ hdq).ne_zero]
  have hh := card_union_le dq.2.primeFactors dq.1.primeFactors
  rw [data.tuple_card _ hdq] at hh
  have hq := data.padding_card _ hdq
  omega

end MBoundsActualWordComparison
