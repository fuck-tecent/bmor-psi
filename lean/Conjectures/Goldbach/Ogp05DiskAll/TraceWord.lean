import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Partition
import Conjectures.Goldbach.Ogp05DiskAll.Closed
import Conjectures.Goldbach.Ogp00ElliottAll.Trace26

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

section MWalksProhibitedWordIdentity

open Finset
open scoped Classical

lemma centeredTuple_column {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : G) :
    centeredTuple (columnTuple w i).primeFactors n =
      ∏ j, ((if ((w j i).val : G) ∣ n then (1 : ℝ) else 0) - (gnorm (w j i).val : ℝ)⁻¹) := by
  unfold centeredTuple
  rw [columnTuple_primeFactors w i hprime hdisjoint, prod_image]
  exact fun _ _ _ _ he => selectedPrimeValues_injective (fun j => w j i) hdisjoint he

theorem lifted_tuple_center_product {h : G} {J M R B : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    scalarWalkProduct h (fun t n => centeredTuple t.tuple.primeFactors n)
      (data.residueOrigin x) (columnTupleWord w forward padding) =
      ∏ t : Fin R × Fin J,
        ((if ((label t).val : G) ∣ liftDigit (label t).val (x (label t)).val +
            wordDisplacement h ((columnTupleWord w forward padding).take t.1.val)
          then (1 : ℝ) else 0) - (gnorm (label t).val : ℝ)⁻¹) := by
  simp only [columnTupleWord]
  rw [scalarWalkProduct_ofFn, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [centeredTuple_column w i hprime hdisjoint]
  apply prod_congr rfl
  intro j _
  rw [← hlabel i j]
  simp only [data.residueOrigin_divisibility]
  rfl

theorem lifted_catalog_mask_product {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s D : ℕ) (step : Fin R → SignedStep)
    (hR : 0 < R) (hRD : R ≤ D) (hclosed : wordDisplacement h (List.ofFn step) = 0)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    scalarWalkProduct h (fun _ n =>
      if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then (0 : ℝ) else 1)
      (data.residueOrigin x) (List.ofFn step) =
      attachedCatalogAvoidance data s B D (List.ofFn step) x := by
  rw [scalarWalkProduct_ofFn]
  have hc := attachedCatalogAvoidance_eq_departure_product data s B D (List.ofFn step)
    (by simpa only [List.length_ofFn] using hRD)
    (by simpa only [List.length_ofFn] using hR) hclosed x (data.residueOrigin x)
    (data.residueOrigin_spec x)
  apply Eq.trans _ hc.symm
  apply Fintype.prod_equiv (finCongr (List.length_ofFn (f := step))).symm
  intro i
  rfl

theorem closed_masked_word_eq_centered_product {h : G} {J M R B : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (s D : ℕ) (hR : 0 < R) (hRD : R ≤ D)
    (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0)
    (Q : Finset G) (u : G → ℝ) (eligible : SignedStep → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : SignedStep → G → Prop)
    (hg : ∀ n, g n ≠ 0) (x : ↥(data.P ∪ data.Q) → Fin B) :
    let mask := fun n => if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n
      then (0 : ℝ) else 1
    scalarWalkProduct h (fun t n => mask n *
      signedIntegerWeight Q u (eligible t) g (centeredTuple t.tuple.primeFactors)
        L K (extra t) h t n * mask (n + t.displacement h))
      (data.residueOrigin x) (columnTupleWord w forward padding) =
      data.residueValue
        (fun n => scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h)
          n (columnTupleWord w forward padding)) x *
      (∏ t : Fin R × Fin J,
        ((if ((label t).val : G) ∣ liftDigit (label t).val (x (label t)).val +
            wordDisplacement h ((columnTupleWord w forward padding).take t.1.val)
          then (1 : ℝ) else 0) - (gnorm (label t).val : ℝ)⁻¹)) *
      attachedCatalogAvoidance data s B D (columnTupleWord w forward padding) x := by
  dsimp only
  unfold columnTupleWord
  rw [closed_masked_scalar_word hR h _ (data.residueOrigin x) hclosed _ _
    (fun n => by split_ifs <;> simp)]
  rw [closed_signed_word_factorization Q u eligible g
    (fun t n => centeredTuple t.tuple.primeFactors n) L K extra h (data.residueOrigin x)
    (List.ofFn (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i))) hg
    (fun t q _ n => centeredTuple_padding_periodic t.tuple.primeFactors h t.tuple
      (fun p hp => (mem_primeFactors.mp hp).2.1) q n) hclosed]
  have hc := lifted_tuple_center_product data w forward padding hprime hdisjoint label hlabel x
  unfold columnTupleWord at hc
  rw [hc]
  rw [lifted_catalog_mask_product data s D _ hR hRD hclosed x]
  rfl

theorem closed_masked_word_average {h : G} {J M R B : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (s D : ℕ) (hR : 0 < R) (hRD : R ≤ D)
    (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0)
    (Q : Finset G) (u : G → ℝ) (eligible : SignedStep → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : SignedStep → G → Prop) (hg : ∀ n, g n ≠ 0) :
    let mask := fun n => if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n
      then (0 : ℝ) else 1
    (data.residueLaw B hB).average (fun x => scalarWalkProduct h (fun t n => mask n *
      signedIntegerWeight Q u (eligible t) g (centeredTuple t.tuple.primeFactors)
        L K (extra t) h t n * mask (n + t.displacement h))
      (data.residueOrigin x) (columnTupleWord w forward padding)) =
    prohibitedCenteredAverage data hB s D (columnTupleWord w forward padding) label
      (data.residueValue (fun n => scalarWalkProduct h
        (retainedEdgeDeparture Q u eligible g L K extra h) n (columnTupleWord w forward padding))) := by
  dsimp only
  unfold prohibitedCenteredAverage
  apply congrArg (data.residueLaw B hB).average
  funext x
  exact closed_masked_word_eq_centered_product data w forward padding hprime hdisjoint
    label hlabel s D hR hRD hclosed Q u eligible g L K extra hg x

end MWalksProhibitedWordIdentity

section MBoundsMaskedClosedWordAverage

open scoped Classical

theorem maskedClosedWord_residue_average {h : G} {J M R B : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (s budget : ℕ) (hR : 0 < R) (hRD : R ≤ budget)
    (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0)
    (Q : Finset G) (u : G → ℝ) (eligible : G → G → Prop) (g : G → ℝ)
    (L K : ℝ) (extra : G → G → Prop) (hg : ∀ n, g n ≠ 0) :
    (data.residueLaw B hB).average (fun x => scalarWalkProduct h
      (maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
        L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n))
      (data.residueOrigin x) (columnTupleWord w forward padding)) =
      prohibitedCenteredAverage data hB s budget (columnTupleWord w forward padding) label
        (data.residueValue (fun n => scalarWalkProduct h
          (retainedEdgeDeparture Q u (fun t => eligible t.tuple) g L K
            (fun t => extra t.tuple) h) n (columnTupleWord w forward padding))) := by
  have hw : maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n) =
      fun t n =>
        (if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then (0 : ℝ) else 1) *
          signedIntegerWeight Q u (eligible t.tuple) g (centeredTuple t.tuple.primeFactors)
            L K (extra t.tuple) h t n *
          (if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (n + t.displacement h)
            then (0 : ℝ) else 1) := by
    funext t n
    by_cases hn : ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n <;>
      by_cases hm : ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
        (n + t.displacement h) <;>
      simp [maskedSignedIntegerWeight, vertexIndicator, hn, hm]
  rw [hw]
  exact closed_masked_word_average data hB w forward padding hprime hdisjoint label hlabel
    s budget hR hRD hclosed Q u (fun t => eligible t.tuple) g L K
    (fun t => extra t.tuple) hg

end MBoundsMaskedClosedWordAverage

section MWalksProhibitedWeightSupport

open Finset
open scoped Classical

lemma retainedEdgeDeparture_le_crude (Q : Finset G) (u : G → ℝ)
    (eligible : SignedStep → G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : SignedStep → G → Prop) (h : G) (hL : 0 ≤ L)
    (hu : ∀ q, 0 ≤ u q) (hub : ∀ q, u q ≤ crudePaddingWeight q)
    (hg : ∀ n, 1 ≤ (g n) ^ 2) (t : SignedStep) (n : G) :
    retainedEdgeDeparture Q u eligible g L K extra h t n ≤ L * crudePaddingWeight t.padding := by
  unfold retainedEdgeDeparture
  split_ifs
  · exact (div_le_self (mul_nonneg hL (hu _)) (hg n)).trans
      (mul_le_mul_of_nonneg_left (hub _) hL)
  · exact mul_nonneg hL (by unfold crudePaddingWeight; positivity)

theorem retained_word_le_crude {R : ℕ}
    (Q : Finset G) (u : G → ℝ) (eligible : SignedStep → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : SignedStep → G → Prop)
    (h : G) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (hub : ∀ q, u q ≤ crudePaddingWeight q) (hg : ∀ n, 1 ≤ (g n) ^ 2)
    (step : Fin R → SignedStep) (n : G) :
    scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step) ≤
      ∏ i, L * crudePaddingWeight (step i).padding := by
  rw [scalarWalkProduct_ofFn]
  apply prod_le_prod₀
  · intro i _
    exact retainedEdgeDeparture_nonneg Q u eligible g L K extra h hL hu _ _
  · intro i _
    exact retainedEdgeDeparture_le_crude Q u eligible g L K extra h hL hu hub hg _ _

theorem retained_word_padding_divisibility {R : ℕ}
    (Q : Finset G) (u : G → ℝ) (eligible : SignedStep → G → Prop)
    (g : G → ℝ) (L K : ℝ) (extra : SignedStep → G → Prop)
    (h : G) (step : Fin R → SignedStep) (n : G)
    (hn : scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h)
      n (List.ofFn step) ≠ 0) (i : Fin R) :
    ((step i).padding : G) ∣ n + wordDisplacement h ((List.ofFn step).take i.val) := by
  rw [scalarWalkProduct_ofFn] at hn
  have hi : retainedEdgeDeparture Q u eligible g L K extra h (step i)
      (n + wordDisplacement h ((List.ofFn step).take i.val)) ≠ 0 := by
    intro hi
    exact hn (prod_eq_zero (mem_univ i) hi)
  unfold retainedEdgeDeparture at hi
  split_ifs at hi with ht
  · exact ht.2.2.1
  · exact (hi rfl).elim

theorem lifted_retained_word_padding_tests {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (Q : Finset G) (u : G → ℝ)
    (eligible : SignedStep → G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : SignedStep → G → Prop) (step : Fin R → SignedStep)
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : data.residueValue (fun n => scalarWalkProduct h
      (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step)) x ≠ 0) :
    MainPaddingTests Subtype.val h B (List.ofFn step) x := by
  intro k p hp
  have hk : k.val < R := by simpa only [List.length_ofFn] using k.isLt
  let i : Fin R := ⟨k.val, hk⟩
  have he : (List.ofFn step).get k = step i := by
    change (List.ofFn step)[k.val] = step i
    simp only [List.getElem_ofFn]
    rfl
  rw [he] at hp
  have hd := retained_word_padding_divisibility Q u eligible g L K extra h step
    (data.residueOrigin x) hx i
  have hpdiv : (p.val : G) ∣ data.residueOrigin x +
      wordDisplacement h ((List.ofFn step).take k.val) :=
    (show (p.val : G) ∣ ((step i).padding : G) by
      exact_mod_cast (mem_primeFactors.mp hp).2.1).trans hd
  exact (residue_offset_divisibility (resDigit p.val ((x p).val)) _ _
    (data.residueOrigin_spec x p)).mp hpdiv

end MWalksProhibitedWeightSupport
