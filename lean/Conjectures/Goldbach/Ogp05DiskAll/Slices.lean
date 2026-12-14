import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Partition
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

section MBoundsTraceDesignationSlices

open Finset
open scoped Classical

theorem prohibited_designation_sum_eq_slices {α : Type*} {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (keep : α → Finset (Fin R × Fin J) → Prop) :
    (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (keep a),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) =
    ∑ U : Finset (Fin R × Fin J),
      ∑ a ∈ F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ keep a U),
        prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U := by
  symm
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hset : (univ : Finset (Finset (Fin R × Fin J))).filter
      (fun U => U ⊆ nonsingletonSlots (label a) ∧ keep a U) =
      (nonsingletonSlots (label a)).powerset.filter (keep a) := by
    ext U
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
  rw [← sum_filter, hset, sum_filter]

theorem prohibited_designated_sum_eq_lit_filter {α : Type*} {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) :
    (∑ a ∈ F, prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) =
      ∑ a ∈ F.filter (fun a => LitConsistent (nonsingletonSlots (label a) \ U) (label a)
        (tupleForcedTarget data hB (word a) (label a))),
        designatedReciprocal (fun p : ↥(data.P ∪ data.Q) => gnorm p.val)
          (singletonLabels (label a)) (nonsingletonSlots (label a) \ U) U (label a) *
          (data.residueLaw B hB).average
            (fun x => weight a x * |prohibitedWordDifference data hB s D (word a) (label a) base U x|) := by
  simp only [prohibitedDesignatedTerm, sum_filter]

theorem prohibited_designation_sum_le {α : Type*} {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (keep : α → Finset (Fin R × Fin J) → Prop) (A : ℝ)
    (hA : ∀ U : Finset (Fin R × Fin J),
      (∑ a ∈ F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ keep a U),
        prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ A) :
    (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (keep a),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤
        (2 : ℝ) ^ (R * J) * A := by
  calc
    _ = ∑ U : Finset (Fin R × Fin J),
        ∑ a ∈ F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ keep a U),
          prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U :=
      prohibited_designation_sum_eq_slices data hB s D F word label base weight keep
    _ ≤ ∑ _U : Finset (Fin R × Fin J), A := sum_le_sum (fun U _ => hA U)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

end MBoundsTraceDesignationSlices

section MBoundsGoodTraceTotal

open Finset Filter
open scoped Classical

theorem eventually_prohibited_good_trace_total (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : G) (J M B s D k S : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
      (P : Fin J → Finset G) (Q : Finset G)
      (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
      (hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
      (label : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
        Fin (2 * k) × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cut : Fin (2 * k))
      (u : G → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → G → Prop)
      (g : G → ℝ) (K : ℝ)
      (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → G → Prop)
      (next : ColumnPrimeAssignment J (2 * k) P → ℕ → G → G → G)
      (origin : (↥(data.P ∪ data.Q) → Fin B) → G),
      1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      (∀ j, ∀ p ∈ P j, IsPrimaryPrime p) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
      2 * k ≤ D → (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      (∀ a ∈ F, ∀ y z, (∀ i, i ∉ univ.image (label a) → y i = z i) → weight a y = weight a z) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 → MainPaddingTests Subtype.val h B
        (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
      h ≠ 0 → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      0 ≤ K → (∀ q, 0 ≤ u q) → (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ a ∈ F, columnSingletonCount a.1 ≤ S) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤
        retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) →
      Real.exp (108 * L) *
        (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
          (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
            (tupleColumnPattern a.1 hR forward (fun i => (a.2 i).val) j)
            hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
          prohibitedDesignatedTerm data hB s D
            (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base (weight a) U) ≤
      (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_tuple_perfectRows_budget,
    eventually_good_trace_cost W hW] with L hL hbudget hcost
  intro h J M B s D k S data hB P Q F hR forward label base weight cut u eligible g K extra next origin
    hJ hklo hkhi hS hprime hdisjoint hpairs hRD hlabel hweight hpadding hh hs hsL
    hleft hright hK hu hmass hsingle hw hpad
  let word (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
    columnTupleWord a.1 forward (fun i => (a.2 i).val)
  let keep (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
      (U : Finset (Fin (2 * k) × Fin J)) := U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
    (tupleColumnPattern a.1 hR forward (fun i => (a.2 i).val) j)
    hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊
  let A := (2 : ℝ) ^ (2 * S) * ((Fintype.card (BudgetColumnArrayCode J (4 * k) L) : ℝ) *
    K ^ (2 * k) * (2 * W) ^ (J * k + S))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hslice (U : Finset (Fin (2 * k) × Fin J)) :
      (∑ a ∈ F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ keep a U),
        prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ A := by
    let E := (F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ keep a U)).filter
      (fun a => LitConsistent (nonsingletonSlots (label a) \ U) (label a)
        (tupleForcedTarget data hB (word a) (label a)))
    have hEF : E ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    rw [prohibited_designated_sum_eq_lit_filter]
    apply good_designated_word_sum data hB P Q E hR forward hprime hdisjoint
      (fun a ha => hpairs a (hEF ha)) hRD label (fun a ha => hlabel a (hEF ha)) base U
      (fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).2.1)
      (fun _ ha => (mem_filter.mp ha).2) weight
      (fun a ha => hweight a (hEF ha)) (fun a ha => hpadding a (hEF ha)) hh hs cut
      (fun a ha => hleft a (hEF ha)) (fun a ha => hright a (hEF ha))
      L K (2 * W) hL (by exact_mod_cast (mul_le_mul_of_nonneg_left hkhi (by norm_num : (0 : ℝ) ≤ 2)))
      hsL (Nat.floor_le (Real.rpow_nonneg (by linarith) _)) ?_ ?_
      u eligible g extra next origin hK (by linarith) hu hmass
      (fun a ha => (hsingle a (hEF ha)).trans (by omega))
      (fun a ha => hw a (hEF ha)) (fun a ha => hpad a (hEF ha))
    · intro a ha
      rw [tuple_label_perfectRows a.1 hdisjoint _ Subtype.val_injective _ (hlabel a (hEF ha))]
      apply hbudget J (2 * k) P a.1 U cut
      · exact (show (columnSingletonCount a.1 : ℝ) ≤ S by exact_mod_cast hsingle a (hEF ha)).trans hS
      · exact (show (U.card : ℝ) ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ by
          exact_mod_cast (mem_filter.mp (mem_filter.mp ha).1).2.2.1).trans
          (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    · intro a ha
      exact (mem_filter.mp (mem_filter.mp ha).1).2.2.2
  have htotal := prohibited_designation_sum_le data hB s D F word label base weight keep A
    (by
      intro U
      convert hslice U using 1
      apply sum_congr
      · ext a
        simp only [mem_filter]
      · intro a _
        rfl)
  have hexp : 2 * k * J ≤ 4 * k * J :=
    Nat.mul_le_mul_right J (Nat.mul_le_mul_right k (by decide : 2 ≤ 4))
  have htotal' := htotal.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hexp) hA)
  convert (mul_le_mul_of_nonneg_left htotal' (Real.exp_pos (108 * L)).le).trans
    (by simpa only [mul_assoc] using hcost J k S K A hJ hklo hkhi hS hK le_rfl) using 1
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr
  · ext U
    simp only [mem_filter, keep]
  · intro U _
    rfl

end MBoundsGoodTraceTotal

section MBoundsTraceFourBounds

open Finset
open scoped Classical

theorem prohibited_trace_four_bounds {α : Type*} {h : G} {J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hdep : ∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) →
      weight a x = weight a y)
    (Smax Umax : ℕ) (rankBad : α → Finset (Fin R × Fin J) → Prop)
    (single unlit rank good : ℝ)
    (hsingle : (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card),
      |prohibitedCenteredAverage data hB s D (word a) (label a) (weight a)|) ≤ single)
    (hunlit : (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
      ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
      (fun U => Umax < U.card),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ unlit)
    (hrank : (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (rankBad a),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ rank)
    (hgood : (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
      ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ ¬rankBad a U),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ good) :
    (∑ a ∈ F, |prohibitedCenteredAverage data hB s D (word a) (label a) (weight a)|) ≤
      single + unlit + rank + good := by
  have hnonneg (a : α) (ha : a ∈ F) (U : Finset (Fin R × Fin J)) :
      0 ≤ prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U :=
    prohibitedDesignatedTerm_nonneg data hB s D (word a) (label a) base (weight a) (hw a ha) U
  have hr : (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
      ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ rankBad a U),
      prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U) ≤ rank := by
    apply le_trans _ hrank
    calc
      _ ≤ ∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
          ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter (rankBad a),
          prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U := by
        apply sum_le_sum
        intro a ha
        apply sum_le_sum_of_subset_of_nonneg
        · intro U hU
          exact mem_filter.mpr ⟨(mem_filter.mp hU).1, (mem_filter.mp hU).2.2⟩
        · intro U _ _
          exact hnonneg a (mem_filter.mp ha).1 U
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro a ha _
        exact sum_nonneg (fun U _ => hnonneg a ha U)
  exact (prohibited_trace_class_bound data hB s D F word label base weight hw hdep
    Smax Umax rankBad).trans (add_le_add (add_le_add (add_le_add hsingle hunlit) hr) hgood)

end MBoundsTraceFourBounds
