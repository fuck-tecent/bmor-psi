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

section MWalksProhibitedHighRankDecay

open Finset Filter
open scoped Classical

theorem eventually_prohibited_high_rank_decay (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : G), (gnorm h : ℝ) ≤ Real.exp L → ∀ (J R M Q D Y H Z s N : ℕ)
      (data : ProhibitedPrimeFamily h J M)
      (hZ : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ Z)
      (P : Fin J → Finset G)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → G)))
      (forward : Fin R → Bool) (j : Fin J) (perfect : Finset (Fin R)) (cut : Fin R)
      (label : (ColumnPrimeAssignment J R P × (Fin R → G)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin Z) (U : Finset (Fin R × Fin J))
      (weight : (ColumnPrimeAssignment J R P × (Fin R → G)) →
        (↥(data.P ∪ data.Q) → Fin Z) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → G)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, P l ⊆ data.P) →
      (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
      primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) → 1 ≤ primeHarmonicMass (P j) →
      (∀ l, ∀ p ∈ P l, IsPrimaryPrime p) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ p ∈ data.P, H ≤ gnorm p) → (∀ p ∈ data.P, gnorm p ≤ Y) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, a.2 i) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, gnorm (a.2 i) ≤ Q) →
      (∀ a ∈ F, ∀ i, gnorm (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward a.2 j)
        (by change 0 < R; omega) h perfect cut ⌊L ^ (1 / 50 : ℝ)⌋₊) →
      (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      (∀ a ∈ F, perfect ⊆ perfectRows (label a) U) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, U ⊆ nonsingletonSlots (label a)) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
        MainPaddingTests Subtype.val h Z (columnTupleWord a.1 forward a.2) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, prohibitedDesignatedTerm data hZ s N
        (columnTupleWord a.1 forward a.2) (label a) base (weight a) U) ≤
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [eventually_weighted_high_rank_words Cj Cm Cw hCj hCm hCw] with L hdecay
  intro h hhNorm J R M Q D Y H Z s N data hZ P F forward j perfect cut label base U weight cap W
    hR hRL hJ hM hT hRp hP hmass hQmass hV hprime hdisjoint hlo hY hQ hD hYexp hH
    hpairs hq hd hrank hlabel hperfect hW hWexp hU hcap hw hwcap hpadding hcost
  let E := F.filter (fun a => LitConsistent (nonsingletonSlots (label a) \ U) (label a)
    (tupleForcedTarget data hZ (columnTupleWord a.1 forward a.2) (label a)))
  have hEF : E ⊆ F := filter_subset _ _
  obtain ⟨origin, horigin⟩ := ambient_tuple_lit_origins E
    (fun a => a.1) Z Subtype.val data.prime Subtype.val_injective
    (fun p => hZ _ p.property) label (fun a ha => hlabel a (hEF ha)) U
    (fun a i => wordDisplacement h ((columnTupleWord a.1 forward a.2).take i.val))
    base perfect (fun a ha => hperfect a (hEF ha)) (fun a ha => (mem_filter.mp ha).2)
  have hlow : ∀ a ∈ E, ∀ p ∈ nonsingletonLabels (label a), (H : ℝ) ≤ gnorm p.val := by
    intro a ha p hp
    have hn : 0 < (labelOccurrences (label a) p).card :=
      lt_of_lt_of_le (by norm_num) (mem_filter.mp hp).2
    obtain ⟨t, ht⟩ := card_pos.mp hn
    have he : label a t = p := (mem_filter.mp ht).2
    rw [← he, hlabel a (hEF ha) t.1 t.2]
    exact_mod_cast hlo _ (hP t.2 (a.1 t.2 t.1).property)
  have hb := hdecay h hhNorm ↥(data.P ∪ data.Q) J R M Q D Y H Z P data.Q E forward j perfect cut
    (fun w q => origin (w, q)) Subtype.val (fun p => (data.prime p).pos)
    (fun p => hZ _ p.property) label
    (fun a => tupleForcedTarget data hZ (columnTupleWord a.1 forward a.2) (label a))
    base U weight (fun a => attachedCatalogAvoidance data s Z N (columnTupleWord a.1 forward a.2))
    cap W hR hRL hJ hM hT hRp hmass hQmass hV hprime hdisjoint
    (fun p hp => hlo p (hP j hp)) (fun p hp => hY p (hP j hp)) hQ hD hYexp hH
    (fun a ha => hq a (hEF ha)) (fun a ha => hd a (hEF ha))
    (fun a ha i => data.padding_squarefree _ (hpairs a (hEF ha) i))
    (fun a ha i => data.padding_pool _ (hpairs a (hEF ha) i))
    (fun a ha i => data.padding_card _ (hpairs a (hEF ha) i))
    (fun a ha => hrank a (hEF ha))
    (fun a ha i hi => horigin a ha i hi j) hW hWexp Subtype.val_injective
    (fun a ha => hU a (hEF ha)) hlow
    (fun a ha => supplied_tuple_padding_disjoint data a.1 a.2
      (hpairs a (hEF ha)) hprime hdisjoint)
    (fun a ha => supplied_tuple_label_seen data a.1 forward a.2 (hpairs a (hEF ha))
      hprime hdisjoint (label a) (hlabel a (hEF ha)))
    (fun a ha p hp => ⟨⟨p, data.supplied_word_support_subset _
      (columnTupleWord_pairs data a.1 forward a.2 (hpairs a (hEF ha))) hp⟩, rfl⟩)
    (fun a ha => hcap a (hEF ha)) (fun a ha => hw a (hEF ha))
    (fun a ha => hwcap a (hEF ha))
    (fun _ _ _ => witnessAvoidance_abs_le_one _ _)
    (fun a ha x hx => supplied_tuple_padding_retained data a.1 forward a.2
      (hpairs a (hEF ha)) hprime hdisjoint (label a) (hlabel a (hEF ha)) x
      (hpadding a (hEF ha) x hx))
    (fun a ha => hcost a (hEF ha))
  apply le_trans _ hb
  simp only [E, sum_filter, prohibitedDesignatedTerm, prohibitedWordDifference]
  rfl

end MWalksProhibitedHighRankDecay

section MWalksHighRankTraceSlices

open Finset
open scoped Classical

noncomputable def highRankTraceSlice {J R : ℕ} {P : Fin J → Finset G}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (ColumnPrimeAssignment J R P × (Fin R → G)))
    (label : (ColumnPrimeAssignment J R P × (Fin R → G)) → Fin R × Fin J → ι)
    (forward : Fin R → Bool) (hR : 0 < R) (h : G) (r : ℕ) (cut : Fin R)
    (U : Finset (Fin R × Fin J)) (perfect : Finset (Fin R)) (j : Fin J) :=
  F.filter (fun a => U ⊆ nonsingletonSlots (label a) ∧ perfectRows (label a) U = perfect ∧
    ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j) hR h perfect cut r)

theorem prohibited_high_rank_sum_le_slices {h : G} {J M R B : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (r : ℕ) (F : Finset (ColumnPrimeAssignment J R P × (Fin R → G)))
    (label : (ColumnPrimeAssignment J R P × (Fin R → G)) →
      Fin R × Fin J → ↥(data.P ∪ data.Q))
    (forward : Fin R → Bool) (hR : 0 < R) (cut : Fin R)
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (ColumnPrimeAssignment J R P × (Fin R → G)) →
      (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x) :
    (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
      (fun U => ∃ j, ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j)
        hR h (perfectRows (label a) U) cut r),
      prohibitedDesignatedTerm data hB s D (columnTupleWord a.1 forward a.2)
        (label a) base (weight a) U) ≤
      ∑ U : Finset (Fin R × Fin J), ∑ perfect : Finset (Fin R), ∑ j : Fin J,
        ∑ a ∈ highRankTraceSlice F label forward hR h r cut U perfect j,
          prohibitedDesignatedTerm data hB s D (columnTupleWord a.1 forward a.2)
            (label a) base (weight a) U := by
  let T a U := prohibitedDesignatedTerm data hB s D (columnTupleWord a.1 forward a.2)
    (label a) base (weight a) U
  let S a U perfect j := U ⊆ nonsingletonSlots (label a) ∧
    perfectRows (label a) U = perfect ∧
    ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j) hR h perfect cut r
  have hT a (ha : a ∈ F) U : 0 ≤ T a U :=
    prohibitedDesignatedTerm_nonneg data hB s D _ _ base _ (hw a ha) U
  have hnonneg a (ha : a ∈ F) U perfect j :
      0 ≤ if S a U perfect j then T a U else 0 := by
    split_ifs
    · exact hT a ha U
    · exact le_rfl
  have hpoint a (ha : a ∈ F) U (hU : U ∈ (nonsingletonSlots (label a)).powerset.filter
      (fun U => ∃ j, ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j)
        hR h (perfectRows (label a) U) cut r)) :
      T a U ≤ ∑ perfect : Finset (Fin R), ∑ j : Fin J, if S a U perfect j then T a U else 0 := by
    obtain ⟨hU, j, hj⟩ := mem_filter.mp hU
    have hs : S a U (perfectRows (label a) U) j := ⟨mem_powerset.mp hU, rfl, hj⟩
    calc
      T a U = if S a U (perfectRows (label a) U) j then T a U else 0 := (ite_eq_left hs).symm
      _ ≤ ∑ j : Fin J, if S a U (perfectRows (label a) U) j then T a U else 0 :=
        single_le_sum (f := fun j => if S a U (perfectRows (label a) U) j then T a U else 0)
          (fun j _ => hnonneg a ha U _ j) (mem_univ j)
      _ ≤ _ := single_le_sum
        (f := fun perfect => ∑ j : Fin J, if S a U perfect j then T a U else 0)
        (fun perfect _ => sum_nonneg (fun j _ => hnonneg a ha U perfect j))
        (mem_univ (perfectRows (label a) U))
  calc
    _ ≤ ∑ a ∈ F, ∑ U : Finset (Fin R × Fin J), ∑ perfect : Finset (Fin R), ∑ j : Fin J,
        if S a U perfect j then T a U else 0 := by
      apply sum_le_sum
      intro a ha
      apply (sum_le_sum (fun U hU => hpoint a ha U hU)).trans
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro U _ _
      exact sum_nonneg (fun perfect _ => sum_nonneg (fun j _ => hnonneg a ha U perfect j))
    _ = _ := by
      simp only [highRankTraceSlice, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      rw [sum_comm]
      apply sum_congr rfl
      intro perfect _
      rw [sum_comm]

theorem prohibited_high_rank_sum_le_uniform_slices {h : G} {J M R B : ℕ} {P : Fin J → Finset G}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
    (s D : ℕ) (r : ℕ) (F : Finset (ColumnPrimeAssignment J R P × (Fin R → G)))
    (label : (ColumnPrimeAssignment J R P × (Fin R → G)) →
      Fin R × Fin J → ↥(data.P ∪ data.Q))
    (forward : Fin R → Bool) (hR : 0 < R) (cut : Fin R)
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (ColumnPrimeAssignment J R P × (Fin R → G)) →
      (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x) (E : ℝ)
    (hE : ∀ U perfect j,
      (∑ a ∈ highRankTraceSlice F label forward hR h r cut U perfect j,
        prohibitedDesignatedTerm data hB s D (columnTupleWord a.1 forward a.2)
          (label a) base (weight a) U) ≤ E) :
    (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
      (fun U => ∃ j, ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j)
        hR h (perfectRows (label a) U) cut r),
      prohibitedDesignatedTerm data hB s D (columnTupleWord a.1 forward a.2)
        (label a) base (weight a) U) ≤ (2 : ℝ) ^ (R * J) * 2 ^ R * J * E := by
  apply (prohibited_high_rank_sum_le_slices data hB s D r F label forward hR cut base weight hw).trans
  calc
    _ ≤ ∑ _U : Finset (Fin R × Fin J), ∑ _perfect : Finset (Fin R), ∑ _j : Fin J, E :=
      sum_le_sum (fun U _ => sum_le_sum (fun perfect _ => sum_le_sum (fun j _ => hE U perfect j)))
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      ring

end MWalksHighRankTraceSlices

section MWalksHighRankTraceTotal

open Finset Filter
open scoped Classical

theorem eventually_prohibited_high_rank_total (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : G), (gnorm h : ℝ) ≤ Real.exp L → ∀ (J R M Q D Y H B s N : ℕ)
      (data : ProhibitedPrimeFamily h J M)
      (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
      (P : Fin J → Finset G)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → G)))
      (forward : Fin R → Bool) (cut : Fin R)
      (label : (ColumnPrimeAssignment J R P × (Fin R → G)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (ColumnPrimeAssignment J R P × (Fin R → G)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → G)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, P l ⊆ data.P) →
      (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
      primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      (∀ l, ∀ p ∈ P l, IsPrimaryPrime p) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ p ∈ data.P, H ≤ gnorm p) → (∀ p ∈ data.P, gnorm p ≤ Y) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, a.2 i) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, gnorm (a.2 i) ≤ Q) →
      (∀ a ∈ F, ∀ i j, gnorm (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
        MainPaddingTests Subtype.val h B (columnTupleWord a.1 forward a.2) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
        (fun U => ∃ j, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward a.2 j)
          (by change 0 < R; omega) h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
        prohibitedDesignatedTerm data hB s N (columnTupleWord a.1 forward a.2)
          (label a) base (weight a) U) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_prohibited_high_rank_decay Cj Cm Cw hCj hCm hCw,
    eventually_rank_slice_decay Cj hCj] with L hdecay hslice
  intro h hhNorm J R M Q D Y H B s N data hB P F forward cut label base weight cap W
    hR hRL hJ hM hT hRp hP hmass hQmass hV hprime hdisjoint hlo hY hQ hD hYexp hH
    hpairs hq hd hlabel hW hWexp hcap hw hwcap hpadding hcost
  refine le_trans ?_ (hslice R J hRL hJ)
  apply prohibited_high_rank_sum_le_uniform_slices data hB s N _ F label forward (by omega)
    cut base weight hw
  intro U perfect j
  let E := highRankTraceSlice F label forward (show 0 < R by omega) h
    ⌊L ^ (1 / 50 : ℝ)⌋₊ cut U perfect j
  have hEF : E ⊆ F := filter_subset _ _
  exact hdecay h hhNorm J R M Q D Y H B s N data hB P E forward j perfect cut label base U weight cap W
    hR hRL hJ hM hT hRp hP hmass hQmass (hV j) hprime hdisjoint hlo hY hQ hD hYexp hH
    (fun a ha => hpairs a (hEF ha)) (fun a ha => hq a (hEF ha))
    (fun a ha i => hd a (hEF ha) i j)
    (fun _ ha => (mem_filter.mp ha).2.2.2)
    (fun a ha => hlabel a (hEF ha))
    (fun _ ha => by rw [(mem_filter.mp ha).2.2.1]) hW hWexp
    (fun _ ha => (mem_filter.mp ha).2.1)
    (fun a ha => hcap a (hEF ha)) (fun a ha => hw a (hEF ha))
    (fun a ha => hwcap a (hEF ha)) (fun a ha => hpadding a (hEF ha))
    (fun a ha => hcost a (hEF ha))

end MWalksHighRankTraceTotal

section MWalksColumnHighRankTraceTotal

open Finset Filter
open scoped Classical

theorem eventually_prohibited_column_high_rank_total (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : G), (gnorm h : ℝ) ≤ Real.exp L → ∀ (J R M Qmax D Y H B s N : ℕ)
      (data : ProhibitedPrimeFamily h J M)
      (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
      (P : Fin J → Finset G) (Q : Finset G)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → Q)))
      (forward : Fin R → Bool) (cut : Fin R)
      (label : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → Q)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, P l ⊆ data.P) →
      (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
      primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      (∀ l, ∀ p ∈ P l, IsPrimaryPrime p) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ p ∈ data.P, H ≤ gnorm p) → (∀ p ∈ data.P, gnorm p ≤ Y) →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, gnorm (a.2 i).val ≤ Qmax) →
      (∀ a ∈ F, ∀ i j, gnorm (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
        MainPaddingTests Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
        (fun U => ∃ j, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward (fun i => (a.2 i).val) j)
          (by change 0 < R; omega) h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
        prohibitedDesignatedTerm data hB s N (columnTupleWord a.1 forward (fun i => (a.2 i).val))
          (label a) base (weight a) U) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_prohibited_high_rank_total Cj Cm Cw hCj hCm hCw] with L hdecay
  intro h hhNorm J R M Qmax D Y H B s N data hB P Q F forward cut label base weight cap W
    hR hRL hJ hM hT hRp hP hmass hQmass hV hprime hdisjoint hlo hY hQ hD hYexp hH
    hpairs hq hd hlabel hW hWexp hcap hweight hwcap hpadding hcost
  by_cases hF : F.Nonempty
  · have : Nonempty (ColumnPrimeAssignment J R P × (Fin R → Q)) := ⟨hF.choose⟩
    let encode := columnNatCode (P := P) (Q := Q) (R := R)
    have hinj : Function.Injective encode := columnNatCode_injective
    let decode := Function.invFun encode
    have hdecode (a : ColumnPrimeAssignment J R P × (Fin R → Q)) : decode (encode a) = a :=
      Function.leftInverse_invFun hinj a
    let E := F.image encode
    have hpull (a : ColumnPrimeAssignment J R P × (Fin R → G)) (ha : a ∈ E) :
        ∃ b ∈ F, a = encode b := by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact ⟨b, hb, rfl⟩
    have hb := hdecay h hhNorm J R M Qmax D Y H B s N data hB P E forward cut
      (fun a => label (decode a)) base (fun a => weight (decode a)) (fun a => cap (decode a)) W
      hR hRL hJ hM hT hRp hP hmass hQmass hV hprime hdisjoint hlo hY hQ hD hYexp hH
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; exact hpairs b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; exact hq b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; exact hd b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hlabel b hb)
      hW hWexp
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hcap b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hweight b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hwcap b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hpadding b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hcost b hb)
    rw [show E = F.image encode from rfl, sum_image (fun _ _ _ _ he => hinj he)] at hb
    simp only [hdecode] at hb
    simp only [encode, columnNatCode] at hb
    convert hb using 1
    apply sum_congr rfl
    intro a _
    apply sum_congr
    · ext U
      constructor
      · intro hU
        exact mem_filter.mpr (mem_filter.mp hU)
      · intro hU
        exact mem_filter.mpr (mem_filter.mp hU)
    · intro U _
      rfl
  · rw [not_nonempty_iff_eq_empty.mp hF, sum_empty]
    exact (Real.exp_pos _).le

end MWalksColumnHighRankTraceTotal
