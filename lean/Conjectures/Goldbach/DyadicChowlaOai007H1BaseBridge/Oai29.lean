import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai15
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai21
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai23
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai24
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai25
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai26
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai27
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai28

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai29: 14 source units.
-/

namespace DyadicChowlaOai007

section MWalksHighRankTraceTotal
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_prohibited_high_rank_total (h : ℕ) (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (J R M Q D Y H B s N : ℕ)
      (data : ProhibitedPrimeFamily h J M)
      (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
      (forward : Fin R → Bool) (cut : Fin R)
      (label : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, P l ⊆ data.P) →
      (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
      primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      (∀ l, ∀ p ∈ P l, p.Prime) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, a.2 i) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, a.2 i ≤ Q) →
      (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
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
  filter_upwards [eventually_prohibited_high_rank_decay h Cj Cm Cw hCj hCm hCw,
    eventually_rank_slice_decay Cj hCj] with L hdecay hslice
  intro J R M Q D Y H B s N data hB P F forward cut label base weight cap W
    hR hRL hJ hM hT hRp hP hmass hQmass hV hprime hdisjoint hlo hY hQ hD hYexp hH
    hpairs hq hd hlabel hW hWexp hcap hw hwcap hpadding hcost
  refine le_trans ?_ (hslice R J hRL hJ)
  apply prohibited_high_rank_sum_le_uniform_slices data hB s N _ F label forward (by omega)
    cut base weight hw
  intro U perfect j
  let E := highRankTraceSlice F label forward (show 0 < R by omega) h
    ⌊L ^ (1 / 50 : ℝ)⌋₊ cut U perfect j
  have hEF : E ⊆ F := filter_subset _ _
  exact hdecay J R M Q D Y H B s N data hB P E forward j perfect cut label base U weight cap W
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

end TwoPointCorrelations
end MWalksHighRankTraceTotal

section MWalksColumnHighRankTraceTotal
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_prohibited_column_high_rank_total (h : ℕ) (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (J R M Qmax D Y H B s N : ℕ)
      (data : ProhibitedPrimeFamily h J M)
      (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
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
      (∀ l, ∀ p ∈ P l, p.Prime) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
      (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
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
  filter_upwards [eventually_prohibited_high_rank_total h Cj Cm Cw hCj hCm hCw] with L hdecay
  intro J R M Qmax D Y H B s N data hB P Q F forward cut label base weight cap W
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
    have hpull (a : ColumnPrimeAssignment J R P × (Fin R → ℕ)) (ha : a ∈ E) :
        ∃ b ∈ F, a = encode b := by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact ⟨b, hb, rfl⟩
    have hb := hdecay J R M Qmax D Y H B s N data hB P E forward cut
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

end TwoPointCorrelations
end MWalksColumnHighRankTraceTotal

section MWalksProhibitedManyUnlitDecay
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_prohibited_many_unlit_decay (C Ce Cs : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) :
    ∀ᶠ L : ℝ in atTop, ∀ (R J M S B h s D : ℕ)
      (data : ProhibitedPrimeFamily h J M)
      (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Fin R → SignedStep) → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Fin R → SignedStep) → ℝ) (outer H : ℝ),
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
      ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      ((R * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      0 ≤ outer → outer ≤ Real.exp (Ce * L) →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ p ∈ data.P, H ≤ p) →
      (∀ w ∈ F, ∀ i, ((w i).tuple, (w i).padding) ∈ data.pairs) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors = univ.image (fun j => (label w (i, j)).val)) →
      (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) →
      (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 → MainPaddingTests Subtype.val h B (List.ofFn w) x) →
      (∀ w ∈ F, cap w * 2 ^ (singletonLabels (label w)).card ≤
        crudeTraceWeight R S (fun i => (w i).padding) L outer) →
      (∑ a ∈ largeUnlitCatalog F label L,
        prohibitedDesignatedTerm data hB s D (List.ofFn a.1) (label a.1) base (weight a.1) a.2) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_many_unlit_weighted_words C Ce Cs hC hCe hCs] with L hdecay
  intro R J M S B h s D data hB F label base weight cap outer H
    hR hRL hS hJM hT hRp houter hext hP hQ hM hH hlo hpairs hlabel hcap hw hwcap hpadding hcost
  have hslots : ((R * (J + M) : ℕ) : ℝ) ≤ C * R * Real.log L := by
    have ht := mul_le_mul_of_nonneg_left hJM (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    push_cast at ht ⊢
    nlinarith
  have hlow : ∀ w ∈ F, ∀ p ∈ nonsingletonLabels (label w), H ≤ p.val := by
    intro w hw p hp
    have hn : 0 < (labelOccurrences (label w) p).card :=
      lt_of_lt_of_le (by norm_num) (mem_filter.mp hp).2
    obtain ⟨t, ht⟩ := card_pos.mp hn
    have hp' : p ∈ univ.image (label w) := mem_image.mpr ⟨t, mem_univ _, (mem_filter.mp ht).2⟩
    exact hlo p.val (numerical_label_pool data w (label w) (hpairs w hw) (hlabel w hw) p hp')
  have hb := hdecay ↥(data.P ∪ data.Q) R J (R * (J + M)) S B h data.P data.Q F label
    Subtype.val (fun p => (data.prime p).pos) (fun p => hB _ p.property)
    (fun w => tupleForcedTarget data hB (List.ofFn w) (label w)) base weight
    (fun w => attachedCatalogAvoidance data s B D (List.ofFn w)) cap outer H
    hR hRL hS houter hext hslots hT hRp hP hQ
    (fun w hw => actualPrimeSlot_card_le w J M
      (fun i => (data.tuple_card _ (hpairs w hw i)).le)
      (fun i => data.padding_card _ (hpairs w hw i)))
    (fun w hw i => data.tuple_squarefree _ (hpairs w hw i))
    (fun w hw i => data.padding_squarefree _ (hpairs w hw i))
    (fun w hw i => data.tuple_pool _ (hpairs w hw i))
    (fun w hw i => data.padding_pool _ (hpairs w hw i))
    (fun w hw i j => data.disjoint.mono (data.tuple_pool _ (hpairs w hw i))
      (data.padding_pool _ (hpairs w hw j)))
    (fun w hw i => (show ((w i).padding.primeFactors.card : ℝ) ≤ M by
      exact_mod_cast data.padding_card _ (hpairs w hw i)).trans hM)
    hH Subtype.val_injective hlow
    (fun w hw => numerical_label_seen data w (label w) (hpairs w hw) (hlabel w hw))
    (fun w hw p hp => ⟨⟨p, data.supplied_word_support_subset _
      (numerical_word_pairs data w (hpairs w hw)) hp⟩, rfl⟩)
    hcap hw hwcap (fun _ _ _ => witnessAvoidance_abs_le_one _ _)
    (fun w hw x hx => numerical_padding_retained data w (label w) (hpairs w hw)
      (hlabel w hw) x (hpadding w hw x hx)) hcost
  exact hb

end TwoPointCorrelations
end MWalksProhibitedManyUnlitDecay

section MWalksColumnManyUnlitDecay
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_prohibited_column_many_unlit_decay (C Ce Cs : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) :
    ∀ᶠ L : ℝ in atTop, ∀ (R J M S B h s D : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ) (forward : Fin R → Bool)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → Q)))
      (label : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → Q)) → ℝ) (outer H : ℝ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
      ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      ((R * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      0 ≤ outer → outer ≤ Real.exp (Ce * L) →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ p ∈ data.P, H ≤ p) →
      (∀ w ∈ F, ∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ data.pairs) →
      (∀ w ∈ F, ∀ i j, (label w (i, j)).val = (w.1 j i).val) →
      (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) →
      (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 → MainPaddingTests Subtype.val h B
        (columnTupleWord w.1 forward (fun i => (w.2 i).val)) x) →
      (∀ w ∈ F, cap w * 2 ^ (singletonLabels (label w)).card ≤
        crudeTraceWeight R S (fun i => (w.2 i).val) L outer) →
      (∑ w ∈ F, ∑ U ∈ (nonsingletonSlots (label w)).powerset.filter
        (fun U => ⌊L ^ (1 / 50 : ℝ)⌋₊ < U.card),
        prohibitedDesignatedTerm data hB s D
          (columnTupleWord w.1 forward (fun i => (w.2 i).val)) (label w) base (weight w) U) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_prohibited_many_unlit_decay C Ce Cs hC hCe hCs,
    eventually_ge_atTop (0 : ℝ)] with L hdecay hL
  intro R J M S B h s D data hB P Q forward F label base weight cap outer H
    hprime hdisjoint hR hRL hS hJM hT hRp hext hextL hPmass hQmass hM hH hlo
    hpairs hlabel hcap hweight hwcap hpadding hcost
  by_cases hF : F.Nonempty
  · have : Nonempty (ColumnPrimeAssignment J R P × (Fin R → Q)) := ⟨hF.choose⟩
    let encode := columnStepCode (P := P) (Q := Q) forward
    have hinj : Function.Injective encode := columnStepCode_injective forward hprime hdisjoint
    let decode := Function.invFun encode
    have hdecode (w : ColumnPrimeAssignment J R P × (Fin R → Q)) : decode (encode w) = w :=
      Function.leftInverse_invFun hinj w
    let E := F.image encode
    have hpull (w : Fin R → SignedStep) (hw : w ∈ E) : ∃ v ∈ F, w = encode v := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact ⟨v, hv, rfl⟩
    have hb := hdecay R J M S B h s D data hB E (fun w => label (decode w)) base
      (fun w => weight (decode w)) (fun w => cap (decode w)) outer H
      hR hRL hS hJM hT hRp hext hextL hPmass hQmass hM hH hlo
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; exact hpairs v hv)
      (by
        intro w hw
        obtain ⟨v,hv,rfl⟩ := hpull w hw
        intro i
        change (columnTuple v.1 i).primeFactors = univ.image (fun j => (label (decode (encode v)) (i,j)).val)
        rw [hdecode, columnTuple_primeFactors v.1 i hprime hdisjoint]
        congr 1
        funext j
        exact (hlabel v hv i j).symm)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hcap v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hweight v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hwcap v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode, encode, columnStepCode_word] using hpadding v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw
          simpa only [hdecode, encode, columnStepCode] using hcost v hv)
    rw [largeUnlitCatalog_sum E (fun w => label (decode w)) L hL
      (fun w U => prohibitedDesignatedTerm data hB s D (List.ofFn w)
        (label (decode w)) base (weight (decode w)) U)] at hb
    rw [show E = F.image encode from rfl, sum_image (fun _ _ _ _ he => hinj he)] at hb
    simpa only [hdecode, encode, columnStepCode_word] using hb
  · rw [not_nonempty_iff_eq_empty.mp hF, sum_empty]
    exact (Real.exp_pos _).le

end TwoPointCorrelations
end MWalksColumnManyUnlitDecay

section MWalksProhibitedSingletonDecay
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_prohibited_singleton_decay (Cs Cw : ℝ) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M R B s n D K H Y : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (F : Finset (List SignedStep))
      (label : List SignedStep → Fin R × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : List SignedStep → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : List SignedStep → ℝ) (A : ℝ),
      0 ≤ A →
      (∀ main ∈ F, 0 ≤ cap main) →
      (∀ main ∈ F, ∀ x, 0 ≤ weight main x) →
      (∀ main ∈ F, ∀ x, weight main x ≤ cap main) →
      (∀ main ∈ F, cap main * 2 ^ (R * J + (singletonLabels (label main)).card) ≤ A) →
      (∀ main ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label main) → x i = y i) →
        weight main x = weight main y) →
      (∀ main ∈ F, ∀ x, weight main x ≠ 0 → MainPaddingTests
        (fun p : ↥(data.P ∪ data.Q) => p.val) h B main x) →
      (∀ main ∈ F, ∀ i ∈ univ.image (label main), i.val ∈ wordDivisorPrimeSupport main) →
      (∀ main ∈ F, ∀ i ∈ univ.image (label main), i.val ∈ data.P) →
      (∀ main ∈ F, ∀ t ∈ main, (t.tuple, t.padding) ∈ data.pairs) →
      (∀ main ∈ F, ∀ (k : Fin main.length) (i : ↥(data.P ∪ data.Q)),
        i.val ∈ (main.get k).tuple.primeFactors → i ∈ univ.image (label main)) →
      (∀ main ∈ F, ∀ i : singletonLabels (label main), ∀ v,
        TuplePrimeAt main i.val v → v = (singletonRepresentative (label main) i).1.val) →
      (∀ main ∈ F, main.length + n * s ≤ D) →
      (∀ main ∈ F, n * (s * J) < (singletonLabels (label main)).card) →
      (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
      0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
      L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      1 ≤ primeHarmonicMass data.P →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ main ∈ F, |prohibitedCenteredAverage data hB s D main (label main) (weight main)|) ≤
        Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_bounded_witness_decay Cs Cw hCs hCw,
    eventually_witnessRecordBudget Cs hCs] with L hdecay hbudgetScale
  intro h J M R B s n D K H Y data hB F label base weight cap A hA hcap hw hwcap hcost
    hdep hpadding hseen hlabelP hpairs hcover hposition hD hn hDL hJM
    hnpos hnL hKn hKlo hKhi hmass hPmass hQmass hYpos hYexp hlo hhi hH hAexp
  let N := witnessRecordBudget D J M n
  have hbudget := hbudgetScale D J M n hDL hJM hnL
  have hDN : D ≤ N := by dsimp [N, witnessRecordBudget]; omega
  have hnN : n ≤ N := by dsimp [N, witnessRecordBudget]; omega
  have hslotsN (r : ℕ) (hr : r ≤ D) : r * (J + M) ≤ N :=
    witnessRecordBudget_slots D J M n r hr
  have hslots (r : ℕ) (_hr : r ≤ D) : ((r * (J + M) : ℕ) : ℝ) ≤ Cs * r * Real.log L := by
    have he := mul_le_mul_of_nonneg_left hJM (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    push_cast at he ⊢
    nlinarith
  have hmasked (main : List SignedStep) (hm : main ∈ F) (x : ↥(data.P ∪ data.Q) → Fin B) :
      paddingWeightedFunction (fun p : ↥(data.P ∪ data.Q) => p.val) h B main (weight main) x =
        weight main x := by
    by_cases hx : weight main x = 0
    · simp [paddingWeightedFunction, hx]
    · simp [paddingWeightedFunction, hpadding main hm x hx]
  have hc := prohibited_singleton_words_le_catalog data B s n D F label
    (fun main => tupleForcedTarget data hB main (label main)) base weight cap A hA hB
    (fun main _ t => forcedResidue_lt B (label main t).val (data.prime _).pos
      (hB _ (label main t).property) (wordDisplacement h (main.take t.1.val)))
    hw hwcap hcap (by simpa only [Fintype.card_prod, Fintype.card_fin] using hcost)
    hdep hseen hlabelP hpairs hcover (fun main i => (singletonRepresentative (label main) i).1.val)
    hposition hD hn
  have hslotpoly (r : ℕ) (hr : r ≤ D) : ((r * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
    have he : ((r * (J + M) : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hslotsN r hr) 1
    exact he.trans hbudget
  have hDpoly : (D : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
    have he : (D : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hDN 1
    exact he.trans hbudget
  have hb := hdecay D n K N h s J H Y (fun r => r * (J + M)) data.P data.Q
    (fun d q => (d, q) ∈ data.pairs) A hDL hDN hslots hslotpoly hDpoly
    (fun r hr => (hslotsN r hr).trans (Nat.le_succ _)) hnpos
    (hnN.trans (Nat.le_succ _)) hnL hbudget hKn hKlo hKhi data.primeP hmass hPmass hQmass
    hYpos hYexp hlo hhi hH hA hAexp
  have hleft : (∑ main ∈ F, |prohibitedCenteredAverage data hB s D main (label main) (weight main)|) =
      ∑ main ∈ F, |(data.residueLaw B hB).average (fun x =>
        paddingWeightedFunction (fun p : ↥(data.P ∪ data.Q) => p.val) h B main (weight main) x *
        (∏ t, ((if x (label main t) = tupleForcedTarget data hB main (label main) t
          then (1 : ℝ) else 0) - ((label main t).val : ℝ)⁻¹)) *
        attachedCatalogAvoidance data s B D main x)| := by
    apply sum_congr rfl
    intro main hm
    unfold prohibitedCenteredAverage
    simp_rw [hmasked main hm]
    congr 1
    exact uniform_weighted_divisor_word_average B _ (fun p => (data.prime p).pos)
      (fun p => hB _ p.property) (label main)
      (fun t => wordDisplacement h (main.take t.1.val)) (weight main)
      (attachedCatalogAvoidance data s B D main)
  rw [hleft]
  apply hc.trans
  convert hb using 1
  simp only [mul_sum]

end TwoPointCorrelations
end MWalksProhibitedSingletonDecay

section MWalksProhibitedNumericalSingletonDecay
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_prohibited_numerical_singleton_decay (Cs Cw : ℝ)
    (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M R B s n D K H Y : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Fin R → SignedStep) → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Fin R → SignedStep) → ℝ) (A : ℝ),
      0 ≤ A → (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) → (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, cap w * 2 ^ (R * J + (singletonLabels (label w)).card) ≤ A) →
      (∀ w ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label w) → x i = y i) → weight w x = weight w y) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 → MainPaddingTests Subtype.val h B (List.ofFn w) x) →
      (∀ w ∈ F, ∀ i, ((w i).tuple, (w i).padding) ∈ data.pairs) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors = univ.image (fun j => (label w (i, j)).val)) →
      R + n * s ≤ D → (∀ w ∈ F, n * (s * J) < (singletonLabels (label w)).card) →
      (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
      0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
      L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      1 ≤ primeHarmonicMass data.P →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ w ∈ F, |prohibitedCenteredAverage data hB s D (List.ofFn w) (label w) (weight w)|) ≤
        Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_prohibited_singleton_decay Cs Cw hCs hCw] with L hdecay
  intro h J M R B s n D K H Y data hB F label base weight cap A hA hcap hweight hwcap hcost
    hdep hpadding hpairs hlabel hD hn hDL hJM hnpos hnL hKn hKlo hKhi hmass hPmass hQmass
    hYpos hYexp hlo hhi hH hAexp
  have : Nonempty (Fin R → SignedStep) := ⟨fun _ => ⟨true, 1, 1⟩⟩
  let decode : List SignedStep → Fin R → SignedStep := Function.invFun List.ofFn
  have hdecode (w : Fin R → SignedStep) : decode (List.ofFn w) = w :=
    Function.leftInverse_invFun List.ofFn_injective w
  let E := F.image List.ofFn
  have hpull (w : List SignedStep) (hw : w ∈ E) : ∃ v ∈ F, w = List.ofFn v := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    exact ⟨v, hv, rfl⟩
  have hb := hdecay h J M R B s n D K H Y data hB E (fun w => label (decode w)) base
    (fun w => weight (decode w)) (fun w => cap (decode w)) A hA
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hcap v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hweight v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hwcap v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hcost v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hdep v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hpadding v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using
      numerical_label_seen data v (label v) (hpairs v hv) (hlabel v hv))
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using
      numerical_label_pool data v (label v) (hpairs v hv) (hlabel v hv))
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; exact numerical_word_pairs data v (hpairs v hv))
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using
      numerical_label_cover data v (label v) (hlabel v hv))
    (by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := hpull w hw
      rw [hdecode]
      exact numerical_singleton_position data v (label v) (hpairs v hv) (hlabel v hv))
    (by intro w hw; obtain ⟨v,_,rfl⟩ := hpull w hw; simpa only [List.length_ofFn] using hD)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hn v hv)
    hDL hJM hnpos hnL hKn hKlo hKhi hmass hPmass hQmass hYpos hYexp hlo hhi hH hAexp
  simpa only [E, sum_image (fun _ _ _ _ he => List.ofFn_injective he), hdecode] using hb

end TwoPointCorrelations
end MWalksProhibitedNumericalSingletonDecay

section MWalksColumnSingletonDecay
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_prohibited_column_singleton_decay (Cs Cw : ℝ)
    (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M R B s n D K H Y : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (forward : Fin R → Bool)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → Q)))
      (label : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → Q)) → ℝ) (A : ℝ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      0 ≤ A → (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) → (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, cap w * 2 ^ (R * J + (singletonLabels (label w)).card) ≤ A) →
      (∀ w ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label w) → x i = y i) → weight w x = weight w y) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 → MainPaddingTests Subtype.val h B
        (columnTupleWord w.1 forward (fun i => (w.2 i).val)) x) →
      (∀ w ∈ F, ∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ data.pairs) →
      (∀ w ∈ F, ∀ i j, (label w (i, j)).val = (w.1 j i).val) →
      R + n * s ≤ D → (∀ w ∈ F, n * (s * J) < (singletonLabels (label w)).card) →
      (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
      0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
      L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      1 ≤ primeHarmonicMass data.P →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ w ∈ F, |prohibitedCenteredAverage data hB s D
        (columnTupleWord w.1 forward (fun i => (w.2 i).val)) (label w) (weight w)|) ≤
        Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_prohibited_numerical_singleton_decay Cs Cw hCs hCw] with L hdecay
  intro h J M R B s n D K H Y data hB P Q forward F label base weight cap A hprime hdisjoint
    hA hcap hweight hwcap hcost hdep hpadding hpairs hlabel hD hn hDL hJM hnpos hnL hKn
    hKlo hKhi hmass hPmass hQmass hYpos hYexp hlo hhi hH hAexp
  by_cases hF : F.Nonempty
  · have : Nonempty (ColumnPrimeAssignment J R P × (Fin R → Q)) := ⟨hF.choose⟩
    let encode := columnStepCode (P := P) (Q := Q) forward
    have hinj : Function.Injective encode := columnStepCode_injective forward hprime hdisjoint
    let decode := Function.invFun encode
    have hdecode (w : ColumnPrimeAssignment J R P × (Fin R → Q)) : decode (encode w) = w :=
      Function.leftInverse_invFun hinj w
    let E := F.image encode
    have hpull (w : Fin R → SignedStep) (hw : w ∈ E) : ∃ v ∈ F, w = encode v := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact ⟨v, hv, rfl⟩
    have hb := hdecay h J M R B s n D K H Y data hB E (fun w => label (decode w)) base
      (fun w => weight (decode w)) (fun w => cap (decode w)) A hA
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hcap v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hweight v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hwcap v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hcost v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hdep v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode, encode, columnStepCode_word] using hpadding v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; exact hpairs v hv)
      (by
        intro w hw
        obtain ⟨v,hv,rfl⟩ := hpull w hw
        intro i
        change (columnTuple v.1 i).primeFactors = univ.image (fun j => (label (decode (encode v)) (i,j)).val)
        rw [hdecode, columnTuple_primeFactors v.1 i hprime hdisjoint]
        congr 1
        funext j
        exact (hlabel v hv i j).symm)
      hD
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hn v hv)
      hDL hJM hnpos hnL hKn hKlo hKhi hmass hPmass hQmass hYpos hYexp hlo hhi hH hAexp
    rw [show E = F.image encode from rfl, sum_image (fun _ _ _ _ he => hinj he)] at hb
    simpa only [hdecode, encode, columnStepCode_word] using hb
  · rw [not_nonempty_iff_eq_empty.mp hF, sum_empty]
    exact (Real.exp_pos _).le

end TwoPointCorrelations
end MWalksColumnSingletonDecay

section MWalksColumnTraceTotal
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_prohibited_column_trace_total (h : ℕ) (C Ce Cs Cw W : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J M B s D k n K₀ H Y Qmax Dmax : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
      (_hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
      (label : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
        Fin (2 * k) × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) → ℝ)
      (A outer : ℝ) (cut : Fin (2 * k))
      (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
      (g : ℤ → ℝ) (K : ℝ)
      (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
      (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
      (origin : (↥(data.P ∪ data.Q) → Fin B) → ℤ),
      1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
      ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
      ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ j, P j ⊆ data.P) →
      (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ j, primeHarmonicMass (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ primeHarmonicMass data.P →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
      (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ Dmax) →
      (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      0 ≤ A → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      0 ≤ outer → outer ≤ Real.exp (Ce * L) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, cap a * 2 ^ (2 * k * J + (singletonLabels (label a)).card) ≤ A) →
      (∀ a ∈ F, (singletonLabels (label a)).card ≤ ⌊L ^ (1 / 4 : ℝ)⌋₊ →
        cap a * 2 ^ (singletonLabels (label a)).card ≤
        crudeTraceWeight (2 * k) ⌊L ^ (1 / 4 : ℝ)⌋₊ (fun i => (a.2 i).val) L outer) →
      (∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) → weight a x = weight a y) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 → MainPaddingTests Subtype.val h B
        (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
      2 * k + n * s ≤ D →
      (∀ a ∈ F, ⌊L ^ (1 / 4 : ℝ)⌋₊ < (singletonLabels (label a)).card →
        n * (s * J) < (singletonLabels (label a)).card) →
      (D : ℝ) ≤ 4 * L → 0 < n → (n : ℝ) ≤ 4 * L → 8 * K₀ ≤ n →
      L ^ (1 / 12 : ℝ) / 32 ≤ (K₀ : ℝ) → (K₀ : ℝ) ≤ L →
      0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      0 ≤ K → (∀ q, 0 ≤ u q) →
      (∀ a ∈ F, ∀ x, weight a x ≤
        retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) →
      Real.exp (108 * L) * (∑ a ∈ F, |prohibitedCenteredAverage data hB s D
        (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) (weight a)|) ≤
        Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
          2 * Real.exp (-L ^ (101 / 100 : ℝ))) +
        (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_prohibited_column_singleton_decay C Cw hC hCw,
    eventually_prohibited_column_many_unlit_decay C Ce Cs hC hCe hCs,
    eventually_prohibited_column_high_rank_total h C C Cw hC hC hCw,
    eventually_prohibited_good_trace_total W hW, eventually_ge_atTop (0 : ℝ)]
    with L hsingle hunlit hrank hgood hL
  intro J M B s D k n K₀ H Y Qmax Dmax data hB P Q F hR forward label base weight cap
    A outer cut u eligible g K extra next origin hJ hklo hkhi hJM hS hslots hRp
    hP hVm hVM hVpoly hmass hPmass hQmass hM hprime hdisjoint hlo hhi hY hYexp hH
    hQmax hDmax hpairs hq hd hlabel hA hAexp hext hextL hcap hw hwcap hcost hcrude
    hdep hpadding hD hn hDL hnpos hnL hKn hKlo hKhi hh hs hsL hleft hright hK hu hpad
  let word (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
    columnTupleWord a.1 forward (fun i => (a.2 i).val)
  let large := F.filter (fun a => ⌊L ^ (1 / 4 : ℝ)⌋₊ < (singletonLabels (label a)).card)
  let small := F.filter (fun a => (singletonLabels (label a)).card ≤ ⌊L ^ (1 / 4 : ℝ)⌋₊)
  let bad (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
      (U : Finset (Fin (2 * k) × Fin J)) := ∃ j, ¬ColumnLowRank
    (tupleColumnPattern a.1 hR forward (fun i => (a.2 i).val) j)
    hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊
  have hlarge : large ⊆ F := filter_subset _ _
  have hsmall : small ⊆ F := filter_subset _ _
  have hRL : ((2 * k : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
  have hJC : (J : ℝ) ≤ C * Real.log L := by
    have : (J : ℝ) ≤ (J + M : ℕ) := by exact_mod_cast Nat.le_add_right J M
    exact this.trans hJM
  have hMC : (M : ℝ) ≤ C * Real.log L := by
    have : (M : ℝ) ≤ (J + M : ℕ) := by exact_mod_cast Nat.le_add_left M J
    exact this.trans hJM
  have hRM : ((2 * k * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
    apply le_trans _ hslots
    have : 2 * k * M ≤ 2 * k * (J + M) := Nat.mul_le_mul_left _ (Nat.le_add_left M J)
    exact_mod_cast Nat.add_le_add_right this 1
  have hsbound := hsingle h J M (2 * k) B s n D K₀ H Y data hB P Q forward large label base
    weight cap A hprime hdisjoint hA (fun a ha => hcap a (hlarge ha))
    (fun a ha => hw a (hlarge ha)) (fun a ha => hwcap a (hlarge ha))
    (fun a ha => hcost a (hlarge ha)) (fun a ha => hdep a (hlarge ha))
    (fun a ha => hpadding a (hlarge ha)) (fun a ha => hpairs a (hlarge ha))
    (fun a ha => hlabel a (hlarge ha)) hD (fun a ha => hn a (hlarge ha) (mem_filter.mp ha).2)
    hDL hJM hnpos hnL hKn hKlo hKhi hmass hPmass hQmass hY hYexp hlo hhi hH hAexp
  have hubound := hunlit (2 * k) J M ⌊L ^ (1 / 4 : ℝ)⌋₊ B h s D data hB P Q forward small
    label base weight cap outer H hprime hdisjoint hR hRL hS hJM hslots hRp
    hext hextL hPmass hQmass hM hH (fun p hp => by exact_mod_cast hlo p hp)
    (fun a ha => hpairs a (hsmall ha)) (fun a ha => hlabel a (hsmall ha))
    (fun a ha => hcap a (hsmall ha)) (fun a ha => hw a (hsmall ha))
    (fun a ha => hwcap a (hsmall ha)) (fun a ha => hpadding a (hsmall ha))
    (fun a ha => hcrude a (hsmall ha) (mem_filter.mp ha).2)
  have hrcost (a) (ha : a ∈ F) : cap a * 2 ^ (singletonLabels (label a)).card ≤ A := by
    apply le_trans _ (hcost a ha)
    apply mul_le_mul_of_nonneg_left _ (hcap a ha)
    exact pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (by omega)
  have hrbound := hrank J (2 * k) M Qmax Dmax Y H B s D data hB P Q F forward cut label
    base weight cap A hR hRL hJC hMC hRM hRp hP hVpoly hQmass hVm hprime hdisjoint
    hlo hhi hQmax hDmax hYexp hH hpairs hq hd hlabel hA hAexp hcap hw hwcap hpadding hrcost
  let good : ℝ := ∑ a ∈ small, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
    (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ¬bad a U),
    prohibitedDesignatedTerm data hB s D (word a) (label a) base (weight a) U
  have hgbound : Real.exp (108 * L) * good ≤
      (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
    have hb := hgood h J M B s D k ⌊L ^ (1 / 4 : ℝ)⌋₊ data hB P Q small hR forward
      label base weight cut u eligible g K extra next origin hJ hklo hkhi
      (Nat.floor_le (Real.rpow_nonneg hL _)) hprime hdisjoint
      (fun a ha => hpairs a (hsmall ha)) (by omega) (fun a ha => hlabel a (hsmall ha))
      (fun a ha => hdep a (hsmall ha)) (fun a ha => hpadding a (hsmall ha)) hh hs hsL
      (fun a ha => hleft a (hsmall ha)) (fun a ha => hright a (hsmall ha)) hK hu hVM
      (by
        intro a ha
        rw [← tuple_label_singleton_count a.1 hdisjoint Subtype.val Subtype.val_injective
          (label a) (hlabel a (hsmall ha))]
        exact (mem_filter.mp ha).2)
      (fun a ha => hw a (hsmall ha)) (fun a ha => hpad a (hsmall ha))
    convert hb using 1
    congr 1
    apply sum_congr rfl
    intro a _
    apply sum_congr
    · ext U
      constructor
      · intro hU
        obtain ⟨hmem, hcard, hbad⟩ := mem_filter.mp hU
        apply mem_filter.mpr
        refine ⟨hmem, hcard, ?_⟩
        intro j
        by_contra hj
        exact hbad ⟨j, hj⟩
      · intro hU
        obtain ⟨hmem, hcard, hlow⟩ := mem_filter.mp hU
        apply mem_filter.mpr
        refine ⟨hmem, hcard, ?_⟩
        rintro ⟨j, hj⟩
        exact hj (hlow j)
    · intro U _
      rfl
  have hb := prohibited_trace_four_bounds data hB s D F word label base weight hw hdep
    ⌊L ^ (1 / 4 : ℝ)⌋₊ ⌊L ^ (1 / 50 : ℝ)⌋₊ bad
    (Real.exp (-L ^ (21 / 20 : ℝ))) (Real.exp (-L ^ (101 / 100 : ℝ)))
    (Real.exp (-L ^ (101 / 100 : ℝ))) good hsbound hubound
    (by
      convert hrbound using 1
      apply sum_congr rfl
      intro a _
      apply sum_congr
      · dsimp only [bad]
        exact filter_congr_decidable _ _ _
      · intro U _
        rfl)
    (by
      dsimp only [good, small]
      apply le_of_eq
      apply sum_congr
      · exact filter_congr_decidable _ _ _
      · intro a _
        apply sum_congr
        · exact filter_congr_decidable _ _ _
        · intro U _
          rfl)
  calc
    _ ≤ Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
        Real.exp (-L ^ (101 / 100 : ℝ)) + Real.exp (-L ^ (101 / 100 : ℝ)) + good) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) + Real.exp (108 * L) * good := by ring
    _ ≤ _ := add_le_add le_rfl hgbound

end TwoPointCorrelations
end MWalksColumnTraceTotal

section MWalksProhibitedWordIdentity
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma centeredTuple_column {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) :
    centeredTuple (columnTuple w i).primeFactors n =
      ∏ j, ((if ((w j i).val : ℤ) ∣ n then (1 : ℝ) else 0) - ((w j i).val : ℝ)⁻¹) := by
  unfold centeredTuple
  rw [columnTuple_primeFactors w i hprime hdisjoint, prod_image]
  exact fun _ _ _ _ he => selectedPrimeValues_injective (fun j => w j i) hdisjoint he

theorem lifted_tuple_center_product {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    scalarWalkProduct h (fun t n => centeredTuple t.tuple.primeFactors n)
      (data.residueOrigin x) (columnTupleWord w forward padding) =
      ∏ t : Fin R × Fin J,
        ((if ((label t).val : ℤ) ∣ (x (label t)).val +
            wordDisplacement h ((columnTupleWord w forward padding).take t.1.val)
          then (1 : ℝ) else 0) - ((label t).val : ℝ)⁻¹) := by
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

theorem lifted_catalog_mask_product {h J M R B : ℕ}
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

theorem closed_masked_word_eq_centered_product {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (s D : ℕ) (hR : 0 < R) (hRD : R ≤ D)
    (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop)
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
        ((if ((label t).val : ℤ) ∣ (x (label t)).val +
            wordDisplacement h ((columnTupleWord w forward padding).take t.1.val)
          then (1 : ℝ) else 0) - ((label t).val : ℝ)⁻¹)) *
      attachedCatalogAvoidance data s B D (columnTupleWord w forward padding) x := by
  dsimp only
  unfold columnTupleWord
  rw [closed_masked_scalar_word hR h _ (data.residueOrigin x) hclosed _ _
    (fun n => by split_ifs <;> simp)]
  rw [closed_signed_word_factorization Q u eligible g
    (fun t n => centeredTuple t.tuple.primeFactors n) L K extra h (data.residueOrigin x)
    (List.ofFn (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i))) hg
    (fun t q _ n => centeredTuple_padding_periodic t.tuple.primeFactors h t.tuple
      (fun p hp => (Nat.mem_primeFactors.mp hp).2.1) q n) hclosed]
  have hc := lifted_tuple_center_product data w forward padding hprime hdisjoint label hlabel x
  unfold columnTupleWord at hc
  rw [hc]
  rw [lifted_catalog_mask_product data s D _ hR hRD hclosed x]
  rfl

theorem closed_masked_word_average {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (s D : ℕ) (hR : 0 < R) (hRD : R ≤ D)
    (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop) (hg : ∀ n, g n ≠ 0) :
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

end TwoPointCorrelations
end MWalksProhibitedWordIdentity

section MBoundsMaskedClosedWordAverage
namespace TwoPointCorrelations

open scoped Classical

theorem maskedClosedWord_residue_average {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (s budget : ℕ) (hR : 0 < R) (hRD : R ≤ budget)
    (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (hg : ∀ n, g n ≠ 0) :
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

end TwoPointCorrelations
end MBoundsMaskedClosedWordAverage

section MWalksProhibitedWeightSupport
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma retainedEdgeDeparture_le_crude (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (hL : 0 ≤ L)
    (hu : ∀ q, 0 ≤ u q) (hub : ∀ q, u q ≤ crudePaddingWeight q)
    (hg : ∀ n, 1 ≤ (g n) ^ 2) (t : SignedStep) (n : ℤ) :
    retainedEdgeDeparture Q u eligible g L K extra h t n ≤ L * crudePaddingWeight t.padding := by
  unfold retainedEdgeDeparture
  split_ifs
  · exact (div_le_self (mul_nonneg hL (hu _)) (hg n)).trans
      (mul_le_mul_of_nonneg_left (hub _) hL)
  · exact mul_nonneg hL (by unfold crudePaddingWeight; positivity)

theorem retained_word_le_crude {R : ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop)
    (h : ℕ) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (hub : ∀ q, u q ≤ crudePaddingWeight q) (hg : ∀ n, 1 ≤ (g n) ^ 2)
    (step : Fin R → SignedStep) (n : ℤ) :
    scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step) ≤
      ∏ i, L * crudePaddingWeight (step i).padding := by
  rw [scalarWalkProduct_ofFn]
  apply prod_le_prod₀
  · intro i _
    exact retainedEdgeDeparture_nonneg Q u eligible g L K extra h hL hu _ _
  · intro i _
    exact retainedEdgeDeparture_le_crude Q u eligible g L K extra h hL hu hub hg _ _

theorem retained_word_padding_divisibility {R : ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop)
    (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (hn : scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h)
      n (List.ofFn step) ≠ 0) (i : Fin R) :
    ((step i).padding : ℤ) ∣ n + wordDisplacement h ((List.ofFn step).take i.val) := by
  rw [scalarWalkProduct_ofFn] at hn
  have hi : retainedEdgeDeparture Q u eligible g L K extra h (step i)
      (n + wordDisplacement h ((List.ofFn step).take i.val)) ≠ 0 := by
    intro hi
    exact hn (prod_eq_zero (mem_univ i) hi)
  unfold retainedEdgeDeparture at hi
  split_ifs at hi with ht
  · exact ht.2.2.1
  · exact (hi rfl).elim

theorem lifted_retained_word_padding_tests {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (step : Fin R → SignedStep)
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
  have hpdiv : (p.val : ℤ) ∣ data.residueOrigin x +
      wordDisplacement h ((List.ofFn step).take k.val) :=
    (show (p.val : ℤ) ∣ ((step i).padding : ℤ) by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1).trans hd
  exact (residue_offset_divisibility ((x p).val : ZMod p.val) _ _
    (data.residueOrigin_spec x p)).mp hpdiv

end TwoPointCorrelations
end MWalksProhibitedWeightSupport

section MWalksColumnPaddingBridge
namespace TwoPointCorrelations

open Finset
open scoped Classical

def columnTupleAtNat {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : ℕ) : ℕ :=
  if hi : i < R then columnTuple w ⟨i, hi⟩ else 1

def columnForwardAtNat {R : ℕ} (forward : Fin R → Bool) (i : ℕ) : Bool :=
  if hi : i < R then forward ⟨i, hi⟩ else false

def actualColumnNext {J R : ℕ} {P : Fin J → Finset ℕ}
    (h : ℕ) (forward : Fin R → Bool) (w : ColumnPrimeAssignment J R P)
    (i : ℕ) (n : ℤ) (q : ℕ) : ℤ :=
  n + (SignedStep.mk (columnForwardAtNat forward i) (columnTupleAtNat w i) q).displacement h

lemma columnTupleAtNat_val {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R) :
    columnTupleAtNat w i.val = columnTuple w i := by
  simp only [columnTupleAtNat, i.isLt, dite_true, Fin.eta]

lemma columnForwardAtNat_val {R : ℕ} (forward : Fin R → Bool) (i : Fin R) :
    columnForwardAtNat forward i.val = forward i := by
  simp only [columnForwardAtNat, i.isLt, dite_true, Fin.eta]

theorem retained_word_le_column {J k : ℕ} {P : Fin J → Finset ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (w : ColumnPrimeAssignment J (2 * k) P) (forward : Fin (2 * k) → Bool)
    (q : Fin (2 * k) → Q) (n : ℤ) :
    scalarWalkProduct h
      (retainedEdgeDeparture Q u (fun t => eligible t.tuple) g L K (fun t => extra t.tuple) h)
      n (columnTupleWord w forward (fun i => (q i).val)) ≤
      retainedColumnPaddingWeight Q u (fun w i => eligible (columnTupleAtNat w i)) g L K
        (fun w i => extra (columnTupleAtNat w i)) (actualColumnNext h forward) n w q := by
  rw [retainedColumnPaddingWeight_eq_departure_product Q u _ g L K _ _ h n w forward q]
  · unfold columnTupleWord
    rw [scalarWalkProduct_ofFn]
    apply prod_le_prod₀
    · intro i _
      exact retainedEdgeDeparture_nonneg Q u _ g L K _ h hL hu _ _
    · intro i _
      simp only [columnTupleAtNat_val]
      exact retainedEdgeDeparture_le_atom Q u _ g L K _ h hL hu _ _
  · intro i z
    simp only [actualColumnNext, columnForwardAtNat_val, columnTupleAtNat_val]

noncomputable def columnCrudeCap {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L : ℝ) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) : ℝ :=
  ∏ i, L * crudePaddingWeight (a.2 i).val

lemma columnCrudeCap_nonneg {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L : ℝ) (hL : 0 ≤ L) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    0 ≤ columnCrudeCap L a := by
  unfold columnCrudeCap crudePaddingWeight
  positivity

theorem columnCrudeCap_small {J R S T : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L : ℝ) (hL : 0 ≤ L) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) (hST : S ≤ T) :
    columnCrudeCap L a * 2 ^ S ≤ crudeTraceWeight R T (fun i => (a.2 i).val) L 1 := by
  unfold crudeTraceWeight
  rw [one_mul, mul_comm (2 ^ T)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hST) (columnCrudeCap_nonneg L hL a)

theorem columnCrudeCap_exp {J R S : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L Cs : ℝ) (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hR : (R : ℝ) ≤ 2 * L)
    (hS : (S : ℝ) ≤ Cs * L * Real.log L)
    (hq : ∀ i, (((a.2 i).val).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    columnCrudeCap L a * 2 ^ S ≤ Real.exp ((Cs + 402) * L * (Real.log L) ^ 2) := by
  have hb := crudeTraceWeight_exp_bound R S (fun i => (a.2 i).val) L 1 0 Cs
    hL hlog hR hS (by norm_num) (by simp) hq
  simpa only [crudeTraceWeight, columnCrudeCap, one_mul, zero_add, mul_comm] using hb

end TwoPointCorrelations
end MWalksColumnPaddingBridge

section MWalksProhibitedWeightIndependence
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma squarefree_divisor_congr (Qp : Finset ℕ) (q : ℕ) (hq : Squarefree q)
    (hpool : q.primeFactors ⊆ Qp) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    (q : ℤ) ∣ n ↔ (q : ℤ) ∣ m := by
  rw [squarefree_divisor_iff q hq n, squarefree_divisor_iff q hq m]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    hnm p (hpool hp)]

lemma paddingDensity_eq_of_prime_residues (Qp Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (n m : ℤ) (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) (hg : g n = g m) :
    paddingDensity Q u eligible g n = paddingDensity Q u eligible g m := by
  unfold paddingDensity
  rw [hg]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [squarefree_divisor_congr Qp q (hsq q hq) (hpool q hq) n m hnm]

lemma retainedEdgeDeparture_eq_of_prime_residues (Qp Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (hg : ∀ n m : ℤ, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) →
      (extra t n ↔ extra t m))
    (t : SignedStep) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    retainedEdgeDeparture Q u eligible g L K extra h t n =
      retainedEdgeDeparture Q u eligible g L K extra h t m := by
  by_cases hq : t.padding ∈ Q
  · have hdiv := squarefree_divisor_congr Qp t.padding (hsq _ hq) (hpool _ hq) n m hnm
    have hshift : ∀ p ∈ Qp, ((n + t.displacement h : ℤ) : ZMod p) =
        ((m + t.displacement h : ℤ) : ZMod p) := by
      intro p hp
      simp only [Int.cast_add, hnm p hp]
    have hkeep (n m : ℤ) (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
        integerEdgeKeep Q u (eligible t) g L K (extra t) n ↔
          integerEdgeKeep Q u (eligible t) g L K (extra t) m := by
      unfold integerEdgeKeep
      rw [paddingDensity_eq_of_prime_residues Qp Q u (eligible t) g hsq hpool n m hnm
        (hg n m hnm), hextra t n m hnm]
    unfold retainedEdgeDeparture
    simp only [hdiv, hkeep n m hnm, hkeep _ _ hshift, hg n m hnm]
  · simp only [retainedEdgeDeparture, hq, false_and, ite_false]

theorem retained_word_eq_of_prime_residues {R : ℕ}
    (Qp Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop) (h : ℕ)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (hg : ∀ n m : ℤ, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) →
      (extra t n ↔ extra t m))
    (step : Fin R → SignedStep) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step) =
      scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) m (List.ofFn step) := by
  rw [scalarWalkProduct_ofFn, scalarWalkProduct_ofFn]
  apply prod_congr rfl
  intro i _
  apply retainedEdgeDeparture_eq_of_prime_residues Qp Q u eligible g L K extra h hsq hpool hg hextra
  intro p hp
  simp only [Int.cast_add, hnm p hp]

theorem lifted_retained_word_independent_tuple {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (step : Fin R → SignedStep)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra t n ↔ extra t m))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ p ∈ univ.image label, p.val ∈ data.P)
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image label → x p = y p) :
    data.residueValue (fun n => scalarWalkProduct h
      (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step)) x =
    data.residueValue (fun n => scalarWalkProduct h
      (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step)) y := by
  apply data.residueValue_independent_tuple label hlabel _ _ x y hxy
  exact retained_word_eq_of_prime_residues data.Q Q u eligible g L K extra h hsq hpool hg hextra step

end TwoPointCorrelations
end MWalksProhibitedWeightIndependence

section MBoundsActualPaddingWeights
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def actualPaddingDegree (Q : Finset ℕ) (n : ℤ) : ℕ :=
  (Q.filter (fun p : ℕ => (p : ℤ) ∣ n)).card

noncomputable def actualPaddingWeight (Q : Finset ℕ) (n : ℤ) : ℝ :=
  (5 : ℝ) ^ actualPaddingDegree Q n

noncomputable def actualPaddingVertex (Q : Finset ℕ) (n : ℤ) : ℝ :=
  Real.sqrt (actualPaddingWeight Q n)

noncomputable def actualPaddingCoefficient (q : ℕ) : ℝ :=
  (4 : ℝ) ^ q.primeFactors.card

lemma actualPaddingCoefficient_nonneg (q : ℕ) : 0 ≤ actualPaddingCoefficient q := by
  unfold actualPaddingCoefficient
  positivity

lemma actualPaddingWeight_one_le (Q : Finset ℕ) (n : ℤ) : 1 ≤ actualPaddingWeight Q n :=
  one_le_pow₀ (by norm_num)

lemma actualPaddingVertex_one_le (Q : Finset ℕ) (n : ℤ) : 1 ≤ actualPaddingVertex Q n := by
  simpa only [actualPaddingVertex, Real.sqrt_one] using
    Real.sqrt_le_sqrt (actualPaddingWeight_one_le Q n)

lemma actualPaddingVertex_pos (Q : Finset ℕ) (n : ℤ) : 0 < actualPaddingVertex Q n :=
  zero_lt_one.trans_le (actualPaddingVertex_one_le Q n)

lemma actualPaddingVertex_ne_zero (Q : Finset ℕ) (n : ℤ) : actualPaddingVertex Q n ≠ 0 :=
  (actualPaddingVertex_pos Q n).ne'

lemma actualPaddingVertex_sq (Q : Finset ℕ) (n : ℤ) :
    actualPaddingVertex Q n ^ 2 = actualPaddingWeight Q n :=
  Real.sq_sqrt (zero_le_one.trans (actualPaddingWeight_one_le Q n))

lemma actualPaddingDegree_residue_congr (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    actualPaddingDegree Q n = actualPaddingDegree Q m := by
  unfold actualPaddingDegree
  congr 1
  ext p
  simp only [mem_filter]
  apply and_congr_right
  intro hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p hp]

lemma actualPaddingWeight_residue_congr (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    actualPaddingWeight Q n = actualPaddingWeight Q m := by
  unfold actualPaddingWeight
  rw [actualPaddingDegree_residue_congr Q n m hnm]

lemma actualPaddingVertex_residue_congr (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    actualPaddingVertex Q n = actualPaddingVertex Q m := by
  unfold actualPaddingVertex
  rw [actualPaddingWeight_residue_congr Q n m hnm]

noncomputable def actualPaddingDegreeCut (Q : Finset ℕ) (L : ℝ) (n : ℤ) : Prop :=
  (actualPaddingDegree Q n : ℝ) ≤ 400 * Real.log L

lemma actualPaddingDegreeCut_residue_congr (Q : Finset ℕ) (L : ℝ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    actualPaddingDegreeCut Q L n ↔ actualPaddingDegreeCut Q L m := by
  unfold actualPaddingDegreeCut
  rw [actualPaddingDegree_residue_congr Q n m hnm]

lemma actualPaddingDegree_eq_available (Q : Finset ℕ) (n : ℤ) :
    actualPaddingDegree Q n =
      (paddingAvailablePrimes Q (fun p => decide ((p.val : ℤ) ∣ n))).card := by
  rw [paddingAvailablePrimes_integer]
  rfl

lemma actualPaddingWeight_eq_tilt (Q : Finset ℕ) (n : ℤ) :
    actualPaddingWeight Q n = paddingTiltWeight Q (fun p => decide ((p.val : ℤ) ∣ n)) := by
  rw [paddingTiltWeight_eq_five_pow, ← paddingAvailablePrimes_card,
    ← actualPaddingDegree_eq_available]
  rfl

lemma actualPaddingWeight_eq_divisor_sum (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (n : ℤ) :
    actualPaddingWeight Q n = ∑ q ∈ retainedPrimeDivisors Q,
      if (q : ℤ) ∣ n then actualPaddingCoefficient q else 0 := by
  simpa only [actualPaddingWeight, actualPaddingDegree, actualPaddingCoefficient] using
    (padding_integer_weight_total Q hQ n).symm

def actualPaddingBin (η c : ℝ) (j : ℤ) (q : ℕ) : Prop :=
  (j : ℝ) * η ≤ Real.log q + c ∧ Real.log q + c < ((j : ℝ) + 1) * η

lemma actualPaddingDensity_eq_integerBin (Q : Finset ℕ) (n : ℤ) (η c : ℝ) (j : ℤ) :
    paddingDensity (retainedPrimeDivisors Q) actualPaddingCoefficient
      (actualPaddingBin η c j) (actualPaddingVertex Q) n =
      integerPaddingBinMass Q n η c j := by
  unfold paddingDensity integerPaddingBinMass
  rw [actualPaddingVertex_sq]
  change (∑ q ∈ retainedPrimeDivisors Q,
      if actualPaddingBin η c j q ∧ (q : ℤ) ∣ n then actualPaddingCoefficient q else 0) /
        (5 : ℝ) ^ (Q.filter (fun p : ℕ => (p : ℤ) ∣ n)).card = _
  have hs : (∑ q ∈ retainedPrimeDivisors Q,
      if actualPaddingBin η c j q ∧ (q : ℤ) ∣ n then actualPaddingCoefficient q else 0) =
      ∑ q ∈ retainedPrimeDivisors Q,
        if (q : ℤ) ∣ n ∧ (j : ℝ) * η ≤ Real.log q + c ∧
            Real.log q + c < ((j : ℝ) + 1) * η
        then (4 : ℝ) ^ q.primeFactors.card else 0 := by
    apply sum_congr rfl
    intro q _
    have he : actualPaddingBin η c j q ∧ (q : ℤ) ∣ n ↔
        (q : ℤ) ∣ n ∧ (j : ℝ) * η ≤ Real.log q + c ∧
          Real.log q + c < ((j : ℝ) + 1) * η := by
      unfold actualPaddingBin
      tauto
    simp only [he, actualPaddingCoefficient]
  rw [hs, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]

lemma actualPaddingDensity_nonneg (Q : Finset ℕ) (D : Finset ℕ)
    (eligible : ℕ → Prop) (n : ℤ) :
    0 ≤ paddingDensity D actualPaddingCoefficient eligible (actualPaddingVertex Q) n := by
  unfold paddingDensity
  apply div_nonneg _ (sq_nonneg _)
  apply sum_nonneg
  intro q _
  split_ifs
  · exact actualPaddingCoefficient_nonneg q
  · exact le_rfl

lemma actualPaddingDensity_le_one (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : Finset ℕ) (hD : D ⊆ retainedPrimeDivisors Q)
    (eligible : ℕ → Prop) (n : ℤ) :
    paddingDensity D actualPaddingCoefficient eligible (actualPaddingVertex Q) n ≤ 1 := by
  unfold paddingDensity
  rw [actualPaddingVertex_sq]
  apply (div_le_one (zero_lt_one.trans_le (actualPaddingWeight_one_le Q n))).mpr
  calc
    _ ≤ ∑ q ∈ D, if (q : ℤ) ∣ n then actualPaddingCoefficient q else 0 := by
      apply sum_le_sum
      intro q _
      by_cases he : eligible q <;> by_cases hd : (q : ℤ) ∣ n
      · simp only [he, hd, and_self, ite_true, le_refl]
      · simp only [he, hd, and_false, ite_false, le_refl]
      · simp only [he, hd, false_and, ite_false, ite_true]
        exact actualPaddingCoefficient_nonneg q
      · simp only [he, hd, false_and, ite_false, le_refl]
    _ ≤ ∑ q ∈ retainedPrimeDivisors Q,
        if (q : ℤ) ∣ n then actualPaddingCoefficient q else 0 := by
      apply sum_le_sum_of_subset_of_nonneg hD
      intro q _ _
      split_ifs
      · exact actualPaddingCoefficient_nonneg q
      · exact le_rfl
    _ = _ := (actualPaddingWeight_eq_divisor_sum Q hQ n).symm

lemma actualPaddingDensity_le_integerBin (Q : Finset ℕ) (D : Finset ℕ)
    (hD : D ⊆ retainedPrimeDivisors Q) (n : ℤ) (η c : ℝ) (j : ℤ) :
    paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
      (actualPaddingVertex Q) n ≤ integerPaddingBinMass Q n η c j := by
  rw [← actualPaddingDensity_eq_integerBin Q n η c j]
  unfold paddingDensity
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg hD
  intro q _ _
  split_ifs
  · exact actualPaddingCoefficient_nonneg q
  · exact le_rfl

lemma actualPaddingDensity_residue_congr (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : Finset ℕ) (hD : D ⊆ retainedPrimeDivisors Q) (eligible : ℕ → Prop)
    (n m : ℤ) (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    paddingDensity D actualPaddingCoefficient eligible (actualPaddingVertex Q) n =
      paddingDensity D actualPaddingCoefficient eligible (actualPaddingVertex Q) m :=
  paddingDensity_eq_of_prime_residues Q D actualPaddingCoefficient eligible (actualPaddingVertex Q)
    (fun _ hq => retainedPrimeDivisor_squarefree Q hQ (hD hq))
    (fun _ hq => retainedPrimeDivisor_factors Q hQ (hD hq)) n m hnm
    (actualPaddingVertex_residue_congr Q n m hnm)

lemma actualPaddingKeep_residue_congr (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : Finset ℕ) (hD : D ⊆ retainedPrimeDivisors Q) (eligible : ℕ → Prop)
    (L K : ℝ) (n m : ℤ) (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    integerEdgeKeep D actualPaddingCoefficient eligible (actualPaddingVertex Q) L K
        (actualPaddingDegreeCut Q L) n ↔
      integerEdgeKeep D actualPaddingCoefficient eligible (actualPaddingVertex Q) L K
        (actualPaddingDegreeCut Q L) m := by
  unfold integerEdgeKeep
  rw [actualPaddingDensity_residue_congr Q hQ D hD eligible n m hnm,
    actualPaddingDegreeCut_residue_congr Q L n m hnm]

end TwoPointCorrelations
end MBoundsActualPaddingWeights

end DyadicChowlaOai007
