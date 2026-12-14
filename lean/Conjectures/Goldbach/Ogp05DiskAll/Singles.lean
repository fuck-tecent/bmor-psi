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

section MWalksProhibitedManyUnlitDecay

open Finset Filter
open scoped Classical

theorem eventually_prohibited_many_unlit_decay (C Ce Cs : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) :
    ∀ᶠ L : ℝ in atTop, ∀ (R J M S B : ℕ) (h : G) (s D : ℕ)
      (data : ProhibitedPrimeFamily h J M)
      (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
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
      (∀ p ∈ data.P, H ≤ gnorm p) →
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
  have hlow : ∀ w ∈ F, ∀ p ∈ nonsingletonLabels (label w), H ≤ gnorm p.val := by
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

end MWalksProhibitedManyUnlitDecay

section MWalksColumnManyUnlitDecay

open Finset Filter
open scoped Classical

theorem eventually_prohibited_column_many_unlit_decay (C Ce Cs : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) :
    ∀ᶠ L : ℝ in atTop, ∀ (R J M S B : ℕ) (h : G) (s D : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
      (P : Fin J → Finset G) (Q : Finset G) (forward : Fin R → Bool)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → Q)))
      (label : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → Q)) → ℝ) (outer H : ℝ),
      (∀ j, ∀ p ∈ P j, IsPrimaryPrime p) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
      ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      ((R * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      0 ≤ outer → outer ≤ Real.exp (Ce * L) →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ p ∈ data.P, H ≤ gnorm p) →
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

end MWalksColumnManyUnlitDecay

section MWalksProhibitedSingletonDecay

open Finset Filter
open scoped Classical

theorem eventually_prohibited_singleton_decay (Cs Cw : ℝ) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : G) (J M R B s n D K H Y : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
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
      (∀ p ∈ data.P, H ≤ gnorm p) → (∀ p ∈ data.P, gnorm p ≤ Y) →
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
          then (1 : ℝ) else 0) - (gnorm (label main t).val : ℝ)⁻¹)) *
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

end MWalksProhibitedSingletonDecay

section MWalksProhibitedNumericalSingletonDecay

open Finset Filter
open scoped Classical

theorem eventually_prohibited_numerical_singleton_decay (Cs Cw : ℝ)
    (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : G) (J M R B s n D K H Y : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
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
      (∀ p ∈ data.P, H ≤ gnorm p) → (∀ p ∈ data.P, gnorm p ≤ Y) →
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

end MWalksProhibitedNumericalSingletonDecay

section MWalksColumnSingletonDecay

open Finset Filter
open scoped Classical

theorem eventually_prohibited_column_singleton_decay (Cs Cw : ℝ)
    (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : G) (J M R B s n D K H Y : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B)
      (P : Fin J → Finset G) (Q : Finset G)
      (forward : Fin R → Bool)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → Q)))
      (label : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → Q)) → ℝ) (A : ℝ),
      (∀ j, ∀ p ∈ P j, IsPrimaryPrime p) →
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
      (∀ p ∈ data.P, H ≤ gnorm p) → (∀ p ∈ data.P, gnorm p ≤ Y) →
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

end MWalksColumnSingletonDecay
