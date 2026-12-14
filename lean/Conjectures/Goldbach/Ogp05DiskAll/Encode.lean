import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Column
import Conjectures.Goldbach.Ogp00ElliottAll.Trace20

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

section MWalksColumnGeometryEncoding

open Finset

private theorem partition_all_omitted {α : Type*} (runs : List α) :
    partitionColumnRuns (fun _ => true) runs = runs.map Sum.inr := by
  induction runs with
  | nil => rfl
  | cons a runs ih => simp only [partitionColumnRuns, ite_true, List.map_cons, ih]

theorem indexedRegularSegments_eq_nil {α : Type*} [DecidableEq α]
    (label : ℕ → α) (omitted : α → Bool) (blocks : List (ℕ × ℕ))
    (h : ∀ z, omitted z = true) : indexedRegularSegments label omitted blocks = [] := by
  have ho : omitted = fun _ => true := funext h
  subst omitted
  have hp (runs : List (ℕ × α)) :
      (partitionColumnRuns (fun _ => true) runs).filterMap (Sum.elim some (fun _ => none)) = [] := by
    rw [partition_all_omitted]
    simp only [List.filterMap_map, Function.comp_def, Sum.elim_inr, List.filterMap_eq_nil_iff]
    simp
  apply List.flatMap_eq_nil_iff.mpr
  intro b _
  exact hp _

private def emptyForestPathCode (N : ℕ) : ForestPathData.Code N 0 :=
  (⟨BinaryTree.nil, by simp⟩, Fin.elim0)

theorem column_code_from_quotient_geometry {α : Type*} [Fintype α] [DecidableEq α]
    {n N O I : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (label : Fin n → α) (perfect : Finset (Fin n)) (regular : Finset α)
    (labelNat : ℕ → α) (coefficient : ℕ → ℂ)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hentries : columnChunkEntries chunks =
      (columnPositionEntries perfect).map (fun p => (label p.1, p.2)))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList labelNat b.1 b.2))
    (D : Submodule ℂ (α → ℂ)) (anchor : regular → (α → ℂ) ⧸ D)
    (hind : LinearIndependent ℂ (fun z : regular => D.mkQ (Pi.basisFun ℂ α z)))
    (hline : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), ∀ ht : labelNat t ∈ regular,
      ∃ c : ℂ, D.mkQ (formalDeparture labelNat coefficient t) = anchor ⟨labelNat t, ht⟩ +
        c • D.mkQ (Pi.basisFun ℂ α (labelNat t)))
    (hnonzero : ∀ b ∈ blocks, ∀ a e z, b.1 ≤ a → a < e → e ≤ b.1 + b.2 →
      (∀ t ∈ Ico a e, labelNat t = z) → (∑ t ∈ Ico a e, coefficient t) ≠ 0)
    (hsize : 2 * (blocks.map Prod.snd).sum ≤ N)
    (hO : omittedPieceCount (columnChunkPieces (fun z => decide (z ∉ regular)) chunks) ≤ O)
    (hI : ((columnPositionEntries perfect).filter (fun a => !a.2)).length ≤ I) :
    ∃ code : ColumnDecoderCode N
        (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).length O I,
      decodeColumnPrefixPattern hn code = fun i j => decide (label i = label j) := by
  classical
  by_cases hR : regular.Nonempty
  · let base : regular := ⟨hR.choose, hR.choose_spec⟩
    let rename : α → regular := fun z => if hz : z ∈ regular then ⟨z, hz⟩ else base
    have hrename (z : α) (hz : z ∈ regular) : rename z = ⟨z, hz⟩ := by
      simp only [rename, dite_eq_left hz]
    have hname : ∀ z, decide (z ∉ regular) = false → (rename z : α) = z := by
      intro z hz
      have hr : z ∈ regular := by simpa using hz
      rw [hrename z hr]
    have hl : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), decide (labelNat t ∉ regular) = false →
        ∃ c : ℂ, D.mkQ (formalDeparture labelNat coefficient t) = anchor (rename (labelNat t)) +
          c • D.mkQ (Pi.basisFun ℂ α (rename (labelNat t))) := by
      intro b hb t ht hr
      have hm : labelNat t ∈ regular := by simpa using hr
      simpa only [hrename _ hm] using hline b hb t ht hm
    obtain ⟨number, pathCode, hbound, hinj, hdecode⟩ := indexed_block_family_numbering D anchor
      (fun z : regular => (z : α)) rename labelNat coefficient (fun z => decide (z ∉ regular))
      blocks hind hname hl hnonzero hsize
    obtain ⟨code, _, hp⟩ := column_code_from_regular_forest hN hn label perfect regular number
      (fun z => number (rename z)) (fun z hz => congrArg number (hrename z hz))
      labelNat chunks blocks hentries hblocks pathCode hbound hinj hdecode hO hI
    exact ⟨code, hp⟩
  · have hno (z : α) : z ∉ regular := fun hz => hR ⟨z, hz⟩
    have hs := indexedRegularSegments_eq_nil labelNat (fun z => decide (z ∉ regular)) blocks
      (fun z => by simp [hno z])
    let number : regular → ℕ := fun z => False.elim (hno z z.property)
    let pathCode : ForestPathData.Code N
        (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).length := by
      rw [hs]
      exact emptyForestPathCode N
    have hbound : ∀ segment ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
        ∀ p ∈ segment, (0 : ℕ) < N := by simp only [hs, List.not_mem_nil, false_implies, implies_true]
    have hinj : ∀ segment ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
        ∀ p ∈ segment,
        ∀ other ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
        ∀ q ∈ other, (0 : ℕ) = 0 → p.2 = q.2 := by
      simp only [hs, List.not_mem_nil, false_implies, implies_true]
    have hd : List.ofFn (fun i => evenEntries (decodeForestPaths pathCode i)) =
        (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).map
          (fun segment => segment.map (fun _ => (0 : ℕ))) := by
      have hl : (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).length = 0 := by rw [hs]; rfl
      exact List.eq_nil_of_length_eq_zero (by simp only [List.length_ofFn, hl]) |>.trans (by rw [hs]; rfl)
    obtain ⟨code, _, hp⟩ := column_code_from_regular_forest hN hn label perfect regular number
      (fun _ => 0) (fun z hz => (hno z hz).elim)
      labelNat chunks blocks hentries hblocks pathCode hbound hinj hd hO hI
    exact ⟨code, hp⟩

end MWalksColumnGeometryEncoding

section MBoundsLowRankColumnEncoding

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

def imperfectColumnCount (perfect : Finset (Fin n)) : ℕ :=
  ((columnPositionEntries perfect).filter (fun p => !p.2)).length

theorem imperfectColumnCount_le (perfect : Finset (Fin n)) :
    imperfectColumnCount perfect ≤ n := by
  exact (List.length_filter_le _ _).trans (by simp [columnPositionEntries])

def ShortColumnGeometry (label : Fin n → α) (hn : 0 < n)
    (coefficient : ℕ → ℂ) (perfect : Finset (Fin n)) (s : ℕ) : Prop :=
  ∀ start len, start + len ≤ n → len ≤ s →
      (∀ t ∈ intervalPositions (start, len), columnNatPerfect perfect t = true) →
      (∀ i j k : Fin (blockLabelList (columnNatLabel label hn) start len).length,
        i ≤ j → j ≤ k →
        (blockLabelList (columnNatLabel label hn) start len).get i =
          (blockLabelList (columnNatLabel label hn) start len).get k →
        (blockLabelList (columnNatLabel label hn) start len).get j =
          (blockLabelList (columnNatLabel label hn) start len).get i) ∧
      (∀ a b z, start ≤ a → a < b → b ≤ start + len →
        (∀ t ∈ Ico a b, columnNatLabel label hn t = z) →
        (∑ t ∈ Ico a b, coefficient t) ≠ 0)

theorem low_rank_short_column_code (label : Fin n → α) (hn : 0 < n)
    (coefficient : ℕ → ℂ) (perfect : Finset (Fin n)) (s r : ℕ) (hs : 0 < s)
    (hno : ∀ S : Finset (EqualLabelPairs (fun i : perfect => label i.val)), S.card = r →
      ¬LinearIndependent ℂ (pairFamily (labelPairVectors (fun i : perfect => label i.val)
        (fun i => formalDeparture (columnNatLabel label hn) coefficient i.val.val)) S))
    (hgeometry : ShortColumnGeometry label hn coefficient perfect s) :
    ∃ omittedLabels blocks segments omittedRuns : ℕ,
      omittedLabels < 2 * r ∧
      blocks ≤ n / s + imperfectColumnCount perfect + 1 ∧
      segments ≤ (omittedLabels + 1) * blocks ∧
      omittedRuns ≤ omittedLabels * blocks ∧
      segments ≤ n ∧ omittedRuns ≤ n ∧
      ∃ code : ColumnDecoderCode (2 * n) segments omittedRuns (imperfectColumnCount perfect),
        decodeColumnPrefixPattern (show n ≤ 2 * n by omega) code =
          fun i j => decide (label i = label j) := by
  classical
  let labelNat := columnNatLabel label hn
  let chunks := shortColumnChunks label hn perfect s
  obtain ⟨blocks, hblocks, hsum, hcount, hvalid⟩ := shortColumnChunks_blocks label hn perfect s hs
  obtain ⟨D, regular, anchor, hsmall, hind, hline⟩ :=
    exists_regular_line_anchors (fun i : perfect => label i.val)
      (fun i => formalDeparture labelNat coefficient i.val.val) r hno
  have hl : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), ∀ ht : labelNat t ∈ regular,
      ∃ c : ℂ, D.mkQ (formalDeparture labelNat coefficient t) =
        anchor ⟨labelNat t, ht⟩ + c • D.mkQ (Pi.basisFun ℂ α (labelNat t)) := by
    intro b hb t ht hr
    obtain ⟨htlo, hthi⟩ := mem_Ico.mp ht
    have htn : t < n := (mem_Ico.mp ht).2.trans_le (hvalid b hb).1
    have htp : columnNatPerfect perfect t = true := (hvalid b hb).2.2 t (by
      simp only [intervalPositions, List.mem_map, List.mem_range]
      exact ⟨t - b.1, by omega, by omega⟩)
    have hip : (⟨t, htn⟩ : Fin n) ∈ perfect := by
      simpa only [columnNatPerfect, dite_eq_left htn, decide_eq_true_eq] using htp
    exact hline ⟨labelNat t, hr⟩ ⟨⟨t, htn⟩, hip⟩ (by
      change label ⟨t, htn⟩ = columnNatLabel label hn t
      simp only [columnNatLabel, dite_eq_left htn])
  have hg (b) (hb : b ∈ blocks) := hgeometry b.1 b.2
    (hvalid b hb).1 (hvalid b hb).2.1 (hvalid b hb).2.2
  have hi : ∀ l, Sum.inl l ∈ chunks → ∀ i j k : Fin l.length,
      i ≤ j → j ≤ k → l.get i = l.get k → l.get j = l.get i := by
    intro l hl
    have hm : l ∈ chunks.filterMap (Sum.elim some (fun _ => none)) :=
      List.mem_filterMap.mpr ⟨.inl l, hl, rfl⟩
    rw [hblocks] at hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    exact (hg b hb).1
  have ho := columnChunk_piece_budgets chunks regularᶜ hi
  let pieces := columnChunkPieces (fun z => decide (z ∉ regular)) chunks
  let S := (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).length
  let O := omittedPieceCount pieces
  have hp : (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).map
      (List.map Prod.snd) = pieces.filterMap (Sum.elim some (fun _ => none)) :=
    indexedRegularSegments_eq_regular_pieces labelNat _ chunks blocks hblocks
  have hS : S = regularPieceCount pieces := by
    have he := congrArg List.length hp
    simpa only [List.length_map, regularPieceCount] using he
  have hB : perfectChunkCount chunks = blocks.length := by
    change (chunks.filterMap (Sum.elim some (fun _ => none))).length = blocks.length
    change (shortColumnChunks label hn perfect s |>.filterMap (Sum.elim some (fun _ => none))).length = _
    rw [hblocks, List.length_map]
  have hO : O ≤ regularᶜ.card * blocks.length := by
    simpa only [pieces, mem_compl, hB] using ho.1
  have hSbound : S ≤ (regularᶜ.card + 1) * blocks.length := by
    rw [hS]
    simpa only [pieces, mem_compl, hB] using ho.2
  have hentries := shortColumnChunks_entries label hn perfect s
  have hpieces : pieces.length ≤ n := (columnChunkPieces_length_le _ chunks).trans (by
    rw [hentries]
    simp only [List.length_map, columnPositionEntries, List.length_ofFn]
    exact le_rfl)
  have hSn : S ≤ n := by
    rw [hS]
    exact (List.length_filterMap_le _ _).trans hpieces
  have hOn : O ≤ n := (List.length_filterMap_le _ _).trans hpieces
  obtain ⟨code, hcode⟩ := column_code_from_quotient_geometry (by omega : 0 < 2 * n)
    (by omega : n ≤ 2 * n) label perfect regular labelNat coefficient chunks blocks hentries hblocks
    D anchor hind hl (fun b hb => (hg b hb).2) (Nat.mul_le_mul_left 2 hsum) le_rfl le_rfl
  exact ⟨regularᶜ.card, blocks.length, S, O, hsmall, hcount, hSbound, hO, hSn, hOn, code, hcode⟩

end MBoundsLowRankColumnEncoding
section MBoundsLitBlockGeometry

open Finset

theorem positiveWord_iff_departures (h : G) (x : G) (w : List SignedStep) :
    PositiveWord h x w ↔ ∀ i : Fin w.length,
      (w.get i).divisor ∣ x + wordDisplacement h (w.take i.val) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rw [positiveWord_cons, ih]
      constructor
      · rintro ⟨ha, hw⟩ i
        rcases i with ⟨i, hi⟩
        cases i with
        | zero => simpa using ha
        | succ i =>
            simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
              wordDisplacement_cons, add_assoc] using hw ⟨i, by simpa using hi⟩
      · intro hw
        refine ⟨?_, ?_⟩
        · simpa using hw ⟨0, by simp⟩
        · intro i
          simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
            wordDisplacement_cons, add_assoc] using hw ⟨i.val + 1, by simp⟩

theorem positiveWord_slice_of_lit {h : G} {x : G} {w : List SignedStep}
    (start len : ℕ) (hend : start + len ≤ w.length)
    (hlit : ∀ i : Fin w.length, start ≤ i.val → i.val < start + len →
      (w.get i).divisor ∣ x + wordDisplacement h (w.take i.val)) :
    PositiveWord h (x + wordDisplacement h (w.take start)) (wordSlice w start (start + len)) := by
  rw [positiveWord_iff_departures]
  intro i
  have hi : i.val < len := by
    have hl : (wordSlice w start (start + len)).length = len := by
      rw [wordSlice_length w (a := start) (b := start + len) (by omega) hend, Nat.add_sub_cancel_left]
    exact i.isLt.trans_eq hl
  have hp := hlit ⟨start + i.val, by omega⟩
    (show start ≤ start + i.val by omega) (show start + i.val < start + len by omega)
  have htake : (wordSlice w start (start + len)).take i.val = wordSlice w start (start + i.val) := by
    simp only [wordSlice, List.take_take, Nat.add_sub_cancel_left, Nat.min_eq_left hi.le]
  have he := congrArg (wordDisplacement h) (wordSlice_split w (show start ≤ start + i.val by omega))
  rw [wordDisplacement_append] at he
  change ((wordSlice w start (start + len))[i.val]).divisor ∣ _
  rw [htake]
  simpa only [List.get_eq_getElem, wordSlice, List.getElem_take, List.getElem_drop,
    ← he, add_assoc] using hp

theorem wordVertex_slice {h : G} {x y : G} {w : List SignedStep}
    (start len : ℕ)
    (hy : WordVertex h (x + wordDisplacement h (w.take start))
      (wordSlice w start (start + len)) y) : WordVertex h x w y := by
  obtain ⟨a, b, hab, hy⟩ := hy
  refine ⟨w.take start ++ a, b ++ w.drop (start + len), ?_, ?_⟩
  · calc
      w = w.take (start + len) ++ w.drop (start + len) := (List.take_append_drop _ _).symm
      _ = (w.take start ++ wordSlice w start (start + len)) ++ w.drop (start + len) := by
        rw [wordSlice_split w (by omega)]
      _ = (w.take start ++ a) ++ (b ++ w.drop (start + len)) := by
        rw [hab]
        simp only [List.append_assoc]
  · rw [wordDisplacement_append]
    simpa only [add_assoc] using hy

namespace ColumnWordPattern

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in

theorem short_geometry_of_lit (w : ColumnWordPattern α) (hn : 0 < w.length)
    (value : α → G) (hvalue : Function.Injective value) (hprime : ∀ z, IsPrimaryPrime (value z))
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h : G} {s J : ℕ} {supply : G → G → Prop} {x : G} (hh : h ≠ 0)
    (perfect : Finset (Fin w.length))
    (hlit : ∀ i ∈ perfect, (w.step value i.val).divisor ∣
      x + wordDisplacement h ((w.word value).take i.val))
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, a.padding ≠ 0)
    (hsq : ∀ a ∈ w.word value, Canonical a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hchain : ∀ start len, start + len ≤ w.length → len ≤ s →
      (∀ t ∈ intervalPositions (start, len), columnNatPerfect perfect t = true) →
      (wordSlice (w.word value) start (start + len)).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (w.word value) y → ¬ProhibitedSite h s supply y) :
    ShortColumnGeometry (fun i : Fin w.length => w.label i.val) hn
      (fun t => (w.coefficient h t : ℂ)) perfect s := by
  intro start len hend hlen hperfect
  have hlabel (t : ℕ) (ht : t < w.length) :
      columnNatLabel (fun i : Fin w.length => w.label i.val) hn t = w.label t := by
    simp only [columnNatLabel, dite_eq_left ht]
  have hpositive := positiveWord_slice_of_lit (h := h) (x := x) (w := w.word value)
    start len (by simpa using hend) (by
      intro i hlo hhi
      have hit : i.val < w.length := by simpa only [word_length] using i.isLt
      have hp := hperfect i.val (by
        simp only [intervalPositions, List.mem_map, List.mem_range]
        exact ⟨i.val - start, by omega, by omega⟩)
      have him : (⟨i.val, hit⟩ : Fin w.length) ∈ perfect := by
        simpa only [columnNatPerfect, dite_eq_left hit, decide_eq_true_eq] using hp
      change ((w.word value)[i.val]).divisor ∣ _
      simpa only [word, List.getElem_ofFn] using hlit ⟨i.val, hit⟩ him)
  have hg := w.block_geometry_of_slice value hvalue hprime hother start len hend hlen
    hpositive hh heligible hq hsq hcard (hchain start len hend hlen hperfect) hsupport
    (fun y hy => hsurvive y (wordVertex_slice start len hy))
  constructor
  · intro i j k hij hjk he
    have hi : i.val < len := by simpa only [blockLabelList, List.length_map, List.length_range] using i.isLt
    have hj : j.val < len := by simpa only [blockLabelList, List.length_map, List.length_range] using j.isLt
    have hk : k.val < len := by simpa only [blockLabelList, List.length_map, List.length_range] using k.isLt
    have hget (q : Fin (blockLabelList (columnNatLabel (fun i : Fin w.length => w.label i.val) hn) start len).length)
        (hq : q.val < len) :
        (blockLabelList (columnNatLabel (fun i : Fin w.length => w.label i.val) hn) start len).get q =
          w.label (start + q.val) := by
      change (blockLabelList (columnNatLabel (fun i : Fin w.length => w.label i.val) hn) start len)[q.val] = _
      simp only [blockLabelList, List.getElem_map, List.getElem_range]
      exact hlabel _ (by omega)
    rw [hget i hi, hget k hk] at he
    rw [hget j hj, hget i hi]
    exact hg.1 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk he
  · intro a b z ha hab hb hc
    apply hg.2 a b z ha hab hb
    intro t ht
    rw [← hlabel t (by have := (mem_Ico.mp ht).2; omega)]
    exact hc t ht

end ColumnWordPattern

end MBoundsLitBlockGeometry

section MBoundsLowRankColumnCover

open Finset Filter

theorem low_rank_column_in_budget_universe {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (label : Fin n → α) (hn : 0 < n)
    (coefficient : ℕ → ℂ) (perfect : Finset (Fin n)) (s r : ℕ) (hs : 0 < s)
    (L : ℝ) (hL : 1 ≤ L) (hnL : (n : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (imperfectColumnCount perfect : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ S : Finset (EqualLabelPairs (fun i : perfect => label i.val)), S.card = r →
      ¬LinearIndependent ℂ (pairFamily (labelPairVectors (fun i : perfect => label i.val)
        (fun i => formalDeparture (columnNatLabel label hn) coefficient i.val.val)) S))
    (hgeometry : ShortColumnGeometry label hn coefficient perfect s) :
    ∃ code : BudgetColumnCode (2 * n) L,
      decodeBudgetColumnPattern (show n ≤ 2 * n by omega) code =
        fun i j => decide (label i = label j) := by
  obtain ⟨O, B, S, R, hO, hB, hS, hR, hSn, hRn, code, hcode⟩ :=
    low_rank_short_column_code label hn coefficient perfect s r hs hno hgeometry
  have hO' : (O : ℝ) ≤ 2 * L ^ (1 / 50 : ℝ) := by
    have : (O : ℝ) < 2 * r := by exact_mod_cast hO
    linarith
  have hbudget := column_budget_bound L hL n s (imperfectColumnCount perfect) O B S R
    hnL hsL hI hO' (by omega) hS hR
  obtain ⟨full, hfull⟩ := budget_column_code_of_counts (by omega : n ≤ 2 * n)
    (by omega : S ≤ 2 * n) (by omega : R ≤ 2 * n)
    ((imperfectColumnCount_le perfect).trans (by omega)) hbudget code
  exact ⟨full, hfull.trans hcode⟩

end MBoundsLowRankColumnCover

section MBoundsMidpointCut

open Finset

theorem imperfectColumnCount_eq_card_compl {n : ℕ} (perfect : Finset (Fin n)) :
    imperfectColumnCount perfect = perfectᶜ.card := by
  classical
  let entries := (List.finRange n).filter (fun i => !decide (i ∈ perfect))
  have he : columnPositionEntries perfect =
      (List.finRange n).map (fun i => (i, decide (i ∈ perfect))) := by
    simp [columnPositionEntries, List.finRange, List.map_ofFn, Function.comp_def]
  have hn : entries.Nodup := (List.nodup_finRange n).filter _
  have hs : entries.toFinset = perfectᶜ := by
    ext i
    simp [entries]
  rw [imperfectColumnCount, he, List.filter_map, List.length_map]
  change entries.length = perfectᶜ.card
  rw [← List.toFinset_card_of_nodup hn, hs]

theorem imperfectColumnCount_erase_le {n : ℕ} (perfect : Finset (Fin n)) (cut : Fin n) :
    imperfectColumnCount (perfect.erase cut) ≤ imperfectColumnCount perfect + 1 := by
  classical
  rw [imperfectColumnCount_eq_card_compl, imperfectColumnCount_eq_card_compl]
  have hs : (perfect.erase cut)ᶜ ⊆ insert cut perfectᶜ := by
    intro i hi
    by_cases he : i = cut
    · simp [he]
    · have hp : i ∉ perfect := by
        intro hip
        exact (mem_compl.mp hi) (mem_erase.mpr ⟨he, hip⟩)
      exact mem_insert_of_mem (mem_compl.mpr hp)
  exact (card_le_card hs).trans (card_insert_le _ _)

theorem perfect_block_avoids_cut {n : ℕ} (perfect : Finset (Fin n)) (cut : Fin n)
    (start len : ℕ) (_hend : start + len ≤ n)
    (hperfect : ∀ t ∈ intervalPositions (start, len),
      columnNatPerfect (perfect.erase cut) t = true) :
    start + len ≤ cut.val ∨ cut.val < start := by
  by_contra h
  have hlo : start ≤ cut.val := by omega
  have hhi : cut.val < start + len := by omega
  have hm : cut.val ∈ intervalPositions (start, len) := by
    simp only [intervalPositions, List.mem_map, List.mem_range]
    exact ⟨cut.val - start, by omega, by omega⟩
  have hp := hperfect cut.val hm
  simp [columnNatPerfect_fin] at hp

theorem isChain_slice_of_two_halves {α : Type*} {R : α → α → Prop}
    (w : List α) (cut start len : ℕ)
    (hleft : (w.take cut).IsChain R) (hright : (w.drop cut).IsChain R)
    (hside : start + len ≤ cut ∨ cut ≤ start) :
    ((w.drop start).take len).IsChain R := by
  rcases hside with hl | hr
  · have hs := (hleft.drop start).take len
    simpa only [List.drop_take, List.take_take, Nat.min_eq_left (by omega : len ≤ cut - start)] using hs
  · have hs := (hright.drop (start - cut)).take len
    simpa only [List.drop_drop, Nat.add_sub_cancel' hr] using hs

theorem trace_perfect_block_chain {n : ℕ} (perfect : Finset (Fin n)) (cut : Fin n)
    (w : List SignedStep)
    (hleft : (w.take cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hright : (w.drop cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (start len : ℕ) (hend : start + len ≤ n)
    (hperfect : ∀ t ∈ intervalPositions (start, len),
      columnNatPerfect (perfect.erase cut) t = true) :
    (wordSlice w start (start + len)).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have hs := perfect_block_avoids_cut perfect cut start len hend hperfect
  have hc := isChain_slice_of_two_halves w cut.val start len hleft hright
    (hs.imp_right Nat.le_of_lt)
  simpa only [wordSlice, Nat.add_sub_cancel_left] using hc

theorem eventually_imperfect_with_cut_bound :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ singletons unlit imperfect : ℕ,
      imperfect ≤ singletons + unlit + 1 →
      (singletons : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      (unlit : ℝ) ≤ L ^ (1 / 50 : ℝ) →
      (imperfect : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) := by
  have hp := (tendsto_rpow_atTop (show 0 < (23 / 100 : ℝ) by norm_num)).eventually
    (Filter.eventually_ge_atTop 2)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hp] with L hL hp
  intro S U I hI hS hU
  have hone : 1 ≤ L ^ (1 / 50 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have he : L ^ (1 / 50 : ℝ) * L ^ (23 / 100 : ℝ) = L ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith : 0 < L)]
    norm_num
  have hprod := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by linarith) (1 / 50 : ℝ))
  have hi : (I : ℝ) ≤ (S : ℝ) + U + 1 := by exact_mod_cast hI
  nlinarith

end MBoundsMidpointCut

section MBoundsNumericalColumnCover
namespace ColumnWordPattern

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem numerical_column_in_universe (w : ColumnWordPattern α) (hn : 0 < w.length)
    (value : α → G) (hvalue : Function.Injective value) (hprime : ∀ z, IsPrimaryPrime (value z))
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h : G} {s J r : ℕ} {supply : G → G → Prop} {x : G} (hh : h ≠ 0) (hs : 0 < s)
    (perfect : Finset (Fin w.length)) (cut : Fin w.length)
    (hlit : ∀ i ∈ perfect, (w.step value i.val).divisor ∣
      x + wordDisplacement h ((w.word value).take i.val))
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, a.padding ≠ 0)
    (hsq : ∀ a ∈ w.word value, Canonical a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hleft : ((w.word value).take cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hright : ((w.word value).drop cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (w.word value) y → ¬ProhibitedSite h s supply y)
    (L : ℝ) (hL : 1 ≤ L) (hnL : (w.length : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (imperfectColumnCount (perfect.erase cut) : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ S : Finset (EqualLabelPairs
        (fun i : perfect.erase cut => w.label i.val.val)), S.card = r →
      ¬LinearIndependent ℂ (pairFamily (labelPairVectors
        (fun i : perfect.erase cut => w.label i.val.val)
        (fun i => formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
          (fun t => (w.coefficient h t : ℂ)) i.val.val)) S)) :
    ∃ code : BudgetColumnCode (2 * w.length) L,
      decodeBudgetColumnPattern (show w.length ≤ 2 * w.length by omega) code =
        fun i j => decide (w.label i.val = w.label j.val) := by
  have hg := w.short_geometry_of_lit hn value hvalue hprime hother hh (perfect.erase cut)
    (fun i hi => hlit i (mem_of_mem_erase hi)) heligible hq hsq hcard
    (fun start len hend _ hp => trace_perfect_block_chain perfect cut (w.word value)
      hleft hright start len hend hp) hsupport hsurvive
  exact low_rank_column_in_budget_universe (fun i : Fin w.length => w.label i.val) hn
    (fun t => (w.coefficient h t : ℂ)) (perfect.erase cut) s r hs L hL hnL hsL hrL hI hno hg

end ColumnWordPattern
end MBoundsNumericalColumnCover
