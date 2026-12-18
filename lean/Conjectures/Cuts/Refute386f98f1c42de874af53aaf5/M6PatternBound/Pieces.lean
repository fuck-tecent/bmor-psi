import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound.ElemSeg

/-!
# M6 Submodule 6: Pieces, Occurrences, Overlap & Joins
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section PiecesAndOccurrences

variable {K0 C_nat I L : ℕ}

/-- Lower integer edge index `⌈k * t - 1/2⌉₊` of the `k`-th piece interval `[k*t, (k+1)*t)`. -/
noncomputable def pieceLo (t : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil ((k : ℝ) * t - 1 / 2)

lemma pieceLo_le_iff {t : ℝ} (k p : ℕ) :
    pieceLo t k ≤ p ↔ (k : ℝ) * t ≤ (p : ℝ) + 1 / 2 := by
  unfold pieceLo
  rw [Nat.ceil_le]
  constructor <;> intro h <;> linarith

lemma lt_pieceLo_iff {t : ℝ} (k p : ℕ) :
    p < pieceLo t k ↔ (p : ℝ) + 1 / 2 < (k : ℝ) * t := by
  rw [← not_le, pieceLo_le_iff, not_le]

lemma pieceLo_mono {t : ℝ} (ht : 0 ≤ t) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    pieceLo t k₁ ≤ pieceLo t k₂ := by
  unfold pieceLo
  apply Nat.ceil_mono
  have hk : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast h
  nlinarith

lemma pieceLo_bounds {t : ℝ} (ht : 1 ≤ t) (k : ℕ) :
    (k : ℝ) * t - 1 / 2 ≤ (pieceLo t k : ℝ) ∧ (pieceLo t k : ℝ) < (k : ℝ) * t + 1 / 2 := by
  unfold pieceLo
  constructor
  · exact Nat.le_ceil _
  · cases k with
    | zero =>
      have h0 : Nat.ceil ((0 : ℕ) * t - 1 / 2) = 0 := by
        rw [Nat.ceil_eq_zero]; norm_num
      rw [h0]; norm_num
    | succ m =>
      have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * t - 1 / 2 := by
        have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      have hlt := Nat.ceil_lt_add_one hnn
      linarith

/-- Number of full pieces on chain `ci` of `bp`. -/
noncomputable def PatternBlueprint.numPieces (bp : PatternBlueprint K0 C_nat I L)
    (ci : Fin bp.numChains) : ℕ :=
  Nat.floor ((bp.chainLen ci : ℝ) / bp.pieceLen)

lemma PatternBlueprint.lt_numPieces_iff (bp : PatternBlueprint K0 C_nat I L)
    (ht : 0 < bp.pieceLen) (ci : Fin bp.numChains) (k : ℕ) :
    k < bp.numPieces ci ↔ ((k + 1 : ℕ) : ℝ) * bp.pieceLen ≤ (bp.chainLen ci : ℝ) := by
  unfold PatternBlueprint.numPieces
  have h1 : k < Nat.floor ((bp.chainLen ci : ℝ) / bp.pieceLen) ↔
      k + 1 ≤ Nat.floor ((bp.chainLen ci : ℝ) / bp.pieceLen) := Nat.succ_le_iff.symm
  rw [h1, Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg _) (le_of_lt ht)), le_div_iff₀ ht]

lemma PatternBlueprint.pieceLo_succ_le_chainLen (bp : PatternBlueprint K0 C_nat I L)
    (ht : 0 < bp.pieceLen) (ci : Fin bp.numChains) (k : ℕ) (hk : k < bp.numPieces ci) :
    pieceLo bp.pieceLen (k + 1) ≤ bp.chainLen ci := by
  have hle := (bp.lt_numPieces_iff ht ci k).mp hk
  unfold pieceLo
  rw [Nat.ceil_le]
  linarith

lemma PatternBlueprint.pieceLo_numPieces_le_chainLen (bp : PatternBlueprint K0 C_nat I L)
    (ht : 0 < bp.pieceLen) (ci : Fin bp.numChains) :
    pieceLo bp.pieceLen (bp.numPieces ci) ≤ bp.chainLen ci := by
  unfold pieceLo PatternBlueprint.numPieces
  rw [Nat.ceil_le]
  have h1 : (Nat.floor ((bp.chainLen ci : ℝ) / bp.pieceLen) : ℝ) ≤
      (bp.chainLen ci : ℝ) / bp.pieceLen :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (le_of_lt ht))
  have h2 := (le_div_iff₀ ht).mp h1
  linarith

lemma PatternBlueprint.endFrag_lt (bp : PatternBlueprint K0 C_nat I L)
    (ht : 1 ≤ bp.pieceLen) (ci : Fin bp.numChains) :
    ((bp.chainLen ci - pieceLo bp.pieceLen (bp.numPieces ci) : ℕ) : ℝ) < bp.pieceLen + 1 := by
  have hle := bp.pieceLo_numPieces_le_chainLen (by linarith) ci
  have hlo := (pieceLo_bounds ht (bp.numPieces ci)).1
  have hhi : (bp.chainLen ci : ℝ) / bp.pieceLen < ((bp.numPieces ci : ℝ) + 1) :=
    Nat.lt_floor_add_one _
  have hhi' : (bp.chainLen ci : ℝ) < ((bp.numPieces ci : ℝ) + 1) * bp.pieceLen :=
    (div_lt_iff₀ (by linarith)).mp hhi
  rw [Nat.cast_sub hle]
  linarith

/-- A piece `(ci, k)` of the blueprint `bp`. -/
abbrev BpPiece (bp : PatternBlueprint K0 C_nat I L) : Type :=
  Σ ci : Fin bp.numChains, Fin (bp.numPieces ci)

/-- Number of edges in piece `β`. -/
noncomputable def PatternBlueprint.pieceLenNat (bp : PatternBlueprint K0 C_nat I L)
    (β : BpPiece bp) : ℕ :=
  pieceLo bp.pieceLen (β.2.1 + 1) - pieceLo bp.pieceLen β.2.1

lemma PatternBlueprint.pieceLenNat_bounds (bp : PatternBlueprint K0 C_nat I L)
    (ht : 1 ≤ bp.pieceLen) (β : BpPiece bp) :
    bp.pieceLen - 1 < (bp.pieceLenNat β : ℝ) ∧ (bp.pieceLenNat β : ℝ) < bp.pieceLen + 1 := by
  unfold PatternBlueprint.pieceLenNat
  have hmono := pieceLo_mono (by linarith : 0 ≤ bp.pieceLen) (Nat.le_succ β.2.1)
  rw [Nat.cast_sub hmono]
  have h1 := pieceLo_bounds ht β.2.1
  have h2 := pieceLo_bounds ht (β.2.1 + 1)
  push_cast at h2
  constructor <;> linarith

/-- Multiplicity of piece `β` (equal to the multiplicity of its chain). -/
def PatternBlueprint.pieceMult (bp : PatternBlueprint K0 C_nat I L) (β : BpPiece bp) : ℕ :=
  bp.chainMult β.1

/-- An occurrence `(f, idx, k)` of a piece within a specific chain traversal of path `f`. -/
abbrev BpOcc (bp : PatternBlueprint K0 C_nat I L) : Type :=
  Σ (f : Fin bp.k) (idx : Fin (bp.traversals f).length),
    Fin (bp.numPieces ((bp.traversals f)[idx.1]'idx.2).1)

/-- The piece underlying an occurrence `ω`. -/
def BpOcc.piece {bp : PatternBlueprint K0 C_nat I L} (ω : BpOcc bp) : BpPiece bp :=
  ⟨((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).1, ω.2.2⟩

/-- Linear start position of occurrence `ω` on path `ω.1`. -/
noncomputable def PatternBlueprint.occLo (bp : PatternBlueprint K0 C_nat I L) (ω : BpOcc bp) : ℕ :=
  let t_item := (bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2
  let pLo := pieceLo bp.pieceLen ω.2.2.1
  let pHi := pieceLo bp.pieceLen (ω.2.2.1 + 1)
  bp.travOffset ω.1 ω.2.1.1 + if t_item.2 then pLo else bp.chainLen t_item.1 - pHi

/-- Linear end position (exclusive) of occurrence `ω` on path `ω.1`. -/
noncomputable def PatternBlueprint.occHi (bp : PatternBlueprint K0 C_nat I L) (ω : BpOcc bp) : ℕ :=
  let t_item := (bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2
  let pLo := pieceLo bp.pieceLen ω.2.2.1
  let pHi := pieceLo bp.pieceLen (ω.2.2.1 + 1)
  bp.travOffset ω.1 ω.2.1.1 + if t_item.2 then pHi else bp.chainLen t_item.1 - pLo

lemma PatternBlueprint.occ_bounds (bp : PatternBlueprint K0 C_nat I L)
    (ht : 1 ≤ bp.pieceLen) (ω : BpOcc bp) :
    bp.occLo ω ≤ bp.occHi ω ∧
    bp.occHi ω ≤ bp.pathLen ω.1 ∧
    bp.occHi ω - bp.occLo ω = bp.pieceLenNat ω.piece := by
  let t_item := (bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2
  have hmono := pieceLo_mono (by linarith : 0 ≤ bp.pieceLen) (Nat.le_add_right ω.2.2.1 1)
  have hle_c := bp.pieceLo_succ_le_chainLen (by linarith) t_item.1 ω.2.2.1 ω.2.2.2
  have htrav_le : bp.travOffset ω.1 ω.2.1.1 + bp.chainLen t_item.1 ≤ bp.pathLen ω.1 := by
    have h1 : bp.travOffset ω.1 ω.2.1.1 + bp.chainLen t_item.1 =
        (((bp.traversals ω.1).take (ω.2.1.1 + 1)).map (fun t => bp.chainLen t.1)).sum := by
      unfold PatternBlueprint.travOffset
      rw [List.take_add_one, List.getElem?_eq_getElem ω.2.1.2, Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [h1]
    unfold PatternBlueprint.pathLen
    have hsp := List.take_append_drop (ω.2.1.1 + 1) (bp.traversals ω.1)
    conv_rhs => rw [← hsp]
    rw [List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  unfold PatternBlueprint.occLo PatternBlueprint.occHi PatternBlueprint.pieceLenNat BpOcc.piece
  dsimp only [t_item] at hle_c htrav_le ⊢
  cases ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Facet correspondence between linear positions `pos ∈ [occLo ω, occHi ω)` and
    chain edge indices `p ∈ [pieceLo t k, pieceLo t (k+1))`. -/
lemma PatternBlueprint.occ_facet_spec (bp : PatternBlueprint K0 C_nat I L)
    (ht : 1 ≤ bp.pieceLen) (ω : BpOcc bp) (pos : ℕ)
    (hlo : bp.occLo ω ≤ pos) (hhi : pos < bp.occHi ω) :
    let hpos : pos < bp.pathLen ω.1 := lt_of_lt_of_le hhi (bp.occ_bounds ht ω).2.1
    let ξ : BpFacet bp := ⟨ω.1, ⟨pos, hpos⟩⟩
    let t_item := (bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2
    (bp.facetEquiv ξ).2.1 = ω.2.1 ∧
    (bp.facetEdge ξ).1 = t_item.1 ∧
    pieceLo bp.pieceLen ω.2.2.1 ≤ (bp.facetEdge ξ).2.1 ∧
    (bp.facetEdge ξ).2.1 < pieceLo bp.pieceLen (ω.2.2.1 + 1) ∧
    (bp.facetEdge ξ).2.1 =
      if t_item.2 then pos - bp.travOffset ω.1 ω.2.1.1
      else bp.chainLen t_item.1 - 1 - (pos - bp.travOffset ω.1 ω.2.1.1) := by
  let t_item := (bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2
  have hmono := pieceLo_mono (by linarith : 0 ≤ bp.pieceLen) (Nat.le_add_right ω.2.2.1 1)
  have hle_c := bp.pieceLo_succ_le_chainLen (by linarith) t_item.1 ω.2.2.1 ω.2.2.2
  have hpos : pos < bp.pathLen ω.1 := lt_of_lt_of_le hhi (bp.occ_bounds ht ω).2.1
  have hlo' := hlo
  have hhi' := hhi
  unfold PatternBlueprint.occLo at hlo'
  unfold PatternBlueprint.occHi at hhi'
  dsimp only [t_item] at hlo' hhi' hle_c ⊢
  have hoff_lt : pos - bp.travOffset ω.1 ω.2.1.1 < bp.chainLen t_item.1 := by
    dsimp only [t_item]
    cases hd : ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
      simp only [hd, Bool.false_eq_true, ite_false, ite_true] at hlo' hhi' <;> omega
  have hge_off : bp.travOffset ω.1 ω.2.1.1 ≤ pos := by
    cases hd : ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
      simp only [hd, Bool.false_eq_true, ite_false, ite_true] at hlo' <;> omega
  let τ : BpTravFacet bp := ⟨ω.1, ω.2.1, ⟨pos - bp.travOffset ω.1 ω.2.1.1, hoff_lt⟩⟩
  have hfeq : bp.facetEquiv ⟨ω.1, ⟨pos, hpos⟩⟩ = τ := by
    have hinv := bp.facetEquiv.apply_symm_apply τ
    have hsym : bp.facetEquiv.symm τ = ⟨ω.1, ⟨pos, hpos⟩⟩ :=
      bpFacet_ext rfl (by change bp.travOffset ω.1 ω.2.1.1 + (pos - bp.travOffset ω.1 ω.2.1.1) = pos; omega)
    rw [← hsym, hinv]
  have h21 : (bp.facetEquiv ⟨ω.1, ⟨pos, hpos⟩⟩).2.1 = ω.2.1 := by
    have hpair := Sigma.mk.inj_iff.mp hfeq
    have h2 : (bp.facetEquiv ⟨ω.1, ⟨pos, hpos⟩⟩).2 = τ.2 := eq_of_heq hpair.2
    exact congrArg Sigma.fst h2
  have hEdgeEq : bp.facetEdge ⟨ω.1, ⟨pos, hpos⟩⟩ =
      if ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 then
        ⟨t_item.1, ⟨pos - bp.travOffset ω.1 ω.2.1.1, hoff_lt⟩⟩
      else
        ⟨t_item.1, ⟨bp.chainLen t_item.1 - 1 - (pos - bp.travOffset ω.1 ω.2.1.1), by omega⟩⟩ := by
    unfold PatternBlueprint.facetEdge PatternBlueprint.travFacetEdge
    rw [hfeq]
  have hEdge1 : (bp.facetEdge ⟨ω.1, ⟨pos, hpos⟩⟩).1 = t_item.1 := by
    rw [hEdgeEq]; cases ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;> rfl
  have hEdge2 : (bp.facetEdge ⟨ω.1, ⟨pos, hpos⟩⟩).2.1 =
      if t_item.2 then pos - bp.travOffset ω.1 ω.2.1.1
      else bp.chainLen t_item.1 - 1 - (pos - bp.travOffset ω.1 ω.2.1.1) := by
    dsimp only [t_item]
    cases hd : ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
      simp only [hd, Bool.false_eq_true, ite_false, ite_true] at hEdgeEq ⊢ <;>
      rw [hEdgeEq]
  refine ⟨h21, hEdge1, ?_, ?_, hEdge2⟩
  · rw [hEdge2]; dsimp only [t_item]
    cases hd : ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
      simp only [hd, Bool.false_eq_true, ite_false, ite_true] at hlo' hhi' ⊢ <;> omega
  · rw [hEdge2]; dsimp only [t_item]
    cases hd : ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
      simp only [hd, Bool.false_eq_true, ite_false, ite_true] at hlo' hhi' ⊢ <;> omega

/-- Converse facet correspondence: from chain index `p ∈ [pieceLo t k, pieceLo t (k+1))`
    to linear position `pos ∈ [occLo ω, occHi ω)`. -/
noncomputable def PatternBlueprint.occPosOfChain (bp : PatternBlueprint K0 C_nat I L)
    (ω : BpOcc bp) (p : ℕ) : ℕ :=
  let t_item := (bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2
  bp.travOffset ω.1 ω.2.1.1 + if t_item.2 then p else bp.chainLen t_item.1 - 1 - p

lemma PatternBlueprint.occPosOfChain_spec (bp : PatternBlueprint K0 C_nat I L)
    (ht : 1 ≤ bp.pieceLen) (ω : BpOcc bp) (p : ℕ)
    (hplo : pieceLo bp.pieceLen ω.2.2.1 ≤ p) (hphi : p < pieceLo bp.pieceLen (ω.2.2.1 + 1)) :
    let pos := bp.occPosOfChain ω p
    bp.occLo ω ≤ pos ∧ pos < bp.occHi ω ∧
    (bp.facetEdge ⟨ω.1, ⟨pos, lt_of_lt_of_le (by
      have hle_c := bp.pieceLo_succ_le_chainLen (by linarith)
        ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).1 ω.2.2.1 ω.2.2.2
      dsimp only [pos]
      unfold PatternBlueprint.occPosOfChain PatternBlueprint.occHi
      dsimp only
      cases ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega) (bp.occ_bounds ht ω).2.1⟩⟩).2.1 = p := by
  let t_item := (bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2
  have hle_c := bp.pieceLo_succ_le_chainLen (by linarith) t_item.1 ω.2.2.1 ω.2.2.2
  dsimp only [t_item] at hle_c
  have hlo : bp.occLo ω ≤ bp.occPosOfChain ω p := by
    unfold PatternBlueprint.occLo PatternBlueprint.occPosOfChain
    dsimp only
    cases ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hhi : bp.occPosOfChain ω p < bp.occHi ω := by
    unfold PatternBlueprint.occHi PatternBlueprint.occPosOfChain
    dsimp only
    cases ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  refine ⟨hlo, hhi, ?_⟩
  have hfs := bp.occ_facet_spec ht ω (bp.occPosOfChain ω p) hlo hhi
  rw [hfs.2.2.2.2]
  unfold PatternBlueprint.occPosOfChain
  dsimp only
  cases ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Distinct occurrences on the same path have disjoint linear facet intervals. -/
lemma PatternBlueprint.occ_disjoint (bp : PatternBlueprint K0 C_nat I L)
    (ht : 1 ≤ bp.pieceLen) {ω₁ ω₂ : BpOcc bp} (hne : ω₁ ≠ ω₂) (hf : ω₁.1 = ω₂.1) :
    Disjoint (Finset.Ico (bp.occLo ω₁) (bp.occHi ω₁))
             (Finset.Ico (bp.occLo ω₂) (bp.occHi ω₂)) := by
  rw [Finset.disjoint_left]
  intro pos h1 h2
  rw [Finset.mem_Ico] at h1 h2
  have hs1 := bp.occ_facet_spec ht ω₁ pos h1.1 h1.2
  have hs2 := bp.occ_facet_spec ht ω₂ pos h2.1 h2.2
  rcases ω₁ with ⟨f1, idx1, k1⟩
  rcases ω₂ with ⟨f2, idx2, k2⟩
  dsimp only at hf hs1 hs2
  subst hf
  have hidx : idx1 = idx2 := hs1.1.symm.trans hs2.1
  subst hidx
  have hp_eq : (bp.facetEdge ⟨f1, ⟨pos, lt_of_lt_of_le h1.2 (bp.occ_bounds ht ⟨f1, idx1, k1⟩).2.1⟩⟩).2.1 =
      (bp.facetEdge ⟨f1, ⟨pos, lt_of_lt_of_le h2.2 (bp.occ_bounds ht ⟨f1, idx1, k2⟩).2.1⟩⟩).2.1 := rfl
  have hk_eq : k1 = k2 := by
    apply Fin.ext
    by_contra hkne
    rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
    · have hle : pieceLo bp.pieceLen (k1.1 + 1) ≤ pieceLo bp.pieceLen k2.1 :=
        pieceLo_mono (by linarith) hlt
      omega
    · have hle : pieceLo bp.pieceLen (k2.1 + 1) ≤ pieceLo bp.pieceLen k1.1 :=
        pieceLo_mono (by linarith) hgt
      omega
  subst hk_eq
  exact hne rfl

/-- The number of occurrences of piece `β` equals `bp.chainMult β.1`. -/
lemma PatternBlueprint.card_occ_of_piece (bp : PatternBlueprint K0 C_nat I L) (β : BpPiece bp) :
    (Finset.univ.filter (fun ω : BpOcc bp => ω.piece = β)).card = bp.chainMult β.1 := by
  unfold PatternBlueprint.chainMult
  have hpart : (Finset.univ.filter (fun ω : BpOcc bp => ω.piece = β)).card =
      ∑ f : Fin bp.k, (Finset.univ.filter (fun ω : BpOcc bp => ω.piece = β ∧ ω.1 = f)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ω; simp
    · intro f₁ _ f₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro ω h1 h2; simp at h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  let S := Finset.univ.filter (fun idx : Fin (bp.traversals f).length =>
    ((bp.traversals f)[idx.1]'idx.2).1 = β.1)
  have hS_eq : S.card = ((bp.traversals f).filter (fun t => decide (t.1 = β.1))).length := by
    have hmap : ∀ (l : List (Fin bp.numChains × Bool)),
        (Finset.univ.filter (fun idx : Fin l.length => (l[idx.1]'idx.2).1 = β.1)).card =
        (l.filter (fun t => decide (t.1 = β.1))).length := by
      intro l
      have h1 : (l.filter (fun t => decide (t.1 = β.1))).length =
          ((l.map Prod.fst).filter (fun c => decide (c = β.1))).length := by
        rw [List.filter_map, List.length_map]; rfl
      rw [h1, ← count_filter_eq_card_fin (l.map Prod.fst) β.1]
      refine Finset.card_bij (fun idx _ => ⟨idx.1, by simp [idx.2]⟩) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_map] at hidx ⊢
        exact hidx
      · intro a _ b _ h
        exact Fin.ext (congrArg (fun x : Fin (l.map Prod.fst).length => x.1) h)
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_map] at hb
        exact ⟨⟨b.1, by have := b.2; simp at this; exact this⟩,
          by simp [hb], Fin.ext rfl⟩
    exact hmap (bp.traversals f)
  rw [← hS_eq]
  refine Finset.card_bij (fun ω hω => by
      have hf : ω.1 = f := (Finset.mem_filter.mp hω).2.2
      exact ⟨ω.2.1.1, hf ▸ ω.2.1.2⟩) ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hω ⊢
    rcases ω with ⟨f', idx', k'⟩
    dsimp only at hω ⊢
    rcases hω with ⟨hpiece, rfl⟩
    exact congrArg Sigma.fst hpiece
  · intro ω₁ h₁ ω₂ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases ω₁ with ⟨f₁, idx₁, k₁⟩; rcases ω₂ with ⟨f₂, idx₂, k₂⟩
    dsimp only at h₁ h₂ heq
    rcases h₁ with ⟨hp1, hf1⟩; rcases h₂ with ⟨hp2, hf2⟩
    subst f₁; subst f₂
    have hidx : idx₁ = idx₂ := Fin.ext (congrArg Fin.val heq)
    subst hidx
    have hk : k₁ = k₂ := by
      have h12 : (⟨((bp.traversals f)[idx₁.1]'idx₁.2).1, k₁⟩ : BpPiece bp) =
          ⟨((bp.traversals f)[idx₁.1]'idx₁.2).1, k₂⟩ := hp1.trans hp2.symm
      exact eq_of_heq (Sigma.mk.inj h12).2
    subst hk; rfl
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hidx
    let ω₀ : BpOcc bp := ⟨f, idx, ⟨β.2.1, hidx.symm ▸ β.2.2⟩⟩
    have hω₀ : ω₀ ∈ Finset.univ.filter (fun ω : BpOcc bp => ω.piece = β ∧ ω.1 = f) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, rfl⟩
      rcases β with ⟨cβ, kβ⟩
      dsimp only [ω₀, BpOcc.piece] at hidx ⊢
      subst hidx
      rfl
    exact ⟨ω₀, hω₀, Fin.ext rfl⟩

lemma PatternBlueprint.card_piece_le_card_occ {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε) :
    Fintype.card (BpPiece bp) ≤ Fintype.card (BpOcc bp) := by
  have hsurj : Function.Surjective (BpOcc.piece (bp := bp)) := by
    intro β
    have hpos : 0 < (Finset.univ.filter (fun ω : BpOcc bp => ω.piece = β)).card := by
      rw [bp.card_occ_of_piece β]; exact hv.chainMult_pos β.1
    obtain ⟨ω, hω⟩ := Finset.card_pos.mp hpos
    exact ⟨ω, (Finset.mem_filter.mp hω).2⟩
  exact Fintype.card_le_of_surjective _ hsurj

/-- Total number of occurrences is bounded by `2 * C * L / t` when `t ≥ 8`. -/
lemma PatternBlueprint.card_occ_le {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε) (ht : 8 ≤ bp.pieceLen) :
    (Fintype.card (BpOcc bp) : ℝ) ≤ 2 * C * (L : ℝ) / bp.pieceLen := by
  have hsum_le : ∑ ω : BpOcc bp, bp.pieceLenNat ω.piece ≤ bp.totalLen := by
    let facOf : BpOcc bp → Finset (BpFacet bp) := fun ω =>
      (Finset.Ico (bp.occLo ω) (bp.occHi ω)).attach.image (fun x =>
        ⟨ω.1, ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 (bp.occ_bounds (by linarith) ω).2.1⟩⟩)
    have hcard_fac : ∀ ω : BpOcc bp, (facOf ω).card = bp.pieceLenNat ω.piece := by
      intro ω
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Ico]
        exact (bp.occ_bounds (by linarith) ω).2.2
      · intro a b h
        exact Subtype.ext (congrArg (fun ξ : BpFacet bp => ξ.2.1) h)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (BpOcc bp)) facOf := by
      intro ω₁ _ ω₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ξ h1 h2
      obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x2, _, hx2⟩ := Finset.mem_image.mp h2
      have hf : ω₂.1 = ω₁.1 := congrArg (fun z : BpFacet bp => z.1) hx2
      have hpos : x2.1 = x1.1 := congrArg (fun z : BpFacet bp => z.2.1) hx2
      exact Finset.disjoint_left.mp (bp.occ_disjoint (by linarith) hne hf.symm) x1.2 (hpos ▸ x2.2)
    calc ∑ ω : BpOcc bp, bp.pieceLenNat ω.piece
        = ∑ ω : BpOcc bp, (facOf ω).card := Finset.sum_congr rfl (fun ω _ => (hcard_fac ω).symm)
      _ = (Finset.univ.biUnion facOf).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (BpFacet bp)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = bp.totalLen := by
          rw [Finset.card_univ, Fintype.card_sigma]
          simp [PatternBlueprint.totalLen]
  have hreal : (Fintype.card (BpOcc bp) : ℝ) * (bp.pieceLen / 2) ≤ C * (L : ℝ) := by
    calc (Fintype.card (BpOcc bp) : ℝ) * (bp.pieceLen / 2)
        = ∑ _ω : BpOcc bp, (bp.pieceLen / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ ω : BpOcc bp, (bp.pieceLenNat ω.piece : ℝ) := by
          refine Finset.sum_le_sum (fun ω _ => ?_)
          have hb := (bp.pieceLenNat_bounds (by linarith) ω.piece).1
          linarith
      _ = ((∑ ω : BpOcc bp, bp.pieceLenNat ω.piece : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (bp.totalLen : ℝ) := by exact_mod_cast hsum_le
      _ ≤ C * (L : ℝ) := hv.totalLen_le
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Total facet count `H` is covered by occurrences plus at most `T0` end fragments. -/
lemma PatternBlueprint.totalLen_le_occ_sum
    (bp : PatternBlueprint K0 C_nat I L) (ht : 1 ≤ bp.pieceLen) :
    (bp.totalLen : ℝ) ≤
      (bp.pieceLen + 1) * (Fintype.card (BpOcc bp) : ℝ) +
      (T0Const K0 C_nat : ℝ) * (bp.pieceLen + 1) := by
  have htrav : ∀ (f : Fin bp.k) (idx : Fin (bp.traversals f).length),
      let ci := ((bp.traversals f)[idx.1]'idx.2).1
      (bp.chainLen ci : ℝ) ≤
        ((bp.numPieces ci : ℝ) + 1) * (bp.pieceLen + 1) := by
    intro f idx
    let ci := ((bp.traversals f)[idx.1]'idx.2).1
    have hhi : (bp.chainLen ci : ℝ) < ((bp.numPieces ci : ℝ) + 1) * bp.pieceLen := by
      have := Nat.lt_floor_add_one ((bp.chainLen ci : ℝ) / bp.pieceLen)
      exact (div_lt_iff₀ (by linarith)).mp this
    have hnn : (0 : ℝ) ≤ (bp.numPieces ci : ℝ) + 1 := by positivity
    nlinarith
  have hsum_trav : (bp.totalLen : ℝ) ≤
      ∑ f : Fin bp.k, ∑ idx : Fin (bp.traversals f).length,
        (((bp.numPieces ((bp.traversals f)[idx.1]'idx.2).1 : ℝ) + 1) * (bp.pieceLen + 1)) := by
    have htot : (bp.totalLen : ℝ) =
        ∑ f : Fin bp.k, ∑ idx : Fin (bp.traversals f).length,
          (bp.chainLen ((bp.traversals f)[idx.1]'idx.2).1 : ℝ) := by
      have hnat_tot : bp.totalLen =
          ∑ f : Fin bp.k, ∑ idx : Fin (bp.traversals f).length,
            bp.chainLen ((bp.traversals f)[idx.1]'idx.2).1 := by
        unfold PatternBlueprint.totalLen PatternBlueprint.pathLen
        refine Finset.sum_congr rfl (fun f _ => ?_)
        symm
        rw [Fin.sum_univ_def]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      have hr : (bp.totalLen : ℝ) = ((∑ f : Fin bp.k, ∑ idx : Fin (bp.traversals f).length,
          bp.chainLen ((bp.traversals f)[idx.1]'idx.2).1 : ℕ) : ℝ) := by exact_mod_cast hnat_tot
      rw [hr]
      push_cast
      rfl
    rw [htot]
    exact Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun idx _ => htrav f idx))
  have hcard_occ : (Fintype.card (BpOcc bp) : ℝ) =
      ∑ f : Fin bp.k, ∑ idx : Fin (bp.traversals f).length,
        (bp.numPieces ((bp.traversals f)[idx.1]'idx.2).1 : ℝ) := by
    have hnat : Fintype.card (BpOcc bp) =
        ∑ f : Fin bp.k, ∑ idx : Fin (bp.traversals f).length,
          bp.numPieces ((bp.traversals f)[idx.1]'idx.2).1 := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
    exact_mod_cast hnat
  have hcard_tr : (∑ f : Fin bp.k, ∑ _idx : Fin (bp.traversals f).length, (1 : ℝ)) ≤
      (T0Const K0 C_nat : ℝ) := by
    have hnat : ∑ f : Fin bp.k, (bp.traversals f).length ≤ T0Const K0 C_nat := bp.htrav_tot
    have hreal : ((∑ f : Fin bp.k, (bp.traversals f).length : ℕ) : ℝ) ≤ (T0Const K0 C_nat : ℝ) := by
      exact_mod_cast hnat
    simpa [Finset.sum_const] using hreal
  calc (bp.totalLen : ℝ)
      ≤ ∑ f : Fin bp.k, ∑ idx : Fin (bp.traversals f).length,
          (((bp.numPieces ((bp.traversals f)[idx.1]'idx.2).1 : ℝ) + 1) * (bp.pieceLen + 1)) := hsum_trav
    _ = (bp.pieceLen + 1) * (Fintype.card (BpOcc bp) : ℝ) +
        (∑ f : Fin bp.k, ∑ _idx : Fin (bp.traversals f).length, (1 : ℝ)) * (bp.pieceLen + 1) := by
        have hstep1 : ∀ f : Fin bp.k,
            ∑ idx : Fin (bp.traversals f).length,
              (((bp.numPieces ((bp.traversals f)[idx.1]'idx.2).1 : ℝ) + 1) * (bp.pieceLen + 1)) =
            (∑ idx : Fin (bp.traversals f).length,
              (bp.numPieces ((bp.traversals f)[idx.1]'idx.2).1 : ℝ)) * (bp.pieceLen + 1) +
            (∑ _idx : Fin (bp.traversals f).length, (1 : ℝ)) * (bp.pieceLen + 1) := by
          intro f
          simp only [add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_mul]
        simp_rw [hstep1]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hcard_occ]
        ring
    _ ≤ (bp.pieceLen + 1) * (Fintype.card (BpOcc bp) : ℝ) +
        (T0Const K0 C_nat : ℝ) * (bp.pieceLen + 1) := by
        have := mul_le_mul_of_nonneg_right hcard_tr (by linarith : 0 ≤ bp.pieceLen + 1)
        linarith

end PiecesAndOccurrences

section OverlapAndJoins

variable {K0 C_nat I L : ℕ}

/-- Target grid piece index `k'` of Lemma `lem:align`. -/
def alignedPieceIdx (sameSign : Bool) (k1 : ℤ) (k : ℕ) : ℤ :=
  if sameSign then (k : ℤ) + k1 else k1 - (k : ℤ) - 1

/-- Overlap lemma (`lem:align`): a comparison map whose shift is within `t / Q` of `k1 * t`
    sends at least `(1 - κ) * t` consecutive edge indices of piece `k` into grid interval `k'`. -/
lemma align_overlap {t : ℝ} {Q : ℕ} (ht : 8 ≤ t) (hQ : 4 ≤ Q)
    (sameSign : Bool) (d k1 : ℤ)
    (happrox : |(d : ℝ) - (k1 : ℝ) * t| ≤ t / (Q : ℝ)) (k : ℕ) :
    let κ := 1 / (Q : ℝ) + 2 / t
    let k' := alignedPieceIdx sameSign k1 k
    ∃ pLo pHi : ℕ,
      pieceLo t k ≤ pLo ∧ pLo ≤ pHi ∧ pHi ≤ pieceLo t (k + 1) ∧
      (1 - κ) * t ≤ ((pHi - pLo : ℕ) : ℝ) ∧
      ∀ p : ℕ, pLo ≤ p → p < pHi →
        (k' : ℝ) * t ≤ (compMap sameSign d p : ℝ) + 1 / 2 ∧
        (compMap sameSign d p : ℝ) + 1 / 2 < ((k' + 1 : ℤ) : ℝ) * t := by
  let δ' : ℝ := if sameSign then -((d : ℝ) - (k1 : ℝ) * t) else (d : ℝ) - (k1 : ℝ) * t
  have hδ' : |δ'| ≤ t / (Q : ℝ) := by
    dsimp only [δ']
    cases sameSign
    · simp only [Bool.false_eq_true, ite_false]; exact happrox
    · simp only [ite_true, abs_neg]; exact happrox
  let A : ℝ := max ((k : ℝ) * t) ((k : ℝ) * t + δ')
  let B : ℝ := min (((k + 1 : ℕ) : ℝ) * t) (((k + 1 : ℕ) : ℝ) * t + δ')
  have hA_nn : 0 ≤ A := le_trans (mul_nonneg (Nat.cast_nonneg k) (by linarith)) (le_max_left _ _)
  have hBA : B - A = t - |δ'| := by
    dsimp only [A, B]
    push_cast
    by_cases h : 0 ≤ δ'
    · rw [abs_of_nonneg h, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · push Not at h
      rw [abs_of_neg h, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  have hQ_real : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hdiv_le : t / (Q : ℝ) ≤ t / 4 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hQ_real
  have hBA_ge : t - t / (Q : ℝ) ≤ B - A := by linarith
  have hfl_nn : (0 : ℤ) ≤ Int.floor (A - 1 / 2) + 1 := by
    have hge : (-1 : ℤ) ≤ Int.floor (A - 1 / 2) := Int.le_floor.mpr (by norm_num; linarith)
    omega
  let pLo : ℕ := (Int.floor (A - 1 / 2) + 1).toNat
  let pHi : ℕ := Nat.ceil (B - 1 / 2)
  have hpLo_int : (pLo : ℤ) = Int.floor (A - 1 / 2) + 1 := Int.toNat_of_nonneg hfl_nn
  have hpLo_real : (pLo : ℝ) = (Int.floor (A - 1 / 2) : ℝ) + 1 := by
    have : ((pLo : ℤ) : ℝ) = ((Int.floor (A - 1 / 2) + 1 : ℤ) : ℝ) := congrArg Int.cast hpLo_int
    push_cast at this; exact this
  have hpLo_le : (pLo : ℝ) ≤ A + 1 / 2 := by
    have := Int.floor_le (A - 1 / 2); linarith
  have hpHi_ge : B - 1 / 2 ≤ (pHi : ℝ) := Nat.le_ceil _
  have hpLo_le_pHi : pLo ≤ pHi := by
    have hreal : (pLo : ℝ) ≤ (pHi : ℝ) := by linarith
    exact_mod_cast hreal
  have hpLo_ge_piece : pieceLo t k ≤ pLo := by
    rw [pieceLo_le_iff]
    have hlt : A - 1 / 2 < (Int.floor (A - 1 / 2) : ℝ) + 1 := Int.lt_floor_add_one _
    have hA_ge : (k : ℝ) * t ≤ A := le_max_left _ _
    linarith
  have hpHi_le_piece : pHi ≤ pieceLo t (k + 1) := by
    unfold pieceLo
    apply Nat.ceil_mono
    have hB_le : B ≤ ((k + 1 : ℕ) : ℝ) * t := min_le_left _ _
    linarith
  have hlen_ge : (1 - (1 / (Q : ℝ) + 2 / t)) * t ≤ ((pHi - pLo : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpLo_le_pHi]
    have hkap_eq : (1 - (1 / (Q : ℝ) + 2 / t)) * t = t - t / (Q : ℝ) - 2 := by
      have htne : t ≠ 0 := by linarith
      have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos
      field_simp
      ring
    linarith
  refine ⟨pLo, pHi, hpLo_ge_piece, hpLo_le_pHi, hpHi_le_piece, hlen_ge, fun p hp1 hp2 => ?_⟩
  have hA_lt : A < (p : ℝ) + 1 / 2 := by
    have hp1' : (Int.floor (A - 1 / 2) : ℤ) < (p : ℤ) := by
      have : (pLo : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp1
      omega
    have := Int.floor_lt.mp hp1'
    push_cast at this
    linarith
  have hB_gt : (p : ℝ) + 1 / 2 < B := by
    have hnot : ¬ (B - 1 / 2 ≤ (p : ℝ)) := by
      intro hle
      have : pHi ≤ p := Nat.ceil_le.mpr hle
      omega
    linarith
  have hA2 : (k : ℝ) * t + δ' < (p : ℝ) + 1 / 2 := lt_of_le_of_lt (le_max_right _ _) hA_lt
  have hB2 : (p : ℝ) + 1 / 2 < ((k + 1 : ℕ) : ℝ) * t + δ' := lt_of_lt_of_le hB_gt (min_le_right _ _)
  rw [compMap_half_int]
  unfold alignedPieceIdx
  cases sameSign
  · dsimp only [δ'] at hA2 hB2
    simp only [Bool.false_eq_true, ite_false] at hA2 hB2 ⊢
    push_cast at hB2 ⊢
    constructor <;> linarith
  · dsimp only [δ'] at hA2 hB2
    simp only [ite_true] at hA2 hB2 ⊢
    push_cast at hB2 ⊢
    constructor <;> linarith

/-- Elementary segment `seg` pairs `(f1, pos1)` with `(f2, pos2)` in direction `side`
    (`false` = side 1 → side 2, `true` = side 2 → side 1). -/
def segPairsPos {k : ℕ} (seg : IntervalPair k) (side : Bool)
    (f1 : Fin k) (pos1 : ℕ) (f2 : Fin k) (pos2 : ℕ) : Prop :=
  if side then
    ∃ t : ℕ, t < seg.len ∧ f2 = seg.p1 ∧ pos2 = seg.a1 + t ∧
      f1 = seg.p2 ∧ pos1 = seg.a2 + (seg.len - 1 - t)
  else
    ∃ t : ℕ, t < seg.len ∧ f1 = seg.p1 ∧ pos1 = seg.a1 + t ∧
      f2 = seg.p2 ∧ pos2 = seg.a2 + (seg.len - 1 - t)

lemma segPairsPos_symm {k : ℕ} (seg : IntervalPair k) (side : Bool)
    (f1 : Fin k) (pos1 : ℕ) (f2 : Fin k) (pos2 : ℕ) :
    segPairsPos seg side f1 pos1 f2 pos2 ↔ segPairsPos seg (!side) f2 pos2 f1 pos1 := by
  unfold segPairsPos
  cases side <;> simp [and_left_comm]

lemma segPairsPos_contains {k : ℕ} (seg : IntervalPair k) (side : Bool)
    (f1 : Fin k) (pos1 : ℕ) (f2 : Fin k) (pos2 : ℕ)
    (h : segPairsPos seg side f1 pos1 f2 pos2) :
    seg.contains side f1 pos1 ∧ seg.contains (!side) f2 pos2 := by
  unfold segPairsPos at h
  cases side
  · simp only [Bool.false_eq_true, ite_false] at h
    rcases h with ⟨t, ht, rfl, rfl, rfl, rfl⟩
    simp only [IntervalPair.contains, Bool.false_eq_true, Bool.not_false, ite_false, ite_true, true_and]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · simp only [ite_true] at h
    rcases h with ⟨t, ht, rfl, rfl, rfl, rfl⟩
    simp only [IntervalPair.contains, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, true_and]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

lemma segPairsPos_unique {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    {seg₁ seg₂ : IntervalPair bp.k} (h1 : seg₁ ∈ elemPairs bp) (h2 : seg₂ ∈ elemPairs bp)
    {s₁ s₂ : Bool} {f : Fin bp.k} {pos : ℕ} {g₁ g₂ : Fin bp.k} {p₁ p₂ : ℕ}
    (hp1 : segPairsPos seg₁ s₁ f pos g₁ p₁) (hp2 : segPairsPos seg₂ s₂ f pos g₂ p₂) :
    g₁ = g₂ ∧ p₁ = p₂ := by
  have hsp := (elemPairs_spec bp hv).1
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h2
  have hc1 := (segPairsPos_contains _ s₁ f pos g₁ p₁ hp1).1
  have hc2 := (segPairsPos_contains _ s₂ f pos g₂ p₂ hp2).1
  have heq : ((⟨i₁, hi₁⟩ : Fin (elemPairs bp).length), s₁) = (⟨i₂, hi₂⟩, s₂) := by
    by_contra hne
    exact hsp.disjoint_sides ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ s₁ s₂ hne f pos ⟨hc1, hc2⟩
  have hi : i₁ = i₂ := congrArg (fun x => x.1.1) heq
  have hs : s₁ = s₂ := congrArg Prod.snd heq
  subst hi; subst hs
  unfold segPairsPos at hp1 hp2
  cases s₁
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp1 hp2
    rcases hp1 with ⟨t1, ht1, _, h1a, rfl, rfl⟩
    rcases hp2 with ⟨t2, ht2, _, h2a, rfl, rfl⟩
    exact ⟨rfl, by omega⟩
  · simp only [↓reduceIte] at hp1 hp2
    rcases hp1 with ⟨t1, ht1, rfl, rfl, _, h1a⟩
    rcases hp2 with ⟨t2, ht2, rfl, rfl, _, h2a⟩
    exact ⟨rfl, by omega⟩

/-- Two distinct occurrences `ω₁, ω₂` are joined via `(seg, side)` if `seg` pairs at least
    `(1 - κ) * t` consecutive facets of `ω₁` with facets of `ω₂`. -/
def occJoinedVia (bp : PatternBlueprint K0 C_nat I L) (ω₁ ω₂ : BpOcc bp)
    (seg : IntervalPair bp.k) (side : Bool) : Prop :=
  ω₁ ≠ ω₂ ∧ seg ∈ elemPairs bp ∧
  ∃ a b : ℕ,
    bp.occLo ω₁ ≤ a ∧ a ≤ b ∧ b ≤ bp.occHi ω₁ ∧
    (1 - bp.pieceKappa) * bp.pieceLen ≤ ((b - a : ℕ) : ℝ) ∧
    ∀ pos : ℕ, a ≤ pos → pos < b →
      ∃ pos' : ℕ, bp.occLo ω₂ ≤ pos' ∧ pos' < bp.occHi ω₂ ∧
        segPairsPos seg side ω₁.1 pos ω₂.1 pos'

/-- Two occurrences `ω₁, ω₂` are joined. -/
def occJoined (bp : PatternBlueprint K0 C_nat I L) (ω₁ ω₂ : BpOcc bp) : Prop :=
  ∃ seg side, occJoinedVia bp ω₁ ω₂ seg side

lemma occJoined_ne {bp : PatternBlueprint K0 C_nat I L} {ω₁ ω₂ : BpOcc bp}
    (h : occJoined bp ω₁ ω₂) : ω₁ ≠ ω₂ := by
  rcases h with ⟨_, _, hne, _⟩; exact hne

lemma occJoinedVia_symm {bp : PatternBlueprint K0 C_nat I L} {ω₁ ω₂ : BpOcc bp}
    {seg : IntervalPair bp.k} {side : Bool}
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen)
    (h : occJoinedVia bp ω₁ ω₂ seg side) :
    occJoinedVia bp ω₂ ω₁ seg (!side) := by
  rcases h with ⟨hne, hseg, a, b, ha, hab, hb, hlen, hpair⟩
  have hlt : a < b := by
    by_contra hle
    have h0 : b - a = 0 := by omega
    rw [h0, Nat.cast_zero] at hlen
    linarith
  obtain ⟨pa, hpa_lo, hpa_hi, hpa_p⟩ := hpair a le_rfl hlt
  obtain ⟨pb, hpb_lo, hpb_hi, hpb_p⟩ := hpair (b - 1) (by omega) (by omega)
  refine ⟨hne.symm, hseg, pb, pa + 1, hpb_lo, ?_, by omega, ?_, ?_⟩
  · unfold segPairsPos at hpa_p hpb_p
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpa_p hpb_p
    · rcases hpa_p with ⟨ta, hta, _, hae, _, hpae⟩
      rcases hpb_p with ⟨tb, htb, _, hbe, _, hpbe⟩
      omega
    · rcases hpa_p with ⟨ta, hta, _, hpae, _, hae⟩
      rcases hpb_p with ⟨tb, htb, _, hpbe, _, hbe⟩
      omega
  · have hdiff : pa + 1 - pb = b - a := by
      unfold segPairsPos at hpa_p hpb_p
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpa_p hpb_p
      · rcases hpa_p with ⟨ta, hta, _, hae, _, hpae⟩
        rcases hpb_p with ⟨tb, htb, _, hbe, _, hpbe⟩
        omega
      · rcases hpa_p with ⟨ta, hta, _, hpae, _, hae⟩
        rcases hpb_p with ⟨tb, htb, _, hpbe, _, hbe⟩
        omega
    rw [hdiff]; exact hlen
  · intro pos' hlo' hhi'
    refine ⟨a + (pa - pos'), by omega, ?_, ?_⟩
    · unfold segPairsPos at hpa_p hpb_p
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpa_p hpb_p
      · rcases hpa_p with ⟨ta, hta, _, hae, _, hpae⟩
        rcases hpb_p with ⟨tb, htb, _, hbe, _, hpbe⟩
        omega
      · rcases hpa_p with ⟨ta, hta, _, hpae, _, hae⟩
        rcases hpb_p with ⟨tb, htb, _, hpbe, _, hbe⟩
        omega
    · rw [← segPairsPos_symm]
      unfold segPairsPos at hpa_p hpb_p ⊢
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpa_p hpb_p ⊢
      · rcases hpa_p with ⟨ta, hta, hf1, hae, hf2, hpae⟩
        rcases hpb_p with ⟨tb, htb, _, hbe, _, hpbe⟩
        exact ⟨ta + (pa - pos'), by omega, hf1, by omega, hf2, by omega⟩
      · rcases hpa_p with ⟨ta, hta, hf1, hpae, hf2, hae⟩
        rcases hpb_p with ⟨tb, htb, _, hpbe, _, hbe⟩
        exact ⟨tb + (pos' - pb), by omega, hf1, by omega, hf2, by omega⟩

lemma occJoined_symm {bp : PatternBlueprint K0 C_nat I L} {ω₁ ω₂ : BpOcc bp}
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen)
    (h : occJoined bp ω₁ ω₂) : occJoined bp ω₂ ω₁ := by
  rcases h with ⟨seg, side, hv⟩
  exact ⟨seg, !side, occJoinedVia_symm hpos hv⟩

/-- Joins lemma part (a) (`lem:joins(a)`): each occurrence is joined to at most one other. -/
lemma occJoined_unique {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    {ω ω₁ ω₂ : BpOcc bp} (h1 : occJoined bp ω ω₁) (h2 : occJoined bp ω ω₂) :
    ω₁ = ω₂ := by
  obtain ⟨_, ht8, hover, _, _⟩ := bp.pieceLen_large hK0 hQ4
  rcases h1 with ⟨seg₁, s₁, _, hseg₁, a₁, b₁, ha₁, hab₁, hb₁, hlen₁, hp₁⟩
  rcases h2 with ⟨seg₂, s₂, _, hseg₂, a₂, b₂, ha₂, hab₂, hb₂, hlen₂, hp₂⟩
  have hcard_ω : ((bp.occHi ω - bp.occLo ω : ℕ) : ℝ) < bp.pieceLen + 1 := by
    rw [(bp.occ_bounds (by linarith) ω).2.2]
    exact (bp.pieceLenNat_bounds (by linarith) ω.piece).2
  have hmeet : max a₁ a₂ < min b₁ b₂ := by
    by_contra hnot
    have hdisj : Disjoint (Finset.Ico a₁ b₁) (Finset.Ico a₂ b₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2; rw [Finset.mem_Ico] at hx1 hx2; omega
    have hsub : Finset.Ico a₁ b₁ ∪ Finset.Ico a₂ b₂ ⊆ Finset.Ico (bp.occLo ω) (bp.occHi ω) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_Ico] at hx ⊢
      rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hsum : (b₁ - a₁) + (b₂ - a₂) ≤ bp.occHi ω - bp.occLo ω := by
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico, Nat.card_Ico] at this
      exact this
    have hsum_r : ((b₁ - a₁ : ℕ) : ℝ) + ((b₂ - a₂ : ℕ) : ℝ) ≤ ((bp.occHi ω - bp.occLo ω : ℕ) : ℝ) := by
      exact_mod_cast hsum
    linarith
  let pos := max a₁ a₂
  obtain ⟨pos₁, hlo₁, hhi₁, hsp₁⟩ := hp₁ pos (le_max_left _ _) (lt_of_lt_of_le hmeet (min_le_left _ _))
  obtain ⟨pos₂, hlo₂, hhi₂, hsp₂⟩ := hp₂ pos (le_max_right _ _) (lt_of_lt_of_le hmeet (min_le_right _ _))
  obtain ⟨hf_eq, hpos_eq⟩ := segPairsPos_unique bp hv hseg₁ hseg₂ hsp₁ hsp₂
  by_contra hne
  have hdisj := bp.occ_disjoint (by linarith) hne hf_eq
  exact Finset.disjoint_left.mp hdisj
    (Finset.mem_Ico.mpr ⟨hlo₁, hhi₁⟩) (Finset.mem_Ico.mpr ⟨hpos_eq ▸ hlo₂, hpos_eq ▸ hhi₂⟩)

/-- Extract the piece-level constraint data `(sameSign, d, pLo, pHi)` from `occJoined bp ω₁ ω₂`. -/
lemma occJoined_constraint_data {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L)
    (hv : bp.IsValid C ε) (ht : 8 ≤ bp.pieceLen)
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen)
    {ω₁ ω₂ : BpOcc bp} (hj : occJoined bp ω₁ ω₂) :
    ∃ (sameSign : Bool) (d : ℤ) (pLo pHi : ℕ),
      pieceLo bp.pieceLen ω₁.piece.2.1 ≤ pLo ∧
      pLo ≤ pHi ∧
      pHi ≤ pieceLo bp.pieceLen (ω₁.piece.2.1 + 1) ∧
      (1 - bp.pieceKappa) * bp.pieceLen ≤ ((pHi - pLo : ℕ) : ℝ) ∧
      ((ω₁.piece.1 = ω₂.piece.1 ∧ sameSign = true) → d ≠ 0) ∧
      ∀ (p : ℕ), pLo ≤ p → p < pHi →
        (pieceLo bp.pieceLen ω₂.piece.2.1 : ℤ) ≤ compMap sameSign d p ∧
        compMap sameSign d p < (pieceLo bp.pieceLen (ω₂.piece.2.1 + 1) : ℤ) ∧
        ∀ (D : TwoPartDesign) (ℓ : BpEdge bp → SignedLetter D.S),
          bp.IsAdmissible ℓ →
          ∀ (hp1 : p < bp.chainLen ω₁.piece.1)
            (hp2 : (compMap sameSign d p).toNat < bp.chainLen ω₂.piece.1),
            ℓ ⟨ω₂.piece.1, ⟨(compMap sameSign d p).toNat, hp2⟩⟩ =
              if sameSign then ℓ ⟨ω₁.piece.1, ⟨p, hp1⟩⟩
              else invLetter (ℓ ⟨ω₁.piece.1, ⟨p, hp1⟩⟩) := by
  rcases hj with ⟨seg, side, _, hseg, a, b, ha, hab, hb, hlen, hpair⟩
  have hcomp := elemSeg_comparison bp hv seg hseg side
  set sd := segCompData bp seg side
  let t_item := (bp.traversals ω₁.1)[ω₁.2.1.1]'ω₁.2.1.2
  have hmono := pieceLo_mono (by linarith : 0 ≤ bp.pieceLen) (Nat.le_add_right ω₁.2.2.1 1)
  have hle_c := bp.pieceLo_succ_le_chainLen (by linarith) t_item.1 ω₁.2.2.1 ω₁.2.2.2
  dsimp only [t_item] at hle_c
  have hge_off : bp.travOffset ω₁.1 ω₁.2.1.1 ≤ a := by
    unfold PatternBlueprint.occLo at ha; dsimp only at ha; omega
  have hhi_le : b ≤ bp.travOffset ω₁.1 ω₁.2.1.1 + bp.chainLen t_item.1 := by
    unfold PatternBlueprint.occHi at hb; dsimp only [t_item] at hb ⊢
    cases hd : ((bp.traversals ω₁.1)[ω₁.2.1.1]'ω₁.2.1.2).2 <;>
      simp only [hd, Bool.false_eq_true, ite_false, ite_true] at hb <;> omega
  let pLo : ℕ := if t_item.2 then a - bp.travOffset ω₁.1 ω₁.2.1.1
    else bp.chainLen t_item.1 - (b - bp.travOffset ω₁.1 ω₁.2.1.1)
  let pHi : ℕ := if t_item.2 then b - bp.travOffset ω₁.1 ω₁.2.1.1
    else bp.chainLen t_item.1 - (a - bp.travOffset ω₁.1 ω₁.2.1.1)
  have hp_bounds : pieceLo bp.pieceLen ω₁.piece.2.1 ≤ pLo ∧ pLo ≤ pHi ∧
      pHi ≤ pieceLo bp.pieceLen (ω₁.piece.2.1 + 1) ∧ pHi - pLo = b - a := by
    unfold PatternBlueprint.occLo at ha
    unfold PatternBlueprint.occHi at hb
    dsimp only [pLo, pHi, BpOcc.piece, t_item] at ha hb hhi_le ⊢
    cases hd : ((bp.traversals ω₁.1)[ω₁.2.1.1]'ω₁.2.1.2).2 <;>
      simp only [hd, Bool.false_eq_true, ite_false, ite_true] at ha hb ⊢ <;> omega
  have hpos_of_p : ∀ p : ℕ, pLo ≤ p → p < pHi →
      a ≤ bp.occPosOfChain ω₁ p ∧ bp.occPosOfChain ω₁ p < b := by
    intro p hp1 hp2
    unfold PatternBlueprint.occPosOfChain
    dsimp only [pLo, pHi, t_item] at hp1 hp2 hhi_le ⊢
    cases hd : ((bp.traversals ω₁.1)[ω₁.2.1.1]'ω₁.2.1.2).2 <;>
      simp only [hd, Bool.false_eq_true, ite_false, ite_true] at hp1 hp2 ⊢ <;> omega
  have hchains :
      (if side then ((bp.traversals seg.p2)[(bp.facetEquiv ⟨seg.p2, ⟨seg.a2, by
          have := seg.len_pos; have := (elemPairs_spec bp hv).1.in_bounds_2 seg hseg; omega⟩⟩).2.1.1]'
          (bp.facetEquiv ⟨seg.p2, ⟨seg.a2, by
          have := seg.len_pos; have := (elemPairs_spec bp hv).1.in_bounds_2 seg hseg; omega⟩⟩).2.1.2).1
        else ((bp.traversals seg.p1)[(bp.facetEquiv ⟨seg.p1, ⟨seg.a1, by
          have := seg.len_pos; have := (elemPairs_spec bp hv).1.in_bounds_1 seg hseg; omega⟩⟩).2.1.1]'
          (bp.facetEquiv ⟨seg.p1, ⟨seg.a1, by
          have := seg.len_pos; have := (elemPairs_spec bp hv).1.in_bounds_1 seg hseg; omega⟩⟩).2.1.2).1) = ω₁.piece.1 ∧
      (if side then ((bp.traversals seg.p1)[(bp.facetEquiv ⟨seg.p1, ⟨seg.a1, by
          have := seg.len_pos; have := (elemPairs_spec bp hv).1.in_bounds_1 seg hseg; omega⟩⟩).2.1.1]'
          (bp.facetEquiv ⟨seg.p1, ⟨seg.a1, by
          have := seg.len_pos; have := (elemPairs_spec bp hv).1.in_bounds_1 seg hseg; omega⟩⟩).2.1.2).1
        else ((bp.traversals seg.p2)[(bp.facetEquiv ⟨seg.p2, ⟨seg.a2, by
          have := seg.len_pos; have := (elemPairs_spec bp hv).1.in_bounds_2 seg hseg; omega⟩⟩).2.1.1]'
          (bp.facetEquiv ⟨seg.p2, ⟨seg.a2, by
          have := seg.len_pos; have := (elemPairs_spec bp hv).1.in_bounds_2 seg hseg; omega⟩⟩).2.1.2).1) = ω₂.piece.1 := by
    by_cases hlt : a < b
    · obtain ⟨pos', hlo', hhi', hsp⟩ := hpair a le_rfl hlt
      have hs1 := bp.occ_facet_spec (by linarith) ω₁ a ha (lt_of_lt_of_le hlt hb)
      have hs2 := bp.occ_facet_spec (by linarith) ω₂ pos' hlo' hhi'
      unfold segPairsPos at hsp
      cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hsp hcomp ⊢
      · rcases hsp with ⟨t, ht, hf1, ha1, hf2, ha2⟩
        have hc := hcomp.2 t ht
        have hξ1 : (⟨seg.p1, ⟨seg.a1 + t, by
            have := (elemPairs_spec bp hv).1.in_bounds_1 seg hseg; omega⟩⟩ : BpFacet bp) =
            ⟨ω₁.1, ⟨a, lt_of_lt_of_le (lt_of_lt_of_le hlt hb) (bp.occ_bounds (by linarith) ω₁).2.1⟩⟩ :=
          bpFacet_ext hf1.symm ha1.symm
        have hξ2 : (⟨seg.p2, ⟨seg.a2 + (seg.len - 1 - t), by
            have := (elemPairs_spec bp hv).1.in_bounds_2 seg hseg; omega⟩⟩ : BpFacet bp) =
            ⟨ω₂.1, ⟨pos', lt_of_lt_of_le hhi' (bp.occ_bounds (by linarith) ω₂).2.1⟩⟩ :=
          bpFacet_ext hf2.symm ha2.symm
        rw [hξ1, hξ2] at hc
        exact ⟨hc.1.symm.trans hs1.2.1, hc.2.1.symm.trans hs2.2.1⟩
      · rcases hsp with ⟨t, ht, hf2, ha2, hf1, ha1⟩
        have hc := hcomp.2 t ht
        have hξ1 : (⟨seg.p1, ⟨seg.a1 + t, by
            have := (elemPairs_spec bp hv).1.in_bounds_1 seg hseg; omega⟩⟩ : BpFacet bp) =
            ⟨ω₂.1, ⟨pos', lt_of_lt_of_le hhi' (bp.occ_bounds (by linarith) ω₂).2.1⟩⟩ :=
          bpFacet_ext hf2.symm ha2.symm
        have hξ2 : (⟨seg.p2, ⟨seg.a2 + (seg.len - 1 - t), by
            have := (elemPairs_spec bp hv).1.in_bounds_2 seg hseg; omega⟩⟩ : BpFacet bp) =
            ⟨ω₁.1, ⟨a, lt_of_lt_of_le (lt_of_lt_of_le hlt hb) (bp.occ_bounds (by linarith) ω₁).2.1⟩⟩ :=
          bpFacet_ext hf1.symm ha1.symm
        rw [hξ1, hξ2] at hc
        exact ⟨hc.1.symm.trans hs1.2.1, hc.2.1.symm.trans hs2.2.1⟩
    · exfalso
      have h0 : b - a = 0 := by omega
      rw [h0, Nat.cast_zero] at hlen
      linarith
  refine ⟨sd.1, sd.2, pLo, pHi, hp_bounds.1, hp_bounds.2.1, hp_bounds.2.2.1,
    by rw [hp_bounds.2.2.2]; exact hlen, ?_, ?_⟩
  · intro ⟨hce, hss⟩
    exact hcomp.1 ⟨hchains.1.trans (hce.trans hchains.2.symm), hss⟩
  · intro p hp1 hp2
    have ⟨hpos_a, hpos_b⟩ := hpos_of_p p hp1 hp2
    let pos := bp.occPosOfChain ω₁ p
    obtain ⟨pos', hlo', hhi', hsp⟩ := hpair pos hpos_a hpos_b
    have hops := bp.occPosOfChain_spec (by linarith) ω₁ p (le_trans hp_bounds.1 hp1) (lt_of_lt_of_le hp2 hp_bounds.2.2.1)
    have hs1 := bp.occ_facet_spec (by linarith) ω₁ pos hops.1 hops.2.1
    have hs2 := bp.occ_facet_spec (by linarith) ω₂ pos' hlo' hhi'
    unfold segPairsPos at hsp
    have hstep : ∀ (t : ℕ) (ht : t < seg.len)
        (h1eq : (if side then (⟨seg.p2, ⟨seg.a2 + (seg.len - 1 - t), by
          have := (elemPairs_spec bp hv).1.in_bounds_2 seg hseg; omega⟩⟩ : BpFacet bp)
          else ⟨seg.p1, ⟨seg.a1 + t, by
          have := (elemPairs_spec bp hv).1.in_bounds_1 seg hseg; omega⟩⟩) =
          ⟨ω₁.1, ⟨pos, lt_of_lt_of_le hops.2.1 (bp.occ_bounds (by linarith) ω₁).2.1⟩⟩)
        (h2eq : (if side then (⟨seg.p1, ⟨seg.a1 + t, by
          have := (elemPairs_spec bp hv).1.in_bounds_1 seg hseg; omega⟩⟩ : BpFacet bp)
          else ⟨seg.p2, ⟨seg.a2 + (seg.len - 1 - t), by
          have := (elemPairs_spec bp hv).1.in_bounds_2 seg hseg; omega⟩⟩) =
          ⟨ω₂.1, ⟨pos', lt_of_lt_of_le hhi' (bp.occ_bounds (by linarith) ω₂).2.1⟩⟩),
        (pieceLo bp.pieceLen ω₂.piece.2.1 : ℤ) ≤ compMap sd.1 sd.2 p ∧
        compMap sd.1 sd.2 p < (pieceLo bp.pieceLen (ω₂.piece.2.1 + 1) : ℤ) ∧
        ∀ (D : TwoPartDesign) (ℓ : BpEdge bp → SignedLetter D.S),
          bp.IsAdmissible ℓ →
          ∀ (hp1' : p < bp.chainLen ω₁.piece.1)
            (hp2' : (compMap sd.1 sd.2 p).toNat < bp.chainLen ω₂.piece.1),
            ℓ ⟨ω₂.piece.1, ⟨(compMap sd.1 sd.2 p).toNat, hp2'⟩⟩ =
              if sd.1 then ℓ ⟨ω₁.piece.1, ⟨p, hp1'⟩⟩
              else invLetter (ℓ ⟨ω₁.piece.1, ⟨p, hp1'⟩⟩) := by
      intro t ht h1eq h2eq
      have hc := hcomp.2 t ht
      dsimp only at hc
      rw [h1eq, h2eq] at hc
      have hp_eq : (bp.facetEdge ⟨ω₁.1, ⟨pos, lt_of_lt_of_le hops.2.1 (bp.occ_bounds (by linarith) ω₁).2.1⟩⟩).2.1 = p :=
        hops.2.2
      have hcmp : ((bp.facetEdge ⟨ω₂.1, ⟨pos', lt_of_lt_of_le hhi' (bp.occ_bounds (by linarith) ω₂).2.1⟩⟩).2.1 : ℤ) =
          compMap sd.1 sd.2 p := by
        rw [← hp_eq]; exact hc.2.2.1
      refine ⟨by rw [← hcmp]; exact_mod_cast hs2.2.2.1,
              by rw [← hcmp]; exact_mod_cast hs2.2.2.2.1, ?_⟩
      intro D ℓ hadm hp1' hp2'
      have hl := hc.2.2.2 D ℓ hadm
      have he1 : bp.facetEdge ⟨ω₁.1, ⟨pos, lt_of_lt_of_le hops.2.1 (bp.occ_bounds (by linarith) ω₁).2.1⟩⟩ =
          ⟨ω₁.piece.1, ⟨p, hp1'⟩⟩ :=
        bpEdge_ext hs1.2.1 hp_eq
      have he2 : bp.facetEdge ⟨ω₂.1, ⟨pos', lt_of_lt_of_le hhi' (bp.occ_bounds (by linarith) ω₂).2.1⟩⟩ =
          ⟨ω₂.piece.1, ⟨(compMap sd.1 sd.2 p).toNat, hp2'⟩⟩ :=
        bpEdge_ext hs2.2.1 (by dsimp only; rw [← hcmp, Int.toNat_natCast]; rfl)
      rw [he1, he2] at hl
      exact hl
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hsp
    · rcases hsp with ⟨t, ht, hf1, ha1, hf2, ha2⟩
      exact hstep t ht
        (by simp only [Bool.false_eq_true, ite_false]; exact bpFacet_ext hf1.symm ha1.symm)
        (by simp only [Bool.false_eq_true, ite_false]; exact bpFacet_ext hf2.symm ha2.symm)
    · rcases hsp with ⟨t, ht, hf2, ha2, hf1, ha1⟩
      exact hstep t ht
        (by simp only [ite_true]; exact bpFacet_ext hf1.symm ha1.symm)
        (by simp only [ite_true]; exact bpFacet_ext hf2.symm ha2.symm)

/-- Unjoined occurrences of `bp`. -/
noncomputable def unjoinedOccs (bp : PatternBlueprint K0 C_nat I L) : Finset (BpOcc bp) :=
  letI := Classical.decPred (fun ω : BpOcc bp => ∀ ω' : BpOcc bp, ¬ occJoined bp ω ω')
  Finset.univ.filter (fun ω => ∀ ω' : BpOcc bp, ¬ occJoined bp ω ω')

lemma mem_unjoinedOccs {bp : PatternBlueprint K0 C_nat I L} {ω : BpOcc bp} :
    ω ∈ unjoinedOccs bp ↔ ∀ ω' : BpOcc bp, ¬ occJoined bp ω ω' := by
  unfold unjoinedOccs
  simp

/-- Endpoints of all elementary segments (at most `4 * k0` of them). -/
def elemEndpoints (bp : PatternBlueprint K0 C_nat I L) : Finset (Fin bp.k × ℕ) :=
  ((elemPairs bp).flatMap (fun seg =>
    [ (seg.p1, seg.a1), (seg.p1, seg.a1 + seg.len - 1),
      (seg.p2, seg.a2), (seg.p2, seg.a2 + seg.len - 1) ])).toFinset

lemma elemEndpoints_card_le {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε) :
    (elemEndpoints bp).card ≤ 4 * k0Const K0 C_nat I := by
  have h1 := List.toFinset_card_le
    ((elemPairs bp).flatMap (fun seg =>
      [ (seg.p1, seg.a1), (seg.p1, seg.a1 + seg.len - 1),
        (seg.p2, seg.a2), (seg.p2, seg.a2 + seg.len - 1) ]))
  rw [List.length_flatMap] at h1
  have h2 : ((elemPairs bp).map (fun _ : IntervalPair bp.k => 4)).sum = 4 * (elemPairs bp).length := by
    induction (elemPairs bp) with
    | nil => simp
    | cons _ tl _ => simp; omega
  have h3 := (elemPairs_spec bp hv).2.1
  calc (elemEndpoints bp).card
      ≤ ((elemPairs bp).map (fun seg =>
          ([ (seg.p1, seg.a1), (seg.p1, seg.a1 + seg.len - 1),
             (seg.p2, seg.a2), (seg.p2, seg.a2 + seg.len - 1) ]).length)).sum := h1
    _ = 4 * (elemPairs bp).length := by simpa using h2
    _ ≤ 4 * k0Const K0 C_nat I := Nat.mul_le_mul_left 4 h3

private def isExcOcc (bp : PatternBlueprint K0 C_nat I L) (ω : BpOcc bp) : Prop :=
  ∃ ep ∈ elemEndpoints bp, ep.1 = ω.1 ∧
    ∃ pos : ℕ, bp.occLo ω ≤ pos ∧ pos < bp.occHi ω ∧
      |(pos : ℝ) - (ep.2 : ℝ)| ≤ 3 * bp.pieceLen

private lemma excOccs_card_le {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (ht16 : 16 ≤ bp.pieceLen) [DecidablePred (isExcOcc bp)] :
    (Finset.univ.filter (isExcOcc bp)).card ≤ 64 * k0Const K0 C_nat I := by
  let forEpPred : (Fin bp.k × ℕ) → BpOcc bp → Prop := fun ep ω =>
    ep.1 = ω.1 ∧ ∃ pos : ℕ, bp.occLo ω ≤ pos ∧ pos < bp.occHi ω ∧
      |(pos : ℝ) - (ep.2 : ℝ)| ≤ 3 * bp.pieceLen
  let _ : ∀ ep, DecidablePred (forEpPred ep) := fun _ => Classical.decPred _
  let forEp : (Fin bp.k × ℕ) → Finset (BpOcc bp) := fun ep =>
    Finset.univ.filter (forEpPred ep)
  have hsub_exc : Finset.univ.filter (isExcOcc bp) ⊆ (elemEndpoints bp).biUnion forEp := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isExcOcc] at hω
    rcases hω with ⟨ep, hep, hrest⟩
    exact Finset.mem_biUnion.mpr ⟨ep, hep, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩⟩
  have hper_ep : ∀ ep ∈ elemEndpoints bp, (forEp ep).card ≤ 16 := by
    intro ep _
    let M : ℕ := Nat.ceil (4 * bp.pieceLen + 1)
    have hM_ge : 4 * bp.pieceLen + 1 ≤ (M : ℝ) := Nat.le_ceil _
    have hM_lt : (M : ℝ) < 4 * bp.pieceLen + 2 := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 4 * bp.pieceLen + 1)
      linarith
    let win := Finset.Ico (ep.2 - M) (ep.2 + M + 1)
    have hsub_win : (forEp ep).biUnion (fun ω => Finset.Ico (bp.occLo ω) (bp.occHi ω)) ⊆ win := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨ω, hω, hx_ω⟩
      have hω' := (Finset.mem_filter.mp hω).2
      rcases hω' with ⟨_, pos, hplo, hphi, hdist⟩
      rw [Finset.mem_Ico] at hx_ω ⊢
      have hlen_ω : ((bp.occHi ω - bp.occLo ω : ℕ) : ℝ) < bp.pieceLen + 1 := by
        rw [(bp.occ_bounds (by linarith) ω).2.2]
        exact (bp.pieceLenNat_bounds (by linarith) ω.piece).2
      have hxd : |(x : ℝ) - (ep.2 : ℝ)| < (M : ℝ) := by
        rw [abs_le] at hdist
        have hxp : |(x : ℝ) - (pos : ℝ)| < bp.pieceLen + 1 := by
          have h1 : (bp.occLo ω : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ω.1
          have h2 : (x : ℝ) < (bp.occHi ω : ℝ) := by exact_mod_cast hx_ω.2
          have h3 : (bp.occLo ω : ℝ) ≤ (pos : ℝ) := by exact_mod_cast hplo
          have h4 : (pos : ℝ) < (bp.occHi ω : ℝ) := by exact_mod_cast hphi
          have h5 : (bp.occHi ω : ℝ) - (bp.occLo ω : ℝ) < bp.pieceLen + 1 := by
            rw [← Nat.cast_sub (bp.occ_bounds (by linarith) ω).1]; exact hlen_ω
          rw [abs_lt]; constructor <;> linarith
        rw [abs_lt] at hxp ⊢; constructor <;> linarith
      rw [abs_lt] at hxd
      have h1 : ep.2 - M ≤ x := by
        by_cases hle : M ≤ ep.2
        · have : ((ep.2 - M : ℕ) : ℝ) < (x : ℝ) := by rw [Nat.cast_sub hle]; linarith
          have : ep.2 - M < x := by exact_mod_cast this
          omega
        · omega
      have h2 : x < ep.2 + M + 1 := by
        have : (x : ℝ) < ((ep.2 + M : ℕ) : ℝ) := by push_cast; linarith
        have : x < ep.2 + M := by exact_mod_cast this
        omega
      exact ⟨h1, h2⟩
    have hdisj : Set.PairwiseDisjoint (forEp ep : Set (BpOcc bp))
        (fun ω => Finset.Ico (bp.occLo ω) (bp.occHi ω)) := by
      intro ω₁ h1 ω₂ h2 hne
      rw [Finset.mem_coe] at h1 h2
      have hf1 := (Finset.mem_filter.mp h1).2.1
      have hf2 := (Finset.mem_filter.mp h2).2.1
      exact bp.occ_disjoint (by linarith) hne (hf1.symm.trans hf2)
    have hcard_le := Finset.card_le_card hsub_win
    rw [Finset.card_biUnion hdisj, Nat.card_Ico] at hcard_le
    have hlow : ((forEp ep).card : ℝ) * (bp.pieceLen - 1) ≤ (2 * (M : ℝ) + 1) := by
      calc ((forEp ep).card : ℝ) * (bp.pieceLen - 1)
          = ∑ _ω ∈ forEp ep, (bp.pieceLen - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ forEp ep, ((bp.occHi ω - bp.occLo ω : ℕ) : ℝ) := by
            refine Finset.sum_le_sum (fun ω _ => ?_)
            rw [(bp.occ_bounds (by linarith) ω).2.2]
            exact le_of_lt (bp.pieceLenNat_bounds (by linarith) ω.piece).1
        _ = ((∑ ω ∈ forEp ep, (Finset.Ico (bp.occLo ω) (bp.occHi ω)).card : ℕ) : ℝ) := by
            simp [Nat.card_Ico]
        _ ≤ ((ep.2 + M + 1 - (ep.2 - M) : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ ≤ 2 * (M : ℝ) + 1 := by
            have hnat : ep.2 + M + 1 - (ep.2 - M) ≤ 2 * M + 1 := by omega
            exact_mod_cast hnat
    have hlt17 : ((forEp ep).card : ℝ) < 17 := by nlinarith
    have hnat17 : (forEp ep).card < 17 := by exact_mod_cast hlt17
    omega
  calc (Finset.univ.filter (isExcOcc bp)).card
      ≤ ((elemEndpoints bp).biUnion forEp).card := Finset.card_le_card hsub_exc
    _ ≤ ∑ ep ∈ elemEndpoints bp, (forEp ep).card := Finset.card_biUnion_le
    _ ≤ ∑ _ep ∈ elemEndpoints bp, 16 := Finset.sum_le_sum hper_ep
    _ = (elemEndpoints bp).card * 16 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (4 * k0Const K0 C_nat I) * 16 := Nat.mul_le_mul_right 16 (elemEndpoints_card_le bp hv)
    _ = 64 * k0Const K0 C_nat I := by ring

private lemma nonExc_unjoined_unpaired {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L)
    (hv : bp.IsValid C ε) (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    (hL_pos : 1 ≤ L) {ω : BpOcc bp}
    (hω_unj : ∀ ω' : BpOcc bp, ¬ occJoined bp ω ω') (hω_nexc : ¬ isExcOcc bp ω)
    {pos : ℕ} (hlo : bp.occLo ω ≤ pos) (hhi : pos < bp.occHi ω)
    (j : Fin bp.m) (b : Bool) (hcov : (bp.pairs j).contains b ω.1 pos) : False := by
  obtain ⟨ht16, ht8, hover, _, _⟩ := bp.pieceLen_large hK0 hQ4
  have hsp := elemPairs_spec bp hv
  obtain ⟨seg, hseg, hseg_cov⟩ := hsp.1.covers_orig j b ω.1 pos hcov
  let s_a := if b then seg.a2 else seg.a1
  let s_a' := if b then seg.a1 else seg.a2
  let f' := if b then seg.p1 else seg.p2
  have hseg_eq : (if b then seg.p2 else seg.p1) = ω.1 ∧ s_a ≤ pos ∧ pos < s_a + seg.len := by
    cases b <;> simp only [IntervalPair.contains, Bool.false_eq_true, ite_false, ite_true] at hseg_cov <;>
      exact ⟨hseg_cov.1.symm, hseg_cov.2.1, hseg_cov.2.2⟩
  have hep1 : (ω.1, s_a) ∈ elemEndpoints bp := by
    unfold elemEndpoints; rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨seg, hseg, ?_⟩
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hseg_eq ⊢
    · rw [hseg_eq.1]; simp [s_a]
    · rw [hseg_eq.1]; simp [s_a]
  have hep2 : (ω.1, s_a + seg.len - 1) ∈ elemEndpoints bp := by
    unfold elemEndpoints; rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨seg, hseg, ?_⟩
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hseg_eq ⊢
    · rw [hseg_eq.1]; simp [s_a]
    · rw [hseg_eq.1]; simp [s_a]
  have hfar : ∀ x : ℕ, bp.occLo ω ≤ x → x < bp.occHi ω →
      |(x : ℝ) - (s_a : ℝ)| > 3 * bp.pieceLen ∧
      |(x : ℝ) - ((s_a + seg.len - 1 : ℕ) : ℝ)| > 3 * bp.pieceLen := by
    intro x hx1 hx2
    constructor
    · by_contra hle; exact hω_nexc ⟨(ω.1, s_a), hep1, rfl, x, hx1, hx2, le_of_not_gt hle⟩
    · by_contra hle; exact hω_nexc ⟨(ω.1, s_a + seg.len - 1), hep2, rfl, x, hx1, hx2, le_of_not_gt hle⟩
  have hlen_ω : ((bp.occHi ω - bp.occLo ω : ℕ) : ℝ) < bp.pieceLen + 1 := by
    rw [(bp.occ_bounds (by linarith) ω).2.2]
    exact (bp.pieceLenNat_bounds (by linarith) ω.piece).2
  have hinside : ∀ x : ℕ, bp.occLo ω ≤ x → x < bp.occHi ω →
      (s_a : ℝ) + 3 * bp.pieceLen < (x : ℝ) ∧
      (x : ℝ) + 3 * bp.pieceLen < ((s_a + seg.len - 1 : ℕ) : ℝ) := by
    intro x hx1 hx2
    have hf := hfar x hx1 hx2
    have hfp := hfar pos hlo hhi
    have hdist_xp : |(x : ℝ) - (pos : ℝ)| < bp.pieceLen + 1 := by
      have h1 : (bp.occLo ω : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
      have h2 : (x : ℝ) < (bp.occHi ω : ℝ) := by exact_mod_cast hx2
      have h3 : (bp.occLo ω : ℝ) ≤ (pos : ℝ) := by exact_mod_cast hlo
      have h4 : (pos : ℝ) < (bp.occHi ω : ℝ) := by exact_mod_cast hhi
      have h5 : (bp.occHi ω : ℝ) - (bp.occLo ω : ℝ) < bp.pieceLen + 1 := by
        rw [← Nat.cast_sub (bp.occ_bounds (by linarith) ω).1]; exact hlen_ω
      rw [abs_lt]; constructor <;> linarith only [h1, h2, h3, h4, h5]
    have hp_in1 : (s_a : ℝ) ≤ (pos : ℝ) := by exact_mod_cast hseg_eq.2.1
    have hp_in2 : (pos : ℝ) ≤ ((s_a + seg.len - 1 : ℕ) : ℝ) := by
      have : pos ≤ s_a + seg.len - 1 := by omega
      exact_mod_cast this
    have hf1 := lt_abs.mp hf.1
    have hf2 := lt_abs.mp hf.2
    have hfp1 := lt_abs.mp hfp.1
    have hfp2 := lt_abs.mp hfp.2
    rw [abs_lt] at hdist_xp
    have hp1 : (s_a : ℝ) + 3 * bp.pieceLen < (pos : ℝ) := by
      rcases hfp1 with h | h <;> linarith only [h, hp_in1, ht16]
    have hp2 : (pos : ℝ) + 3 * bp.pieceLen < ((s_a + seg.len - 1 : ℕ) : ℝ) := by
      rcases hfp2 with h | h <;> linarith only [h, hp_in2, ht16]
    constructor
    · rcases hf1 with h | h <;> linarith only [h, hp1, hdist_xp.1, hdist_xp.2, ht16]
    · rcases hf2 with h | h <;> linarith only [h, hp2, hdist_xp.1, hdist_xp.2, ht16]
  have hcomp := elemSeg_comparison bp hv seg hseg b
  set sd := segCompData bp seg b
  obtain ⟨k1, hk1⟩ := bp.elemSeg_shift_approx hv (by omega) hL_pos seg hseg b
  obtain ⟨pLo, pHi, hpLo_ge, hp_le, hpHi_le, hlen_p, halign⟩ :=
    align_overlap ht8 hQ4 sd.1 sd.2 k1 hk1 ω.2.2.1
  have hkp : bp.pieceKappa = 1 / (dirichletQ (k0Const K0 C_nat I) L : ℝ) + 2 / bp.pieceLen := rfl
  rw [← hkp] at hlen_p
  have hp_lt : pLo < pHi := by
    by_contra hnot
    have h0 : pHi - pLo = 0 := by omega
    rw [h0, Nat.cast_zero] at hlen_p
    linarith only [hover, ht16, hlen_p]
  have hseg_b1 := hsp.1.in_bounds_1 seg hseg
  have hseg_b2 := hsp.1.in_bounds_2 seg hseg
  have hnc_other : ∀ idx : Fin (bp.traversals f').length,
      ¬ (s_a' < bp.travOffset f' idx.1 ∧ bp.travOffset f' idx.1 < s_a' + seg.len) := by
    intro idx ⟨h1, h2⟩
    have hmem : (f', bp.travOffset f' idx.1) ∈ cutPoints bp := by
      unfold cutPoints
      exact List.mem_flatMap.mpr ⟨f', List.mem_finRange _,
        List.mem_map.mpr ⟨idx, List.mem_finRange _, rfl⟩⟩
    dsimp only [f', s_a'] at idx h1 h2 hmem
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at idx h1 h2 hmem
    · exact (hsp.2.2 seg hseg _ hmem).2 ⟨rfl, h1, h2⟩
    · exact (hsp.2.2 seg hseg _ hmem).1 ⟨rfl, h1, h2⟩
  have hb_other : s_a' + seg.len ≤ bp.pathLen f' := by
    dsimp only [f', s_a']
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact hseg_b2
    · exact hseg_b1
  have hsa'_lt : s_a' < bp.pathLen f' := by have := seg.len_pos; omega
  obtain ⟨idx', off', hoff_len, hfeq_other, htr_off_raw⟩ :
      ∃ (idx' : Fin (bp.traversals f').length) (off' : ℕ)
        (hlen : off' + seg.len ≤ bp.chainLen ((bp.traversals f')[idx'.1]'idx'.2).1),
        (∀ (t : ℕ) (ht : t < seg.len),
          bp.facetEquiv ⟨f', ⟨s_a' + t, by omega⟩⟩ =
            ⟨f', idx', ⟨off' + t, by omega⟩⟩) ∧
        bp.travOffset f' idx'.1 + off' = s_a' := by
    have hs_other := interval_inside_single_trav bp f' s_a' seg.len seg.len_pos hb_other hnc_other
    have htr_off := locateInList_offset (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
      (bp.traversals f') s_a' hsa'_lt
    let res' := locateInList (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
      (bp.traversals f') s_a' hsa'_lt
    exact ⟨res'.1, res'.2.1, hs_other.1, hs_other.2, htr_off⟩
  let t_item' := (bp.traversals f')[idx'.1]'idx'.2
  let pos0 := bp.occPosOfChain ω pLo
  have hpos0_sp := bp.occPosOfChain_spec (by linarith) ω pLo hpLo_ge (lt_of_lt_of_le hp_lt hpHi_le)
  have hpartner : ∀ x : ℕ, bp.occLo ω ≤ x → x < bp.occHi ω →
      ∃ t : ℕ, t < seg.len ∧
        (if b then x = seg.a2 + (seg.len - 1 - t) else x = seg.a1 + t) ∧
        let x' := if b then seg.a1 + t else seg.a2 + (seg.len - 1 - t)
        segPairsPos seg b ω.1 x f' x' ∧
        (s_a' : ℝ) + 3 * bp.pieceLen < (x' : ℝ) ∧
        (x' : ℝ) + 3 * bp.pieceLen < ((s_a' + seg.len - 1 : ℕ) : ℝ) := by
    intro x hx1 hx2
    have hinx := hinside x hx1 hx2
    have hx_in : s_a ≤ x ∧ x < s_a + seg.len := by
      have h1 : (s_a : ℝ) < (x : ℝ) := by linarith only [hinx.1, ht16]
      have h2 : (x : ℝ) < ((s_a + seg.len - 1 : ℕ) : ℝ) := by linarith only [hinx.2, ht16]
      have h1' : s_a < x := by exact_mod_cast h1
      have h2' : x < s_a + seg.len - 1 := by exact_mod_cast h2
      omega
    dsimp only [s_a, s_a', f'] at hseg_eq hinx hx_in ⊢
    by_cases hb : b = true
    · simp only [hb, ite_true] at hseg_eq hinx hx_in ⊢
      refine ⟨seg.len - 1 - (x - seg.a2), by omega, by omega, ?_, ?_, ?_⟩
      · unfold segPairsPos; simp only [ite_true]
        exact ⟨seg.len - 1 - (x - seg.a2), by omega, trivial, rfl, hseg_eq.1.symm, by omega⟩
      · have h1 : (x : ℝ) + 3 * bp.pieceLen < (seg.a2 : ℝ) + (seg.len : ℝ) - 1 := by
          have hle : 1 ≤ seg.a2 + seg.len := by have := seg.len_pos; omega
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at hinx; linarith only [hinx.2]
        have heq : ((seg.a1 + (seg.len - 1 - (x - seg.a2)) : ℕ) : ℝ) =
            (seg.a1 : ℝ) + (seg.len : ℝ) - 1 - ((x : ℝ) - (seg.a2 : ℝ)) := by
          have hle1 : x - seg.a2 ≤ seg.len - 1 := by omega
          have hle2 : 1 ≤ seg.len := seg.len_pos
          rw [Nat.cast_add, Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_sub hx_in.1, Nat.cast_one]; ring
        linarith only [h1, heq]
      · have h1 : (seg.a2 : ℝ) + 3 * bp.pieceLen < (x : ℝ) := hinx.1
        have h2 : ((seg.a1 + seg.len - 1 : ℕ) : ℝ) = (seg.a1 : ℝ) + (seg.len : ℝ) - 1 := by
          have hle : 1 ≤ seg.a1 + seg.len := by have := seg.len_pos; omega
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
        have heq : ((seg.a1 + (seg.len - 1 - (x - seg.a2)) : ℕ) : ℝ) =
            (seg.a1 : ℝ) + (seg.len : ℝ) - 1 - ((x : ℝ) - (seg.a2 : ℝ)) := by
          have hle1 : x - seg.a2 ≤ seg.len - 1 := by omega
          have hle2 : 1 ≤ seg.len := seg.len_pos
          rw [Nat.cast_add, Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_sub hx_in.1, Nat.cast_one]; ring
        linarith only [h1, h2, heq]
    · have hbf : b = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ite_false] at hseg_eq hinx hx_in ⊢
      refine ⟨x - seg.a1, by omega, by omega, ?_, ?_, ?_⟩
      · unfold segPairsPos; simp only [Bool.false_eq_true, ite_false]
        exact ⟨x - seg.a1, by omega, hseg_eq.1.symm, by omega, trivial, rfl⟩
      · have h1 : (x : ℝ) + 3 * bp.pieceLen < (seg.a1 : ℝ) + (seg.len : ℝ) - 1 := by
          have hle : 1 ≤ seg.a1 + seg.len := by have := seg.len_pos; omega
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at hinx; linarith only [hinx.2]
        have heq : ((seg.a2 + (seg.len - 1 - (x - seg.a1)) : ℕ) : ℝ) =
            (seg.a2 : ℝ) + (seg.len : ℝ) - 1 - ((x : ℝ) - (seg.a1 : ℝ)) := by
          have hle1 : x - seg.a1 ≤ seg.len - 1 := by omega
          have hle2 : 1 ≤ seg.len := seg.len_pos
          rw [Nat.cast_add, Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_sub hx_in.1, Nat.cast_one]; ring
        linarith only [h1, heq]
      · have h1 : (seg.a1 : ℝ) + 3 * bp.pieceLen < (x : ℝ) := hinx.1
        have h2 : ((seg.a2 + seg.len - 1 : ℕ) : ℝ) = (seg.a2 : ℝ) + (seg.len : ℝ) - 1 := by
          have hle : 1 ≤ seg.a2 + seg.len := by have := seg.len_pos; omega
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
        have heq : ((seg.a2 + (seg.len - 1 - (x - seg.a1)) : ℕ) : ℝ) =
            (seg.a2 : ℝ) + (seg.len : ℝ) - 1 - ((x : ℝ) - (seg.a1 : ℝ)) := by
          have hle1 : x - seg.a1 ≤ seg.len - 1 := by omega
          have hle2 : 1 ≤ seg.len := seg.len_pos
          rw [Nat.cast_add, Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_sub hx_in.1, Nat.cast_one]; ring
        linarith only [h1, h2, heq]
  -- Helper evaluating `(bp.facetEdge ⟨f', ⟨x', _⟩⟩).2.1` and its relation to `compMap`
  have hpartner_eval : ∀ (x : ℕ) (hx1 : bp.occLo ω ≤ x) (hx2 : x < bp.occHi ω)
      (t : ℕ) (ht : t < seg.len)
      (hxeq : if b then x = seg.a2 + (seg.len - 1 - t) else x = seg.a1 + t),
      let x' := if b then seg.a1 + t else seg.a2 + (seg.len - 1 - t)
      ∃ (hx'_lt : x' < bp.pathLen f'),
        s_a' ≤ x' ∧ x' - s_a' < seg.len ∧
        ((bp.facetEdge ⟨f', ⟨x', hx'_lt⟩⟩).2.1 : ℤ) =
          compMap sd.1 sd.2 (bp.facetEdge ⟨ω.1, ⟨x, lt_of_lt_of_le hx2 (bp.occ_bounds (by linarith) ω).2.1⟩⟩).2.1 ∧
        (bp.facetEdge ⟨f', ⟨x', hx'_lt⟩⟩).2.1 =
          if t_item'.2 then off' + (x' - s_a')
          else bp.chainLen t_item'.1 - 1 - (off' + (x' - s_a')) := by
    intro x hx1 hx2 t ht hxeq
    let x' := if b then seg.a1 + t else seg.a2 + (seg.len - 1 - t)
    have hx'_lt : x' < bp.pathLen f' := by
      dsimp only [f', x']; cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    have hsub : s_a' + (x' - s_a') = x' ∧ x' - s_a' < seg.len ∧ s_a' ≤ x' := by
      dsimp only [s_a', x']; cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    have hc := hcomp.2 t ht
    dsimp only at hc
    have hξ1 : (if b then (⟨seg.p2, ⟨seg.a2 + (seg.len - 1 - t), by omega⟩⟩ : BpFacet bp)
        else ⟨seg.p1, ⟨seg.a1 + t, by omega⟩⟩) =
        ⟨ω.1, ⟨x, lt_of_lt_of_le hx2 (bp.occ_bounds (by linarith) ω).2.1⟩⟩ := by
      by_cases hb : b = true
      · simp only [hb, ite_true] at hseg_eq hxeq ⊢; exact bpFacet_ext hseg_eq.1 hxeq.symm
      · have hbf : b = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ite_false] at hseg_eq hxeq ⊢; exact bpFacet_ext hseg_eq.1 hxeq.symm
    have hξ2 : (if b then (⟨seg.p1, ⟨seg.a1 + t, by omega⟩⟩ : BpFacet bp)
        else ⟨seg.p2, ⟨seg.a2 + (seg.len - 1 - t), by omega⟩⟩) =
        ⟨f', ⟨x', hx'_lt⟩⟩ := by
      by_cases hb : b = true
      · simp only [hb, ite_true]; exact bpFacet_ext (by simp [f', hb]) (by simp [x', hb])
      · have hbf : b = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ite_false]; exact bpFacet_ext (by simp [f', hbf]) (by simp [x', hbf])
    rw [hξ1, hξ2] at hc
    have hfeq : bp.facetEquiv ⟨f', ⟨x', hx'_lt⟩⟩ =
        ⟨f', idx', ⟨off' + (x' - s_a'), by have := hsub.2.1; omega⟩⟩ := by
      have hs2 := hfeq_other (x' - s_a') hsub.2.1
      have hfeq' : (⟨f', ⟨s_a' + (x' - s_a'), by omega⟩⟩ : BpFacet bp) = ⟨f', ⟨x', hx'_lt⟩⟩ :=
        bpFacet_ext rfl hsub.1
      rw [← hfeq']; exact hs2
    have hEdgeEq : bp.facetEdge ⟨f', ⟨x', hx'_lt⟩⟩ =
        if t_item'.2 then ⟨t_item'.1, ⟨off' + (x' - s_a'), by dsimp only [t_item']; have := hsub.2.1; omega⟩⟩
        else ⟨t_item'.1, ⟨bp.chainLen t_item'.1 - 1 - (off' + (x' - s_a')), by dsimp only [t_item']; have := hsub.2.1; omega⟩⟩ := by
      unfold PatternBlueprint.facetEdge PatternBlueprint.travFacetEdge
      rw [hfeq]
    have hedge : (bp.facetEdge ⟨f', ⟨x', hx'_lt⟩⟩).2.1 =
        if t_item'.2 then off' + (x' - s_a')
        else bp.chainLen t_item'.1 - 1 - (off' + (x' - s_a')) := by
      dsimp only [t_item'] at hEdgeEq ⊢
      cases hd' : ((bp.traversals f')[idx'.1]'idx'.2).2 <;>
        simp only [hd', Bool.false_eq_true, ite_false, ite_true] at hEdgeEq ⊢ <;>
        rw [hEdgeEq]
    exact ⟨hx'_lt, hsub.2.2, hsub.2.1, hc.2.2.1, hedge⟩
  -- Evaluate partner of `pos0`
  obtain ⟨t0, ht0, hxeq0, _, hfar0_lo, hfar0_hi⟩ := hpartner pos0 hpos0_sp.1 hpos0_sp.2.1
  let x0' := if b then seg.a1 + t0 else seg.a2 + (seg.len - 1 - t0)
  obtain ⟨hx0'_lt, hxs0_lo, hxs0_hi, hp0'_cmp, hedge0⟩ :=
    hpartner_eval pos0 hpos0_sp.1 hpos0_sp.2.1 t0 ht0 hxeq0
  have hp0'_eq : ((bp.facetEdge ⟨f', ⟨x0', hx0'_lt⟩⟩).2.1 : ℤ) = compMap sd.1 sd.2 pLo := by
    rw [← hpos0_sp.2.2]; exact hp0'_cmp
  have hp0'_far : 3 * bp.pieceLen < ((bp.facetEdge ⟨f', ⟨x0', hx0'_lt⟩⟩).2.1 : ℝ) ∧
      ((bp.facetEdge ⟨f', ⟨x0', hx0'_lt⟩⟩).2.1 : ℝ) + 3 * bp.pieceLen < (bp.chainLen t_item'.1 : ℝ) := by
    have hlo_r : 3 * bp.pieceLen < ((x0' - s_a' : ℕ) : ℝ) := by
      rw [Nat.cast_sub hxs0_lo]; linarith only [hfar0_lo]
    have hhi_r : ((x0' - s_a' : ℕ) : ℝ) + 3 * bp.pieceLen < (seg.len : ℝ) - 1 := by
      have hle1 : 1 ≤ s_a' + seg.len := by have := seg.len_pos; omega
      rw [Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one] at hfar0_hi
      rw [Nat.cast_sub hxs0_lo]; linarith only [hfar0_hi]
    have hoff_r : (off' : ℝ) + (seg.len : ℝ) ≤ (bp.chainLen t_item'.1 : ℝ) := by exact_mod_cast hoff_len
    have hoff_nn : (0 : ℝ) ≤ (off' : ℝ) := Nat.cast_nonneg _
    rw [hedge0]
    dsimp only [t_item'] at hoff_r ⊢
    cases ((bp.traversals f')[idx'.1]'idx'.2).2
    · simp only [Bool.false_eq_true, ite_false]
      have hle_sub : off' + (x0' - s_a') ≤ bp.chainLen ((bp.traversals f')[idx'.1]'idx'.2).1 - 1 := by
        dsimp only [x0']; omega
      have hle1 : 1 ≤ bp.chainLen ((bp.traversals f')[idx'.1]'idx'.2).1 := bp.hLen_pos _
      rw [Nat.cast_sub hle_sub, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [hlo_r, hhi_r, hoff_r, hoff_nn]
    · simp only [ite_true]
      rw [Nat.cast_add]
      constructor <;> linarith only [hlo_r, hhi_r, hoff_r, hoff_nn]
  let k' := alignedPieceIdx sd.1 k1 ω.2.2.1
  have hal0 := halign pLo le_rfl hp_lt
  have hp0'_real : (compMap sd.1 sd.2 pLo : ℝ) = ((bp.facetEdge ⟨f', ⟨x0', hx0'_lt⟩⟩).2.1 : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hp0'_eq.symm
    simpa using this
  rw [hp0'_real] at hal0
  have hk'_nn : 0 ≤ k' := by
    have h1 : (0 : ℝ) < ((k' + 1 : ℤ) : ℝ) * bp.pieceLen := by linarith only [hp0'_far.1, hal0.2, ht16]
    have h2 : (0 : ℝ) < (k' : ℝ) + 1 := by
      push_cast at h1; nlinarith only [h1, ht16]
    have h3 : (-1 : ℤ) < k' := by exact_mod_cast (by linarith only [h2] : (-1 : ℝ) < (k' : ℝ))
    omega
  let k'_nat : ℕ := k'.toNat
  have hk'_eq : (k'_nat : ℤ) = k' := Int.toNat_of_nonneg hk'_nn
  have hk'_r : (k'_nat : ℝ) = (k' : ℝ) := by exact_mod_cast hk'_eq
  have hal0_nat : (k'_nat : ℝ) * bp.pieceLen ≤ ((bp.facetEdge ⟨f', ⟨x0', hx0'_lt⟩⟩).2.1 : ℝ) + 1 / 2 ∧
      ((bp.facetEdge ⟨f', ⟨x0', hx0'_lt⟩⟩).2.1 : ℝ) + 1 / 2 < ((k'_nat : ℝ) + 1) * bp.pieceLen := by
    change (k' : ℝ) * bp.pieceLen ≤ _ ∧ _ < ((k' + 1 : ℤ) : ℝ) * bp.pieceLen at hal0
    push_cast at hal0
    rw [← hk'_r] at hal0
    exact hal0
  have hk'_lt : k'_nat < bp.numPieces t_item'.1 := by
    rw [bp.lt_numPieces_iff (by linarith)]
    push_cast; linarith only [hp0'_far.2, hal0_nat.1, ht16]
  have hle_c' := bp.pieceLo_succ_le_chainLen (by linarith) t_item'.1 k'_nat hk'_lt
  have hmono' := pieceLo_mono (by linarith : 0 ≤ bp.pieceLen) (Nat.le_add_right k'_nat 1)
  dsimp only [t_item'] at hle_c'
  let ω' : BpOcc bp := ⟨f', idx', ⟨k'_nat, hk'_lt⟩⟩
  apply hω_unj ω'
  refine ⟨seg, b, ?_, hseg, ?_⟩
  · intro hEq
    have hx0'_in : bp.occLo ω' ≤ x0' ∧ x0' < bp.occHi ω' := by
      have hp_in_lo : pieceLo bp.pieceLen k'_nat ≤ (bp.facetEdge ⟨f', ⟨x0', hx0'_lt⟩⟩).2.1 := by
        rw [pieceLo_le_iff]; linarith only [hal0_nat.1]
      have hp_in_hi : (bp.facetEdge ⟨f', ⟨x0', hx0'_lt⟩⟩).2.1 < pieceLo bp.pieceLen (k'_nat + 1) := by
        rw [lt_pieceLo_iff]; push_cast; linarith only [hal0_nat.2]
      unfold PatternBlueprint.occLo PatternBlueprint.occHi
      dsimp only [ω', t_item', x0'] at hedge0 hp_in_lo hp_in_hi ⊢
      cases hd' : ((bp.traversals f')[idx'.1]'idx'.2).2 <;>
        simp only [hd', Bool.false_eq_true, ite_false, ite_true] at hedge0 ⊢ <;> omega
    rw [← hEq] at hx0'_in
    have hinx0' := hinside x0' hx0'_in.1 hx0'_in.2
    have hx0'_cov_b : seg.contains b ω.1 x0' := by
      have h1 : (s_a : ℝ) < (x0' : ℝ) := by linarith only [hinx0'.1, ht16]
      have h2 : (x0' : ℝ) < ((s_a + seg.len - 1 : ℕ) : ℝ) := by linarith only [hinx0'.2, ht16]
      have h1' : s_a < x0' := by exact_mod_cast h1
      have h2' : x0' < s_a + seg.len - 1 := by exact_mod_cast h2
      dsimp only [s_a] at h1' h2'
      cases b <;>
        simp only [IntervalPair.contains, Bool.false_eq_true, ite_false, ite_true] at hseg_eq h1' h2' ⊢
      · exact ⟨hseg_eq.1.symm, by omega, by omega⟩
      · exact ⟨hseg_eq.1.symm, by omega, by omega⟩
    have hx0'_cov_nb : seg.contains (!b) ω.1 x0' := by
      have hfx : f' = ω.1 := congrArg (fun z : BpOcc bp => z.1) hEq.symm
      dsimp only [f', x0'] at hfx ⊢
      cases b <;>
        simp only [IntervalPair.contains, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ite_false, ite_true] at hfx ⊢
      · exact ⟨hfx.symm, by omega, by omega⟩
      · exact ⟨hfx.symm, by omega, by omega⟩
    obtain ⟨iseg, hiseg, hseg_eq'⟩ := List.getElem_of_mem hseg
    have hne_b : b ≠ !b := by cases b <;> decide
    exact hsp.1.disjoint_sides ⟨iseg, hiseg⟩ ⟨iseg, hiseg⟩ b (!b)
      (fun h => hne_b (congrArg Prod.snd h)) ω.1 x0' ⟨hseg_eq'.symm ▸ hx0'_cov_b, hseg_eq'.symm ▸ hx0'_cov_nb⟩
  · let t_item := (bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2
    have hle_c := bp.pieceLo_succ_le_chainLen (by linarith) t_item.1 ω.2.2.1 ω.2.2.2
    dsimp only [t_item] at hle_c
    let a_j : ℕ := bp.travOffset ω.1 ω.2.1.1 + if t_item.2 then pLo else bp.chainLen t_item.1 - pHi
    let b_j : ℕ := bp.travOffset ω.1 ω.2.1.1 + if t_item.2 then pHi else bp.chainLen t_item.1 - pLo
    have hab_j : bp.occLo ω ≤ a_j ∧ a_j ≤ b_j ∧ b_j ≤ bp.occHi ω ∧ b_j - a_j = pHi - pLo := by
      unfold PatternBlueprint.occLo PatternBlueprint.occHi
      dsimp only [a_j, b_j, t_item]
      cases ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    refine ⟨a_j, b_j, hab_j.1, hab_j.2.1, hab_j.2.2.1, by rw [hab_j.2.2.2]; exact hlen_p, ?_⟩
    intro x hx1 hx2
    have hx_lo : bp.occLo ω ≤ x := le_trans hab_j.1 hx1
    have hx_hi : x < bp.occHi ω := lt_of_lt_of_le hx2 hab_j.2.2.1
    have hsx := bp.occ_facet_spec (by linarith) ω x hx_lo hx_hi
    let px := (bp.facetEdge ⟨ω.1, ⟨x, lt_of_lt_of_le hx_hi (bp.occ_bounds (by linarith) ω).2.1⟩⟩).2.1
    have hpx_range : pLo ≤ px ∧ px < pHi := by
      have := hsx.2.2.2.2
      dsimp only [px, a_j, b_j, t_item] at this hx1 hx2 ⊢
      rw [this]
      cases hd : ((bp.traversals ω.1)[ω.2.1.1]'ω.2.1.2).2 <;>
        simp only [hd, Bool.false_eq_true, ite_false, ite_true] at hx1 hx2 ⊢ <;> omega
    obtain ⟨tx, htx, hxeqx, hsp_x, _, _⟩ := hpartner x hx_lo hx_hi
    let x' := if b then seg.a1 + tx else seg.a2 + (seg.len - 1 - tx)
    obtain ⟨hx'_lt, hxs_lo, hxs_hi, hpx'_cmp, hedgex⟩ :=
      hpartner_eval x hx_lo hx_hi tx htx hxeqx
    have halx := halign px hpx_range.1 hpx_range.2
    have hpx'_real : (compMap sd.1 sd.2 px : ℝ) = ((bp.facetEdge ⟨f', ⟨x', hx'_lt⟩⟩).2.1 : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hpx'_cmp.symm
      simpa [px] using this
    rw [hpx'_real] at halx
    have halx_nat : (k'_nat : ℝ) * bp.pieceLen ≤ ((bp.facetEdge ⟨f', ⟨x', hx'_lt⟩⟩).2.1 : ℝ) + 1 / 2 ∧
        ((bp.facetEdge ⟨f', ⟨x', hx'_lt⟩⟩).2.1 : ℝ) + 1 / 2 < ((k'_nat : ℝ) + 1) * bp.pieceLen := by
      change (k' : ℝ) * bp.pieceLen ≤ _ ∧ _ < ((k' + 1 : ℤ) : ℝ) * bp.pieceLen at halx
      push_cast at halx
      rw [← hk'_r] at halx
      exact halx
    have hp_in_lo : pieceLo bp.pieceLen k'_nat ≤ (bp.facetEdge ⟨f', ⟨x', hx'_lt⟩⟩).2.1 := by
      rw [pieceLo_le_iff]; linarith only [halx_nat.1]
    have hp_in_hi : (bp.facetEdge ⟨f', ⟨x', hx'_lt⟩⟩).2.1 < pieceLo bp.pieceLen (k'_nat + 1) := by
      rw [lt_pieceLo_iff]; push_cast; linarith only [halx_nat.2]
    refine ⟨x', ?_, ?_, hsp_x⟩
    · unfold PatternBlueprint.occLo; dsimp only [ω', t_item', x'] at hedgex hp_in_lo hp_in_hi ⊢
      cases hd' : ((bp.traversals f')[idx'.1]'idx'.2).2 <;>
        simp only [hd', Bool.false_eq_true, ite_false, ite_true] at hedgex ⊢ <;> omega
    · unfold PatternBlueprint.occHi; dsimp only [ω', t_item', x'] at hedgex hp_in_lo hp_in_hi ⊢
      cases hd' : ((bp.traversals f')[idx'.1]'idx'.2).2 <;>
        simp only [hd', Bool.false_eq_true, ite_false, ite_true] at hedgex ⊢ <;> omega

private lemma nonExc_unjoined_bound {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L)
    (hv : bp.IsValid C ε) (ht16 : 16 ≤ bp.pieceLen)
    (nonExcUnj : Finset (BpOcc bp))
    (hnonExc_unpaired : ∀ ω ∈ nonExcUnj, ∀ pos : ℕ, bp.occLo ω ≤ pos → pos < bp.occHi ω →
      ∀ (j : Fin bp.m) (b : Bool), ¬ (bp.pairs j).contains b ω.1 pos) :
    (nonExcUnj.card : ℝ) * (bp.pieceLen - 1) ≤
      (bp.totalLen : ℝ) - (bp.pairedLen : ℝ) := by
  let facOf : BpOcc bp → Finset (BpFacet bp) := fun ω =>
    (Finset.Ico (bp.occLo ω) (bp.occHi ω)).attach.image (fun x =>
      ⟨ω.1, ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 (bp.occ_bounds (by linarith) ω).2.1⟩⟩)
  let pairFac : Fin bp.m × Bool → Finset (BpFacet bp) := fun p =>
    let ip := bp.pairs p.1
    let f := if p.2 then ip.p2 else ip.p1
    let a := if p.2 then ip.a2 else ip.a1
    (Finset.Ico a (a + ip.len)).attach.image (fun x =>
      ⟨f, ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 (by
        rcases p with ⟨j, b⟩
        dsimp only [ip, f, a]
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · exact hv.in_bounds_1 j
        · exact hv.in_bounds_2 j)⟩⟩)
  let pairedFacets : Finset (BpFacet bp) := Finset.univ.biUnion pairFac
  have hpaired_card : pairedFacets.card = bp.pairedLen := by
    rw [Finset.card_biUnion]
    · have hsum : ∑ p : Fin bp.m × Bool, (pairFac p).card =
          ∑ p : Fin bp.m × Bool, (bp.pairs p.1).len := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        dsimp only [pairFac]
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, Nat.card_Ico]; omega
        · intro x y h; exact Subtype.ext (congrArg (fun z : BpFacet bp => z.2.1) h)
      rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
      simp [PatternBlueprint.pairedLen, two_mul]
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro ξ h1 h2
      obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x2, _, hx2⟩ := Finset.mem_image.mp h2
      have hf : (if p₂.2 then (bp.pairs p₂.1).p2 else (bp.pairs p₂.1).p1) =
          (if p₁.2 then (bp.pairs p₁.1).p2 else (bp.pairs p₁.1).p1) :=
        congrArg (fun z : BpFacet bp => z.1) hx2
      have hpos : x2.1 = x1.1 := congrArg (fun z : BpFacet bp => z.2.1) hx2
      have hc1 : (bp.pairs p₁.1).contains p₁.2
          (if p₁.2 then (bp.pairs p₁.1).p2 else (bp.pairs p₁.1).p1) x1.1 := by
        have hx := Finset.mem_Ico.mp x1.2
        rcases p₁ with ⟨j₁, b₁⟩
        dsimp only at hx ⊢
        cases b₁ <;> simp only [IntervalPair.contains, Bool.false_eq_true, ite_false, ite_true, true_and] at hx ⊢
        · exact ⟨hx.1, hx.2⟩
        · exact ⟨hx.1, hx.2⟩
      have hc2 : (bp.pairs p₂.1).contains p₂.2
          (if p₁.2 then (bp.pairs p₁.1).p2 else (bp.pairs p₁.1).p1) x1.1 := by
        have hx := Finset.mem_Ico.mp x2.2
        rcases p₂ with ⟨j₂, b₂⟩
        dsimp only at hx hf ⊢
        cases b₂ <;> simp only [IntervalPair.contains, Bool.false_eq_true, ite_false, ite_true] at hx hf ⊢
        · exact ⟨hf.symm, hpos ▸ hx.1, hpos ▸ hx.2⟩
        · exact ⟨hf.symm, hpos ▸ hx.1, hpos ▸ hx.2⟩
      exact hv.disjoint_sides p₁.1 p₂.1 p₁.2 p₂.2 hne _ x1.1 ⟨hc1, hc2⟩
  have hdisj_unp : Disjoint (nonExcUnj.biUnion facOf) pairedFacets := by
    rw [Finset.disjoint_left]
    intro ξ h1 h2
    rw [Finset.mem_biUnion] at h1
    rcases h1 with ⟨ω, hω, hξ1⟩
    obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hξ1
    rw [Finset.mem_biUnion] at h2
    rcases h2 with ⟨⟨j, b⟩, _, hξ2⟩
    obtain ⟨x2, _, hx2⟩ := Finset.mem_image.mp hξ2
    have hf : (if b then (bp.pairs j).p2 else (bp.pairs j).p1) = ω.1 :=
      congrArg (fun z : BpFacet bp => z.1) hx2
    have hpos : x2.1 = x1.1 := congrArg (fun z : BpFacet bp => z.2.1) hx2
    have hcov : (bp.pairs j).contains b ω.1 x1.1 := by
      have hx := Finset.mem_Ico.mp x2.2
      cases b <;> simp only [IntervalPair.contains, Bool.false_eq_true, ite_false, ite_true] at hx hf ⊢
      · exact ⟨hf.symm, hpos ▸ hx.1, hpos ▸ hx.2⟩
      · exact ⟨hf.symm, hpos ▸ hx.1, hpos ▸ hx.2⟩
    exact hnonExc_unpaired ω hω x1.1 (Finset.mem_Ico.mp x1.2).1 (Finset.mem_Ico.mp x1.2).2 j b hcov
  have hdisj_fac : Set.PairwiseDisjoint (nonExcUnj : Set (BpOcc bp)) facOf := by
    intro ω₁ _ ω₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro ξ h1 h2
    obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x2, _, hx2⟩ := Finset.mem_image.mp h2
    have hf : ω₂.1 = ω₁.1 := congrArg (fun z : BpFacet bp => z.1) hx2
    have hpos : x2.1 = x1.1 := congrArg (fun z : BpFacet bp => z.2.1) hx2
    exact Finset.disjoint_left.mp (bp.occ_disjoint (by linarith) hne hf.symm) x1.2 (hpos ▸ x2.2)
  have hnat_le : (∑ ω ∈ nonExcUnj, bp.pieceLenNat ω.piece) + bp.pairedLen ≤ bp.totalLen := by
    have hcard_fac : ∀ ω : BpOcc bp, (facOf ω).card = bp.pieceLenNat ω.piece := by
      intro ω
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Ico]; exact (bp.occ_bounds (by linarith) ω).2.2
      · intro a b h; exact Subtype.ext (congrArg (fun z : BpFacet bp => z.2.1) h)
    have hsum_eq : ∑ ω ∈ nonExcUnj, bp.pieceLenNat ω.piece = (nonExcUnj.biUnion facOf).card := by
      rw [Finset.card_biUnion hdisj_fac]
      exact Finset.sum_congr rfl (fun ω _ => (hcard_fac ω).symm)
    rw [hsum_eq, ← hpaired_card, ← Finset.card_union_of_disjoint hdisj_unp]
    calc (nonExcUnj.biUnion facOf ∪ pairedFacets).card
        ≤ (Finset.univ : Finset (BpFacet bp)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = bp.totalLen := by rw [Finset.card_univ, Fintype.card_sigma]; simp [PatternBlueprint.totalLen]
  have hreal_le : ((∑ ω ∈ nonExcUnj, bp.pieceLenNat ω.piece : ℕ) : ℝ) ≤
      (bp.totalLen : ℝ) - (bp.pairedLen : ℝ) := by
    have : ((∑ ω ∈ nonExcUnj, bp.pieceLenNat ω.piece : ℕ) : ℝ) + (bp.pairedLen : ℝ) ≤
        (bp.totalLen : ℝ) := by exact_mod_cast hnat_le
    linarith
  calc (nonExcUnj.card : ℝ) * (bp.pieceLen - 1)
      = ∑ _ω ∈ nonExcUnj, (bp.pieceLen - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ nonExcUnj, (bp.pieceLenNat ω.piece : ℝ) :=
        Finset.sum_le_sum (fun ω _ => le_of_lt (bp.pieceLenNat_bounds (by linarith) ω.piece).1)
    _ = ((∑ ω ∈ nonExcUnj, bp.pieceLenNat ω.piece : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (bp.totalLen : ℝ) - (bp.pairedLen : ℝ) := hreal_le

/-- Joins lemma part (b) (`lem:joins(b)`): quantitative upper bound on `t * k_*`. -/
lemma unjoined_occ_bound {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L) :
    bp.pieceLen * ((unjoinedOccs bp).card : ℝ) ≤
      ((bp.totalLen : ℝ) - (bp.pairedLen : ℝ)) +
      64 * (k0Const K0 C_nat I : ℝ) * bp.pieceLen +
      C * (L : ℝ) / (bp.pieceLen - 1) := by
  obtain ⟨ht16, _, _, _, _⟩ := bp.pieceLen_large hK0 hQ4
  have hL_pos : 1 ≤ L := by
    have hQ1 : 1 ≤ dirichletQ (k0Const K0 C_nat I) L := by omega
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0
    unfold dirichletQ at hQ1
    have hk0_pos : 0 < 2 * (k0Const K0 C_nat I : ℝ) + 2 := by positivity
    rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt (one_div_pos.mpr hk0_pos)), Nat.floor_zero] at hQ1
    omega
  let _ : DecidablePred (isExcOcc bp) := Classical.decPred _
  let excOccs : Finset (BpOcc bp) := Finset.univ.filter (isExcOcc bp)
  let nonExcUnj : Finset (BpOcc bp) := (unjoinedOccs bp).filter (fun ω => ¬ isExcOcc bp ω)
  have hexc_card : excOccs.card ≤ 64 * k0Const K0 C_nat I := excOccs_card_le bp hv ht16
  have hnonExc_unpaired : ∀ ω ∈ nonExcUnj, ∀ pos : ℕ, bp.occLo ω ≤ pos → pos < bp.occHi ω →
      ∀ (j : Fin bp.m) (b : Bool), ¬ (bp.pairs j).contains b ω.1 pos := by
    intro ω hω pos hlo hhi j b hcov
    have hω_unj : ∀ ω', ¬ occJoined bp ω ω' := mem_unjoinedOccs.mp (Finset.mem_filter.mp hω).1
    have hω_nexc : ¬ isExcOcc bp ω := (Finset.mem_filter.mp hω).2
    exact nonExc_unjoined_unpaired bp hv hK0 hQ4 hL_pos hω_unj hω_nexc hlo hhi j b hcov
  have hnonExc_bound : (nonExcUnj.card : ℝ) * (bp.pieceLen - 1) ≤
      (bp.totalLen : ℝ) - (bp.pairedLen : ℝ) :=
    nonExc_unjoined_bound bp hv ht16 nonExcUnj hnonExc_unpaired
  have hsplit_unj : (unjoinedOccs bp).card ≤ excOccs.card + nonExcUnj.card := by
    have hsub : unjoinedOccs bp ⊆ excOccs ∪ nonExcUnj := by
      intro ω hω
      by_cases he : isExcOcc bp ω
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω, he⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hfree_le : (bp.totalLen : ℝ) - (bp.pairedLen : ℝ) ≤ C * (L : ℝ) := by
    have hp_nn : (0 : ℝ) ≤ (bp.pairedLen : ℝ) := Nat.cast_nonneg _
    linarith [hv.totalLen_le]
  have hnonExc_div : (nonExcUnj.card : ℝ) ≤
      ((bp.totalLen : ℝ) - (bp.pairedLen : ℝ)) / (bp.pieceLen - 1) :=
    (le_div_iff₀ (by linarith)).mpr hnonExc_bound
  have hcard_r : ((unjoinedOccs bp).card : ℝ) ≤
      64 * (k0Const K0 C_nat I : ℝ) +
      ((bp.totalLen : ℝ) - (bp.pairedLen : ℝ)) / (bp.pieceLen - 1) := by
    have h1 : ((unjoinedOccs bp).card : ℝ) ≤ (excOccs.card : ℝ) + (nonExcUnj.card : ℝ) := by
      exact_mod_cast hsplit_unj
    have h2 : (excOccs.card : ℝ) ≤ 64 * (k0Const K0 C_nat I : ℝ) := by exact_mod_cast hexc_card
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcard_r (by linarith : 0 ≤ bp.pieceLen)
  have hident : bp.pieceLen * (((bp.totalLen : ℝ) - (bp.pairedLen : ℝ)) / (bp.pieceLen - 1)) =
      ((bp.totalLen : ℝ) - (bp.pairedLen : ℝ)) +
      ((bp.totalLen : ℝ) - (bp.pairedLen : ℝ)) / (bp.pieceLen - 1) := by
    have hne : bp.pieceLen - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hdiv_le : ((bp.totalLen : ℝ) - (bp.pairedLen : ℝ)) / (bp.pieceLen - 1) ≤
      C * (L : ℝ) / (bp.pieceLen - 1) :=
    div_le_div_of_nonneg_right hfree_le (by linarith)
  linarith

end OverlapAndJoins

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound
