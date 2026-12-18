import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound.Pieces

/-!
# M6 Submodule 7: Constraint Graph, Multiplicity, Propagation, Weight Bins & Weighted Patterns

Proves:
- Constraint graph `hasConstraintEdge`, connected components `allComps`, and partition sums
- Multiplicity lemma (`lem:mult`): `2 * compJ bp U ≤ compN bp U + compK bp U` for loop-free `U`
- Propagation lemma (`lem:propagation`):
  - `(a)` extending a fixed piece word on `β₀ ∈ U` across component `U`
  - `(b)` total compatible assignments on a loop component `U`
- Weight bins lemma (`lem:bins`): `δ * t / 2 ≤ weightBin D w ≤ t * log (1 / wMin)` and bin cardinality
- `WeightedPattern` definition and counting upper bound
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section ConstraintComponents

variable {K0 C_nat I L : ℕ}

/-- Constraint graph adjacency on pieces: two pieces are adjacent if they have joined occurrences. -/
def hasConstraintEdge (bp : PatternBlueprint K0 C_nat I L) (β₁ β₂ : BpPiece bp) : Prop :=
  ∃ ω₁ ω₂ : BpOcc bp, ω₁.piece = β₁ ∧ ω₂.piece = β₂ ∧ occJoined bp ω₁ ω₂

/-- A piece has a loop in the constraint graph if two of its occurrences are joined. -/
def pieceHasLoop (bp : PatternBlueprint K0 C_nat I L) (β : BpPiece bp) : Prop :=
  hasConstraintEdge bp β β

lemma hasConstraintEdge_symm {bp : PatternBlueprint K0 C_nat I L}
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen) {β₁ β₂ : BpPiece bp}
    (h : hasConstraintEdge bp β₁ β₂) : hasConstraintEdge bp β₂ β₁ := by
  rcases h with ⟨ω₁, ω₂, h1, h2, hj⟩
  exact ⟨ω₂, ω₁, h2, h1, occJoined_symm hpos hj⟩

/-- Connected component equivalence relation on `BpPiece bp`. -/
def sameComp (bp : PatternBlueprint K0 C_nat I L) (β₁ β₂ : BpPiece bp) : Prop :=
  Relation.ReflTransGen (hasConstraintEdge bp) β₁ β₂

lemma sameComp_refl (bp : PatternBlueprint K0 C_nat I L) (β : BpPiece bp) :
    sameComp bp β β :=
  Relation.ReflTransGen.refl

lemma sameComp_trans {bp : PatternBlueprint K0 C_nat I L} {β₁ β₂ β₃ : BpPiece bp}
    (h1 : sameComp bp β₁ β₂) (h2 : sameComp bp β₂ β₃) : sameComp bp β₁ β₃ :=
  Relation.ReflTransGen.trans h1 h2

lemma sameComp_symm {bp : PatternBlueprint K0 C_nat I L}
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen) {β₁ β₂ : BpPiece bp}
    (h : sameComp bp β₁ β₂) : sameComp bp β₂ β₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (hasConstraintEdge_symm hpos hstep)) ih

/-- Connected component of `β` in the constraint graph. -/
noncomputable def compOf (bp : PatternBlueprint K0 C_nat I L) (β : BpPiece bp) :
    Finset (BpPiece bp) :=
  letI := Classical.decPred (sameComp bp β)
  Finset.univ.filter (sameComp bp β)

/-- Set of all connected components of the constraint graph of `bp`. -/
noncomputable def allComps (bp : PatternBlueprint K0 C_nat I L) :
    Finset (Finset (BpPiece bp)) :=
  Finset.univ.image (compOf bp)

lemma mem_compOf {bp : PatternBlueprint K0 C_nat I L} {β₁ β₂ : BpPiece bp} :
    β₂ ∈ compOf bp β₁ ↔ sameComp bp β₁ β₂ := by
  unfold compOf
  simp

lemma mem_compOf_self (bp : PatternBlueprint K0 C_nat I L) (β : BpPiece bp) :
    β ∈ compOf bp β :=
  mem_compOf.mpr (sameComp_refl bp β)

lemma compOf_eq_of_mem {bp : PatternBlueprint K0 C_nat I L}
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen) {β₁ β₂ : BpPiece bp}
    (h : β₂ ∈ compOf bp β₁) : compOf bp β₂ = compOf bp β₁ := by
  rw [mem_compOf] at h
  ext x
  rw [mem_compOf, mem_compOf]
  exact ⟨fun hx => sameComp_trans h hx, fun hx => sameComp_trans (sameComp_symm hpos h) hx⟩

lemma allComps_nonempty {bp : PatternBlueprint K0 C_nat I L}
    {U : Finset (BpPiece bp)} (hU : U ∈ allComps bp) : U.Nonempty := by
  obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hU
  exact ⟨β, mem_compOf_self bp β⟩

lemma allComps_disjoint {bp : PatternBlueprint K0 C_nat I L}
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen) :
    Set.PairwiseDisjoint (allComps bp : Set (Finset (BpPiece bp))) id := by
  intro U₁ h1 U₂ h2 hne
  change Disjoint U₁ U₂
  rw [Finset.disjoint_left]
  intro β hβ1 hβ2
  rw [Finset.mem_coe] at h1 h2
  obtain ⟨α₁, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨α₂, _, rfl⟩ := Finset.mem_image.mp h2
  exact hne ((compOf_eq_of_mem hpos hβ1).symm.trans (compOf_eq_of_mem hpos hβ2))

lemma allComps_biUnion (bp : PatternBlueprint K0 C_nat I L) :
    (allComps bp).biUnion id = Finset.univ := by
  ext β
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨compOf bp β, Finset.mem_image.mpr ⟨β, Finset.mem_univ _, rfl⟩, mem_compOf_self bp β⟩

lemma allComps_edge_closed {bp : PatternBlueprint K0 C_nat I L}
    {U : Finset (BpPiece bp)} (hU : U ∈ allComps bp)
    {β₁ β₂ : BpPiece bp} (h1 : β₁ ∈ U) (he : hasConstraintEdge bp β₁ β₂) : β₂ ∈ U := by
  obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hU
  rw [mem_compOf] at h1 ⊢
  exact sameComp_trans h1 (Relation.ReflTransGen.single he)

lemma allComps_sameComp {bp : PatternBlueprint K0 C_nat I L}
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen)
    {U : Finset (BpPiece bp)} (hU : U ∈ allComps bp)
    {β₁ β₂ : BpPiece bp} (h1 : β₁ ∈ U) (h2 : β₂ ∈ U) : sameComp bp β₁ β₂ := by
  obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hU
  rw [mem_compOf] at h1 h2
  exact sameComp_trans (sameComp_symm hpos h1) h2

/-- Whether component `U` contains a loop of the constraint graph. -/
def compHasLoop (bp : PatternBlueprint K0 C_nat I L) (U : Finset (BpPiece bp)) : Prop :=
  ∃ β ∈ U, pieceHasLoop bp β

/-- Total occurrences `N_U` of pieces in `U`. -/
def compN (bp : PatternBlueprint K0 C_nat I L) (U : Finset (BpPiece bp)) : ℕ :=
  ∑ β ∈ U, bp.pieceMult β

/-- Maximum multiplicity `j_U` of a piece in `U`. -/
def compJ (bp : PatternBlueprint K0 C_nat I L) (U : Finset (BpPiece bp)) : ℕ :=
  U.sup bp.pieceMult

/-- Number `k_U` of unjoined occurrences belonging to pieces in `U`. -/
noncomputable def compK (bp : PatternBlueprint K0 C_nat I L) (U : Finset (BpPiece bp)) : ℕ :=
  ((unjoinedOccs bp).filter (fun ω => ω.piece ∈ U)).card

lemma sum_allComps_card (bp : PatternBlueprint K0 C_nat I L)
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen) :
    ∑ U ∈ allComps bp, U.card = Fintype.card (BpPiece bp) := by
  change ∑ U ∈ allComps bp, (id U).card = Fintype.card (BpPiece bp)
  rw [← Finset.card_biUnion (allComps_disjoint hpos), allComps_biUnion, Finset.card_univ]

lemma sum_pieceMult_eq_card_occ (bp : PatternBlueprint K0 C_nat I L) :
    ∑ β : BpPiece bp, bp.pieceMult β = Fintype.card (BpOcc bp) := by
  have h1 : ∀ β : BpPiece bp,
      bp.pieceMult β = (Finset.univ.filter (fun ω : BpOcc bp => ω.piece = β)).card :=
    fun β => (bp.card_occ_of_piece β).symm
  rw [Finset.sum_congr rfl (fun β _ => h1 β), ← Finset.card_biUnion]
  · rw [← Finset.card_univ]
    congr 1; ext ω; simp
  · intro β₁ _ β₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro ω h1 h2; simp at h1 h2; exact hne (h1.symm.trans h2)

lemma sum_allComps_compN (bp : PatternBlueprint K0 C_nat I L)
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen) :
    ∑ U ∈ allComps bp, compN bp U = Fintype.card (BpOcc bp) := by
  unfold compN
  change ∑ U ∈ allComps bp, ∑ β ∈ id U, bp.pieceMult β = Fintype.card (BpOcc bp)
  rw [← Finset.sum_biUnion (allComps_disjoint hpos), allComps_biUnion]
  exact sum_pieceMult_eq_card_occ bp

lemma sum_allComps_compK (bp : PatternBlueprint K0 C_nat I L)
    (hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen) :
    ∑ U ∈ allComps bp, compK bp U = (unjoinedOccs bp).card := by
  unfold compK
  rw [← Finset.card_biUnion]
  · congr 1
    ext ω
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hω, _⟩; exact hω
    · intro hω
      exact ⟨compOf bp ω.piece, Finset.mem_image.mpr ⟨ω.piece, Finset.mem_univ _, rfl⟩,
        hω, mem_compOf_self bp ω.piece⟩
  · intro U₁ h1 U₂ h2 hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro ω ha hb
    simp only [Finset.mem_filter] at ha hb
    exact Finset.disjoint_left.mp (allComps_disjoint hpos h1 h2 hne) ha.2 hb.2

/-- Multiplicity lemma (`lem:mult`): for a loop-free component `U`, `2 * j_U ≤ N_U + k_U`. -/
lemma comp_mult_bound {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    {U : Finset (BpPiece bp)} (hU : U ∈ allComps bp) (hnoloop : ¬ compHasLoop bp U) :
    2 * compJ bp U ≤ compN bp U + compK bp U := by
  obtain ⟨ht16, _, hover, _, _⟩ := bp.pieceLen_large hK0 hQ4
  have hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen := by linarith
  obtain ⟨β, hβU, hβmax⟩ := Finset.exists_mem_eq_sup U (allComps_nonempty hU) bp.pieceMult
  let Occβ : Finset (BpOcc bp) := Finset.univ.filter (fun ω => ω.piece = β)
  have hOccβ_card : Occβ.card = compJ bp U := by
    unfold compJ; rw [hβmax]; exact bp.card_occ_of_piece β
  let _ : DecidablePred (fun ω : BpOcc bp => ∃ ω', occJoined bp ω ω') := Classical.decPred _
  let Joinedβ : Finset (BpOcc bp) := Occβ.filter (fun ω => ∃ ω', occJoined bp ω ω')
  let Unjβ : Finset (BpOcc bp) := Occβ.filter (fun ω => ¬ ∃ ω', occJoined bp ω ω')
  have hsplit_β : Joinedβ.card + Unjβ.card = compJ bp U := by
    rw [← hOccβ_card, ← Finset.card_union_of_disjoint]
    · congr 1; ext ω
      simp only [Finset.mem_union, Joinedβ, Unjβ, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]; intro ω h1 h2
      simp only [Joinedβ, Unjβ, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  have hUnjβ_le : Unjβ.card ≤ compK bp U := by
    refine Finset.card_le_card ?_
    intro ω hω
    simp only [Unjβ, Occβ, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hω
    exact Finset.mem_filter.mpr ⟨mem_unjoinedOccs.mpr hω.2, hω.1 ▸ hβU⟩
  -- Partner map on `Joinedβ`
  let OccRest : Finset (BpOcc bp) := Finset.univ.filter (fun ω => ω.piece ∈ U ∧ ω.piece ≠ β)
  have hRest_card : OccRest.card + compJ bp U = compN bp U := by
    have hdisj : Disjoint OccRest Occβ := by
      rw [Finset.disjoint_left]; intro ω h1 h2
      simp only [OccRest, Occβ, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.2 h2
    have hunion : OccRest ∪ Occβ = Finset.univ.filter (fun ω : BpOcc bp => ω.piece ∈ U) := by
      ext ω
      simp only [Finset.mem_union, OccRest, Occβ, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, _⟩ | rfl)
        · exact h1
        · exact hβU
      · intro h; by_cases hq : ω.piece = β
        · exact Or.inr hq
        · exact Or.inl ⟨h, hq⟩
    have htot : (Finset.univ.filter (fun ω : BpOcc bp => ω.piece ∈ U)).card = compN bp U := by
      unfold compN
      have hbi : Finset.univ.filter (fun ω : BpOcc bp => ω.piece ∈ U) =
          U.biUnion (fun α => Finset.univ.filter (fun ω : BpOcc bp => ω.piece = α)) := by
        ext ω; simp
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl (fun α _ => bp.card_occ_of_piece α)
      · intro α₁ _ α₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro ω h1 h2; simp at h1 h2; exact hne (h1.symm.trans h2)
    rw [← hOccβ_card, ← Finset.card_union_of_disjoint hdisj, hunion, htot]
  have hJoined_le : Joinedβ.card ≤ OccRest.card := by
    let partner : BpOcc bp → BpOcc bp := fun ω =>
      if h : ∃ ω', occJoined bp ω ω' then Classical.choose h else ω
    refine Finset.card_le_card_of_injOn partner ?_ ?_
    · intro ω hω
      rw [Finset.mem_coe] at hω ⊢
      have hω1 : ω.piece = β := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
      have hex : ∃ ω', occJoined bp ω ω' := (Finset.mem_filter.mp hω).2
      have hjoin : occJoined bp ω (partner ω) := by
        dsimp only [partner]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
      have hedge : hasConstraintEdge bp β (partner ω).piece := ⟨ω, partner ω, hω1, rfl, hjoin⟩
      have hmemU : (partner ω).piece ∈ U := allComps_edge_closed hU hβU hedge
      have hneβ : (partner ω).piece ≠ β := by
        intro heq
        exact hnoloop ⟨β, hβU, heq ▸ hedge⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemU, hneβ⟩
    · intro ω₁ h1 ω₂ h2 heq
      rw [Finset.mem_coe] at h1 h2
      have hex1 : ∃ ω', occJoined bp ω₁ ω' := (Finset.mem_filter.mp h1).2
      have hex2 : ∃ ω', occJoined bp ω₂ ω' := (Finset.mem_filter.mp h2).2
      have hj1 : occJoined bp ω₁ (partner ω₁) := by
        dsimp only [partner]; simp only [hex1, ↓reduceDIte]; exact Classical.choose_spec hex1
      have hj2 : occJoined bp ω₂ (partner ω₂) := by
        dsimp only [partner]; simp only [hex2, ↓reduceDIte]; exact Classical.choose_spec hex2
      rw [heq] at hj1
      exact occJoined_unique bp hv hK0 hQ4 (occJoined_symm hpos hj1) (occJoined_symm hpos hj2)
  omega

end ConstraintComponents

section Propagation

variable {K0 C_nat I L : ℕ}

/-- A word `w : Fin h → SignedLetter S` is reduced (non-backtracking). -/
def IsReducedWord {S : Type} {h : ℕ} (w : Fin h → SignedLetter S) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < h), w ⟨i + 1, hi⟩ ≠ invLetter (w ⟨i, Nat.lt_of_succ_lt hi⟩)

/-- The piece word read from an edge labeling `ℓ` along piece `β`. -/
noncomputable def pieceWord {D : TwoPartDesign} (bp : PatternBlueprint K0 C_nat I L)
    (ht : 1 ≤ bp.pieceLen) (ℓ : BpEdge bp → SignedLetter D.S) (β : BpPiece bp) :
    Fin (bp.pieceLenNat β) → SignedLetter D.S := fun i =>
  ℓ ⟨β.1, ⟨pieceLo bp.pieceLen β.2.1 + i.1, by
    have hle := bp.pieceLo_succ_le_chainLen (by linarith) β.1 β.2.1 β.2.2
    have hlt : i.1 < pieceLo bp.pieceLen (β.2.1 + 1) - pieceLo bp.pieceLen β.2.1 := i.2
    omega⟩⟩

lemma pieceWord_reduced {D : TwoPartDesign} (bp : PatternBlueprint K0 C_nat I L)
    (ht : 1 ≤ bp.pieceLen) {ℓ : BpEdge bp → SignedLetter D.S} (hadm : bp.IsAdmissible ℓ)
    (β : BpPiece bp) : IsReducedWord (pieceWord bp ht ℓ β) := by
  intro i hi
  unfold pieceWord
  have hle := bp.pieceLo_succ_le_chainLen (by linarith) β.1 β.2.1 β.2.2
  have hlt : i + 1 < pieceLo bp.pieceLen (β.2.1 + 1) - pieceLo bp.pieceLen β.2.1 := hi
  have hnb := hadm.nonbacktrack β.1 (pieceLo bp.pieceLen β.2.1 + i) (by omega)
  exact hnb

/-- Deterministic constraint data structure attached to an edge `hasConstraintEdge bp β₁ β₂`. -/
structure EdgeConstraintData (bp : PatternBlueprint K0 C_nat I L) (β₁ β₂ : BpPiece bp) where
  sameSign : Bool
  d : ℤ
  pLo : ℕ
  pHi : ℕ
  hpLo_ge : pieceLo bp.pieceLen β₁.2.1 ≤ pLo
  hp_le : pLo ≤ pHi
  hpHi_le : pHi ≤ pieceLo bp.pieceLen (β₁.2.1 + 1)
  hlen_ge : (1 - bp.pieceKappa) * bp.pieceLen ≤ ((pHi - pLo : ℕ) : ℝ)
  hd_ne : (β₁.1 = β₂.1 ∧ sameSign = true) → d ≠ 0
  himg : ∀ p : ℕ, pLo ≤ p → p < pHi →
    (pieceLo bp.pieceLen β₂.2.1 : ℤ) ≤ compMap sameSign d p ∧
    compMap sameSign d p < (pieceLo bp.pieceLen (β₂.2.1 + 1) : ℤ)
  hadm : ∀ (D : TwoPartDesign) (ℓ : BpEdge bp → SignedLetter D.S),
    bp.IsAdmissible ℓ → ∀ p : ℕ, pLo ≤ p → p < pHi →
      ∀ (hp1 : p < bp.chainLen β₁.1) (hp2 : (compMap sameSign d p).toNat < bp.chainLen β₂.1),
        ℓ ⟨β₂.1, ⟨(compMap sameSign d p).toNat, hp2⟩⟩ =
          if sameSign then ℓ ⟨β₁.1, ⟨p, hp1⟩⟩ else invLetter (ℓ ⟨β₁.1, ⟨p, hp1⟩⟩)

/-- Canonical choice of `EdgeConstraintData` for any constraint edge `β₁ → β₂`. -/
noncomputable def chosenEdgeData {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L)
    (hv : bp.IsValid C ε) (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    {β₁ β₂ : BpPiece bp} (he : hasConstraintEdge bp β₁ β₂) :
    EdgeConstraintData bp β₁ β₂ := by
  have hlarge := bp.pieceLen_large hK0 hQ4
  have hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen := by linarith [hlarge.1, hlarge.2.2.1]
  have hdat' : ∃ (sameSign : Bool) (d : ℤ) (pLo pHi : ℕ),
      pieceLo bp.pieceLen β₁.2.1 ≤ pLo ∧ pLo ≤ pHi ∧
      pHi ≤ pieceLo bp.pieceLen (β₁.2.1 + 1) ∧
      (1 - bp.pieceKappa) * bp.pieceLen ≤ ((pHi - pLo : ℕ) : ℝ) ∧
      ((β₁.1 = β₂.1 ∧ sameSign = true) → d ≠ 0) ∧
      ∀ (p : ℕ), pLo ≤ p → p < pHi →
        (pieceLo bp.pieceLen β₂.2.1 : ℤ) ≤ compMap sameSign d p ∧
        compMap sameSign d p < (pieceLo bp.pieceLen (β₂.2.1 + 1) : ℤ) ∧
        ∀ (D : TwoPartDesign) (ℓ : BpEdge bp → SignedLetter D.S),
          bp.IsAdmissible ℓ →
          ∀ (hp1 : p < bp.chainLen β₁.1)
            (hp2 : (compMap sameSign d p).toNat < bp.chainLen β₂.1),
            ℓ ⟨β₂.1, ⟨(compMap sameSign d p).toNat, hp2⟩⟩ =
              if sameSign then ℓ ⟨β₁.1, ⟨p, hp1⟩⟩
              else invLetter (ℓ ⟨β₁.1, ⟨p, hp1⟩⟩) := by
    obtain ⟨ω₁, ω₂, h1, h2, hj⟩ := he
    rw [← h1, ← h2]
    exact occJoined_constraint_data bp hv hlarge.2.1 hpos hj
  let ss := Classical.choose hdat'
  let h1 := Classical.choose_spec hdat'
  let d := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let pLo := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let pHi := Classical.choose h3
  let h4 := Classical.choose_spec h3
  exact
    { sameSign := ss, d := d, pLo := pLo, pHi := pHi,
      hpLo_ge := h4.1, hp_le := h4.2.1, hpHi_le := h4.2.2.1,
      hlen_ge := h4.2.2.2.1, hd_ne := h4.2.2.2.2.1,
      himg := fun p hp1 hp2 => ⟨(h4.2.2.2.2.2 p hp1 hp2).1, (h4.2.2.2.2.2 p hp1 hp2).2.1⟩,
      hadm := fun D ℓ hadm p hp1 hp2 => (h4.2.2.2.2.2 p hp1 hp2).2.2 D ℓ hadm }

/-- Compatibility of two piece words `v₁, v₂` with a given `EdgeConstraintData`. -/
def EdgeConstraintData.Holds {D : TwoPartDesign} {bp : PatternBlueprint K0 C_nat I L}
    {β₁ β₂ : BpPiece bp} (ed : EdgeConstraintData bp β₁ β₂)
    (v₁ : Fin (bp.pieceLenNat β₁) → SignedLetter D.S)
    (v₂ : Fin (bp.pieceLenNat β₂) → SignedLetter D.S) : Prop :=
  ∀ (p : ℕ) (hp1 : ed.pLo ≤ p) (hp2 : p < ed.pHi),
    let i1 : Fin (bp.pieceLenNat β₁) :=
      ⟨p - pieceLo bp.pieceLen β₁.2.1, by
        unfold PatternBlueprint.pieceLenNat; have := ed.hpLo_ge; have := ed.hpHi_le; omega⟩
    let i2 : Fin (bp.pieceLenNat β₂) :=
      ⟨(compMap ed.sameSign ed.d p).toNat - pieceLo bp.pieceLen β₂.2.1, by
        unfold PatternBlueprint.pieceLenNat
        have hi := ed.himg p hp1 hp2
        omega⟩
    v₂ i2 = if ed.sameSign then v₁ i1 else invLetter (v₁ i1)

/-- Piece words of an admissible labeling satisfy every `EdgeConstraintData`. -/
lemma pieceWord_satisfies_edge {D : TwoPartDesign} {bp : PatternBlueprint K0 C_nat I L}
    (ht : 1 ≤ bp.pieceLen) {ℓ : BpEdge bp → SignedLetter D.S} (hadm : bp.IsAdmissible ℓ)
    {β₁ β₂ : BpPiece bp} (ed : EdgeConstraintData bp β₁ β₂) :
    ed.Holds (pieceWord bp ht ℓ β₁) (pieceWord bp ht ℓ β₂) := by
  intro p hp1 hp2
  unfold pieceWord
  dsimp only
  have hle1 := bp.pieceLo_succ_le_chainLen (by linarith) β₁.1 β₁.2.1 β₁.2.2
  have hle2 := bp.pieceLo_succ_le_chainLen (by linarith) β₂.1 β₂.2.1 β₂.2.2
  have himg := ed.himg p hp1 hp2
  have h1 : pieceLo bp.pieceLen β₁.2.1 + (p - pieceLo bp.pieceLen β₁.2.1) = p := by
    have := ed.hpLo_ge; omega
  have h2 : pieceLo bp.pieceLen β₂.2.1 +
      ((compMap ed.sameSign ed.d p).toNat - pieceLo bp.pieceLen β₂.2.1) =
      (compMap ed.sameSign ed.d p).toNat := by omega
  have he1 : (⟨β₁.1, ⟨pieceLo bp.pieceLen β₁.2.1 + (p - pieceLo bp.pieceLen β₁.2.1),
      by have := ed.hpLo_ge; have := ed.hpHi_le; omega⟩⟩ : BpEdge bp) =
      ⟨β₁.1, ⟨p, by have := ed.hpHi_le; omega⟩⟩ :=
    Sigma.ext rfl (heq_of_eq (Fin.ext h1))
  have he2 : (⟨β₂.1, ⟨pieceLo bp.pieceLen β₂.2.1 +
      ((compMap ed.sameSign ed.d p).toNat - pieceLo bp.pieceLen β₂.2.1),
      by omega⟩⟩ : BpEdge bp) =
      ⟨β₂.1, ⟨(compMap ed.sameSign ed.d p).toNat, by omega⟩⟩ :=
    Sigma.ext rfl (heq_of_eq (Fin.ext h2))
  rw [he1, he2]
  exact ed.hadm D ℓ hadm p hp1 hp2 _ _

/-- Compatible piece assignments on a subset `S ⊆ BpPiece bp`. -/
def IsCompatOn {D : TwoPartDesign} {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L)
    (hv : bp.IsValid C ε) (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    (S : Finset (BpPiece bp))
    (a : ∀ β : S, Fin (bp.pieceLenNat β.1) → SignedLetter D.S) : Prop :=
  (∀ β : S, IsReducedWord (a β)) ∧
  (∀ (β₁ β₂ : S) (he : hasConstraintEdge bp β₁.1 β₂.1),
    (chosenEdgeData bp hv hK0 hQ4 he).Holds (a β₁) (a β₂))

/-- Finset of all compatible piece assignments on `S`. -/
noncomputable def compatSet {D : TwoPartDesign} {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L)
    (hv : bp.IsValid C ε) (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    (S : Finset (BpPiece bp)) :
    Finset (∀ β : S, Fin (bp.pieceLenNat β.1) → SignedLetter D.S) :=
  letI := Classical.decPred (IsCompatOn (D := D) bp hv hK0 hQ4 S)
  Finset.univ.filter (IsCompatOn (D := D) bp hv hK0 hQ4 S)

lemma mem_compatSet {D : TwoPartDesign} {C ε : ℝ} {bp : PatternBlueprint K0 C_nat I L}
    {hv : bp.IsValid C ε} {hK0 : 1 ≤ K0} {hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L}
    {S : Finset (BpPiece bp)} {a : ∀ β : S, Fin (bp.pieceLenNat β.1) → SignedLetter D.S} :
    a ∈ compatSet (D := D) bp hv hK0 hQ4 S ↔ IsCompatOn (D := D) bp hv hK0 hQ4 S a := by
  unfold compatSet
  simp

/-- Per-step propagation branching factor `|T| ^ ⌈κ * t + 1⌉₊`. -/
noncomputable def propBranch (D : TwoPartDesign) (bp : PatternBlueprint K0 C_nat I L) : ℕ :=
  (Fintype.card (SignedLetter D.S)) ^ (Nat.ceil (bp.pieceKappa * bp.pieceLen + 1))

private lemma card_determined_outside {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (P : (α → β) → Prop) [DecidablePred P] (Im : Finset α)
    (hdet : ∀ f g : α → β, P f → P g → (∀ x ∉ Im, f x = g x) → f = g) :
    (Finset.univ.filter P).card ≤ (Fintype.card β) ^ (Fintype.card α - Im.card) := by
  let Free : Finset α := Finset.univ \ Im
  have hFree_card : Free.card = Fintype.card α - Im.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hinj : Set.InjOn (fun (f : α → β) (x : Free) => f x.1)
      ((Finset.univ.filter P : Finset (α → β)) : Set (α → β)) := by
    intro f hf g hg heq
    rw [Finset.mem_coe, Finset.mem_filter] at hf hg
    apply hdet f g hf.2 hg.2
    intro x hx
    exact congrFun heq ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
  calc (Finset.univ.filter P).card
      = ((Finset.univ.filter P).image (fun (f : α → β) (x : Free) => f x.1)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Free → β)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = (Fintype.card β) ^ Free.card := by simp
    _ = (Fintype.card β) ^ (Fintype.card α - Im.card) := by rw [hFree_card]

private lemma crossing_edge_of_reflTransGen {α : Type} (R : α → α → Prop)
    (S : Finset α) {x y : α} (hxy : Relation.ReflTransGen R x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, R u v := by
  induction hxy with
  | refl => exact absurd hx hy
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, hb, c, hy, hbc⟩
    · exact ih hb

private lemma one_step_extend_bound {D : TwoPartDesign} {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    (S : Finset (BpPiece bp)) {β₁ β₂ : BpPiece bp}
    (hβ₁ : β₁ ∈ S) (hβ₂ : β₂ ∉ S) (he : hasConstraintEdge bp β₁ β₂)
    {β₀ : BpPiece bp} (hβ₀ : β₀ ∈ S)
    (v₀ : Fin (bp.pieceLenNat β₀) → SignedLetter D.S) :
    ((compatSet (D := D) bp hv hK0 hQ4 (insert β₂ S)).filter
      (fun a => a ⟨β₀, Finset.mem_insert_of_mem hβ₀⟩ = v₀)).card ≤
    ((compatSet (D := D) bp hv hK0 hQ4 S).filter (fun a => a ⟨β₀, hβ₀⟩ = v₀)).card *
      propBranch D bp := by
  obtain ⟨ht16, _, _, _, _⟩ := bp.pieceLen_large hK0 hQ4
  let S' : Finset (BpPiece bp) := insert β₂ S
  let A_big := (compatSet (D := D) bp hv hK0 hQ4 S').filter
    (fun a => a ⟨β₀, Finset.mem_insert_of_mem hβ₀⟩ = v₀)
  let A_sm := (compatSet (D := D) bp hv hK0 hQ4 S).filter (fun a => a ⟨β₀, hβ₀⟩ = v₀)
  let res : (∀ β : S', Fin (bp.pieceLenNat β.1) → SignedLetter D.S) →
      (∀ β : S, Fin (bp.pieceLenNat β.1) → SignedLetter D.S) :=
    fun a β => a ⟨β.1, Finset.mem_insert_of_mem β.2⟩
  have hmaps : ∀ a ∈ A_big, res a ∈ A_sm := by
    intro a ha
    simp only [A_big, A_sm, Finset.mem_filter, mem_compatSet] at ha ⊢
    refine ⟨⟨fun β => ha.1.1 ⟨β.1, Finset.mem_insert_of_mem β.2⟩,
      fun b1 b2 hedge => ha.1.2 ⟨b1.1, Finset.mem_insert_of_mem b1.2⟩
        ⟨b2.1, Finset.mem_insert_of_mem b2.2⟩ hedge⟩, ha.2⟩
  have hpart : A_big.card = ∑ a0 ∈ A_sm, (A_big.filter (fun a => res a = a0)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ha => ⟨res a, hmaps a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
    · intro a1 _ a2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro a h1 h2; simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  have hfiber : ∀ a0 ∈ A_sm, (A_big.filter (fun a => res a = a0)).card ≤ propBranch D bp := by
    intro a0 _
    let ed := chosenEdgeData bp hv hK0 hQ4 he
    let evalβ₂ : (∀ β : S', Fin (bp.pieceLenNat β.1) → SignedLetter D.S) →
        (Fin (bp.pieceLenNat β₂) → SignedLetter D.S) :=
      fun a => a ⟨β₂, Finset.mem_insert_self _ _⟩
    let P2 : (Fin (bp.pieceLenNat β₂) → SignedLetter D.S) → Prop :=
      fun w => ed.Holds (a0 ⟨β₁, hβ₁⟩) w
    let _ : DecidablePred P2 := Classical.decPred _
    have hinj : Set.InjOn evalβ₂ ((A_big.filter (fun a => res a = a0) : Finset _) : Set _) := by
      intro a1 h1 a2 h2 hw
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      funext ⟨β, hβ⟩
      by_cases hq : β = β₂
      · subst hq; exact hw
      · have hβS : β ∈ S := (Finset.mem_insert.mp hβ).resolve_left hq
        have hr : res a1 = res a2 := h1.2.trans h2.2.symm
        exact congrFun hr ⟨β, hβS⟩
    have hsub : (A_big.filter (fun a => res a = a0)).image evalβ₂ ⊆ Finset.univ.filter P2 := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A_big, mem_compatSet] at ha ⊢
      have hhold := ha.1.1.2 ⟨β₁, Finset.mem_insert_of_mem hβ₁⟩ ⟨β₂, Finset.mem_insert_self _ _⟩ he
      have ha1 : a ⟨β₁, Finset.mem_insert_of_mem hβ₁⟩ = a0 ⟨β₁, hβ₁⟩ :=
        congrFun ha.2 ⟨β₁, hβ₁⟩
      dsimp only [P2, evalβ₂, ed]
      rw [← ha1]
      exact hhold
    let Im : Finset (Fin (bp.pieceLenNat β₂)) :=
      (Finset.Ico ed.pLo ed.pHi).attach.image (fun p =>
        ⟨(compMap ed.sameSign ed.d p.1).toNat - pieceLo bp.pieceLen β₂.2.1, by
          unfold PatternBlueprint.pieceLenNat
          have hi := ed.himg p.1 (Finset.mem_Ico.mp p.2).1 (Finset.mem_Ico.mp p.2).2
          omega⟩)
    have hIm_card : Im.card = ed.pHi - ed.pLo := by
      rw [Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
      intro x y hxy
      have hval : (compMap ed.sameSign ed.d x.1).toNat - pieceLo bp.pieceLen β₂.2.1 =
          (compMap ed.sameSign ed.d y.1).toNat - pieceLo bp.pieceLen β₂.2.1 :=
        congrArg Fin.val hxy
      have hx := ed.himg x.1 (Finset.mem_Ico.mp x.2).1 (Finset.mem_Ico.mp x.2).2
      have hy := ed.himg y.1 (Finset.mem_Ico.mp y.2).1 (Finset.mem_Ico.mp y.2).2
      have hcmp : compMap ed.sameSign ed.d x.1 = compMap ed.sameSign ed.d y.1 := by omega
      unfold compMap at hcmp
      apply Subtype.ext
      cases hss : ed.sameSign <;> simp only [hss, Bool.false_eq_true, ite_false, ite_true] at hcmp <;> omega
    have hdet : ∀ w₁ w₂ : Fin (bp.pieceLenNat β₂) → SignedLetter D.S,
        P2 w₁ → P2 w₂ → (∀ q ∉ Im, w₁ q = w₂ q) → w₁ = w₂ := by
      intro w₁ w₂ hp1 hp2 hfree
      funext q
      by_cases hq : q ∈ Im
      · obtain ⟨p, _, hpq⟩ := Finset.mem_image.mp hq
        have hp_mem := Finset.mem_Ico.mp p.2
        have h1 := hp1 p.1 hp_mem.1 hp_mem.2
        have h2 := hp2 p.1 hp_mem.1 hp_mem.2
        rw [← hpq]
        exact h1.trans h2.symm
      · exact hfree q hq
    have hfree_le : Fintype.card (Fin (bp.pieceLenNat β₂)) - Im.card ≤
        Nat.ceil (bp.pieceKappa * bp.pieceLen + 1) := by
      rw [Fintype.card_fin, hIm_card]
      have hlen_hi := (bp.pieceLenNat_bounds (by linarith) β₂).2
      have hlen_lo := ed.hlen_ge
      have hceil : bp.pieceKappa * bp.pieceLen + 1 ≤
          (Nat.ceil (bp.pieceKappa * bp.pieceLen + 1) : ℝ) := Nat.le_ceil _
      have hreal : ((bp.pieceLenNat β₂ - (ed.pHi - ed.pLo) : ℕ) : ℝ) ≤
          (Nat.ceil (bp.pieceKappa * bp.pieceLen + 1) : ℝ) := by
        by_cases hle : ed.pHi - ed.pLo ≤ bp.pieceLenNat β₂
        · rw [Nat.cast_sub hle]; linarith
        · have : bp.pieceLenNat β₂ - (ed.pHi - ed.pLo) = 0 := by omega
          rw [this, Nat.cast_zero]; exact Nat.cast_nonneg _
      exact_mod_cast hreal
    calc (A_big.filter (fun a => res a = a0)).card
        = ((A_big.filter (fun a => res a = a0)).image evalβ₂).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter P2).card := Finset.card_le_card hsub
      _ ≤ (Fintype.card (SignedLetter D.S)) ^ (Fintype.card (Fin (bp.pieceLenNat β₂)) - Im.card) :=
          card_determined_outside P2 Im hdet
      _ ≤ propBranch D bp :=
          Nat.pow_le_pow_right (by have := card_signedLetter_ge_five D; omega) hfree_le
  calc ∑ a0 ∈ A_sm, (A_big.filter (fun a => res a = a0)).card
      ≤ ∑ _a0 ∈ A_sm, propBranch D bp := Finset.sum_le_sum hfiber
    _ = A_sm.card * propBranch D bp := by rw [Finset.sum_const, smul_eq_mul]

/-- Propagation lemma part (a) (`lem:propagation(a)`): fixing `v₀` on `β₀ ∈ U` leaves at most
    `(propBranch D bp) ^ (U.card - 1)` compatible assignments on component `U`. -/
lemma propagation_extend {D : TwoPartDesign} {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    {U : Finset (BpPiece bp)} (hU : U ∈ allComps bp)
    {β₀ : BpPiece bp} (hβ₀ : β₀ ∈ U)
    (v₀ : Fin (bp.pieceLenNat β₀) → SignedLetter D.S) :
    ((compatSet (D := D) bp hv hK0 hQ4 U).filter (fun a => a ⟨β₀, hβ₀⟩ = v₀)).card ≤
      (propBranch D bp) ^ (U.card - 1) := by
  obtain ⟨ht16, _, hover, _, _⟩ := bp.pieceLen_large hK0 hQ4
  have hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen := by linarith
  have hind : ∀ (n : ℕ) (S : Finset (BpPiece bp)) (hSU : S ⊆ U) (hβ₀S : β₀ ∈ S),
      (U \ S).card = n →
      ((compatSet (D := D) bp hv hK0 hQ4 U).filter (fun a => a ⟨β₀, hβ₀⟩ = v₀)).card ≤
      ((compatSet (D := D) bp hv hK0 hQ4 S).filter (fun a => a ⟨β₀, hβ₀S⟩ = v₀)).card *
        (propBranch D bp) ^ n := by
    intro n
    induction n with
    | zero =>
      intro S hSU hβ₀S h0
      have hEq : S = U := by
        apply Finset.Subset.antisymm hSU
        intro x hx
        by_contra hnot
        have hmem : x ∈ U \ S := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
        have hpos' : 0 < (U \ S).card := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      subst hEq
      simp
    | succ n ih =>
      intro S hSU hβ₀S hcard
      have hne : (U \ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := hne
      have hyU := (Finset.mem_sdiff.mp hy).1
      have hyS := (Finset.mem_sdiff.mp hy).2
      have hpath := allComps_sameComp hpos hU hβ₀ hyU
      obtain ⟨β₁, hβ₁S, β₂, hβ₂nS, hedge⟩ := crossing_edge_of_reflTransGen _ S hpath hβ₀S hyS
      have hβ₂U : β₂ ∈ U := allComps_edge_closed hU (hSU hβ₁S) hedge
      have hSU' : insert β₂ S ⊆ U := Finset.insert_subset hβ₂U hSU
      have hcard' : (U \ insert β₂ S).card = n := by
        have h1 : U \ insert β₂ S = (U \ S).erase β₂ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hβ₂U, hβ₂nS⟩)]
        omega
      have hih := ih (insert β₂ S) hSU' (Finset.mem_insert_of_mem hβ₀S) hcard'
      have hstep := one_step_extend_bound (D := D) bp hv hK0 hQ4 S hβ₁S hβ₂nS hedge hβ₀S v₀
      calc ((compatSet (D := D) bp hv hK0 hQ4 U).filter (fun a => a ⟨β₀, hβ₀⟩ = v₀)).card
          ≤ ((compatSet (D := D) bp hv hK0 hQ4 (insert β₂ S)).filter
              (fun a => a ⟨β₀, Finset.mem_insert_of_mem hβ₀S⟩ = v₀)).card * (propBranch D bp) ^ n := hih
        _ ≤ (((compatSet (D := D) bp hv hK0 hQ4 S).filter (fun a => a ⟨β₀, hβ₀S⟩ = v₀)).card *
              propBranch D bp) * (propBranch D bp) ^ n := Nat.mul_le_mul_right _ hstep
        _ = ((compatSet (D := D) bp hv hK0 hQ4 S).filter (fun a => a ⟨β₀, hβ₀S⟩ = v₀)).card *
              (propBranch D bp) ^ (n + 1) := by ring
  have hsingle_sub : ({β₀} : Finset (BpPiece bp)) ⊆ U := Finset.singleton_subset_iff.mpr hβ₀
  have hsingle_card : (U \ {β₀}).card = U.card - 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsingle_sub, Finset.card_singleton]
  have h1 := hind (U.card - 1) {β₀} hsingle_sub (Finset.mem_singleton_self β₀) hsingle_card
  have hle1 : ((compatSet (D := D) bp hv hK0 hQ4 {β₀}).filter
      (fun a => a ⟨β₀, Finset.mem_singleton_self β₀⟩ = v₀)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a1 h1 a2 h2
    simp only [Finset.mem_filter] at h1 h2
    funext ⟨β, hβ⟩
    have hq : β = β₀ := Finset.mem_singleton.mp hβ
    subst hq
    exact h1.2.trans h2.2.symm
  calc ((compatSet (D := D) bp hv hK0 hQ4 U).filter (fun a => a ⟨β₀, hβ₀⟩ = v₀)).card
      ≤ ((compatSet (D := D) bp hv hK0 hQ4 {β₀}).filter
          (fun a => a ⟨β₀, Finset.mem_singleton_self β₀⟩ = v₀)).card *
          (propBranch D bp) ^ (U.card - 1) := h1
    _ ≤ 1 * (propBranch D bp) ^ (U.card - 1) := Nat.mul_le_mul_right _ hle1
    _ = (propBranch D bp) ^ (U.card - 1) := one_mul _

/-- Propagation lemma part (b) (`lem:propagation(b)`): a component `U` containing a loop has
    at most `(propBranch D bp) ^ U.card` compatible assignments in total. -/
lemma propagation_loop {D : TwoPartDesign} {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    {U : Finset (BpPiece bp)} (hU : U ∈ allComps bp) (hloop : compHasLoop bp U) :
    (compatSet (D := D) bp hv hK0 hQ4 U).card ≤ (propBranch D bp) ^ U.card := by
  obtain ⟨ht16, _, hover, _, _⟩ := bp.pieceLen_large hK0 hQ4
  rcases hloop with ⟨β, hβU, hβloop⟩
  let ed := chosenEdgeData bp hv hK0 hQ4 hβloop
  let lo := pieceLo bp.pieceLen β.2.1
  let hi := pieceLo bp.pieceLen (β.2.1 + 1)
  let h := bp.pieceLenNat β
  have hh_def : h = hi - lo := rfl
  have hlo_le_hi : lo ≤ hi := pieceLo_mono (by linarith) (Nat.le_succ β.2.1)
  let P_β : (Fin h → SignedLetter D.S) → Prop := fun w => IsReducedWord w ∧ ed.Holds w w
  let _ : DecidablePred P_β := Classical.decPred _
  -- Step 1: Bound `(Finset.univ.filter P_β).card ≤ propBranch D bp`
  have hβ_bound : (Finset.univ.filter P_β).card ≤ propBranch D bp := by
    cases hss : ed.sameSign
    · -- Case `σ = -1`: ZERO compatible words on `β`!
      have hempty : Finset.univ.filter P_β = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_β] at hw
        rcases hw with ⟨hred, hhold⟩
        have hlen_hi := (bp.pieceLenNat_bounds (by linarith) β).2
        have h2gt : (h : ℝ) < 2 * ((ed.pHi - ed.pLo : ℕ) : ℝ) := by
          have := ed.hlen_ge; linarith
        have h2gt_n : h < 2 * (ed.pHi - ed.pLo) := by exact_mod_cast h2gt
        have hp_lt : ed.pLo < ed.pHi := by omega
        -- Check `d - 1 - p ∈ [lo, hi)` for `p ∈ [pLo, pHi)`
        have himg_lo := ed.himg ed.pLo le_rfl hp_lt
        have himg_hi := ed.himg (ed.pHi - 1) (by omega) (by omega)
        unfold compMap at himg_lo himg_hi
        simp only [hss, Bool.false_eq_true, ite_false] at himg_lo himg_hi
        -- Define `M_lo, M_hi : ℤ`
        let M_lo : ℤ := max (ed.pLo : ℤ) (ed.d - (ed.pHi : ℤ))
        let M_hi : ℤ := min (ed.pHi : ℤ) (ed.d - (ed.pLo : ℤ))
        have hM_sum : M_lo + M_hi = ed.d := by
          dsimp only [M_lo, M_hi]
          by_cases hc : (ed.pLo : ℤ) ≤ ed.d - (ed.pHi : ℤ)
          · rw [max_eq_right hc, min_eq_left (by omega)]; ring
          · rw [max_eq_left (by omega), min_eq_right (by omega)]; ring
        have hM_lt : M_lo < M_hi := by
          have hlo1 : (lo : ℤ) ≤ (ed.pLo : ℤ) := by exact_mod_cast ed.hpLo_ge
          have hhi1 : (ed.pHi : ℤ) ≤ (hi : ℤ) := by exact_mod_cast ed.hpHi_le
          dsimp only [M_lo, M_hi]
          omega
        by_cases hodd : ed.d % 2 = 1
        · -- `d = 2 * m + 1`: `m ∈ [M_lo, M_hi)`, so `m ∈ [pLo, pHi)` and `d - 1 - m = m`
          let m_z : ℤ := ed.d / 2
          have hm_eq : ed.d = 2 * m_z + 1 := by omega
          have hm_lo : (ed.pLo : ℤ) ≤ m_z := by dsimp only [M_lo, M_hi] at hM_sum hM_lt; omega
          have hm_hi : m_z < (ed.pHi : ℤ) := by dsimp only [M_lo, M_hi] at hM_sum hM_lt; omega
          let m : ℕ := m_z.toNat
          have hm_cast : (m : ℤ) = m_z := Int.toNat_of_nonneg (by omega)
          have hstep := hhold m (by omega) (by omega)
          simp only [hss, Bool.false_eq_true, ite_false] at hstep
          have hcmp_eq : (compMap false ed.d m).toNat = m := by
            unfold compMap; simp only [Bool.false_eq_true, ite_false]; omega
          have hfin : (⟨(compMap false ed.d m).toNat - pieceLo bp.pieceLen β.2.1, by
              dsimp only [h, PatternBlueprint.pieceLenNat]
              have := ed.himg m (by omega) (by omega); unfold compMap at this
              simp only [hss, Bool.false_eq_true, ite_false] at this; omega⟩ : Fin h) =
              ⟨m - pieceLo bp.pieceLen β.2.1, by
                dsimp only [h, PatternBlueprint.pieceLenNat]
                have := ed.hpLo_ge; have := ed.hpHi_le; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin] at hstep
          exact invLetter_ne_self _ hstep.symm
        · -- `d = 2 * m`: `m - 1, m ∈ [M_lo, M_hi)`, so `m - 1 ∈ [pLo, pHi)` and `d - 1 - (m - 1) = m`
          let m_z : ℤ := ed.d / 2
          have hm_eq : ed.d = 2 * m_z := by omega
          have hm_lo : (ed.pLo : ℤ) ≤ m_z - 1 := by dsimp only [M_lo, M_hi] at hM_sum hM_lt; omega
          have hm_hi : m_z < (ed.pHi : ℤ) := by dsimp only [M_lo, M_hi] at hM_sum hM_lt; omega
          let m1 : ℕ := (m_z - 1).toNat
          have hm1_cast : (m1 : ℤ) = m_z - 1 := Int.toNat_of_nonneg (by omega)
          have hstep := hhold m1 (by omega) (by omega)
          simp only [hss, Bool.false_eq_true, ite_false] at hstep
          have hcmp_eq : (compMap false ed.d m1).toNat = m1 + 1 := by
            unfold compMap; simp only [Bool.false_eq_true, ite_false]; omega
          have hlt_h : (m1 - lo) + 1 < h := by
            have := ed.hpLo_ge; have := ed.hpHi_le; omega
          have hfin : (⟨(compMap false ed.d m1).toNat - pieceLo bp.pieceLen β.2.1, by
              dsimp only [h, PatternBlueprint.pieceLenNat]
              have := ed.himg m1 (by omega) (by omega); unfold compMap at this
              simp only [hss, Bool.false_eq_true, ite_false] at this; omega⟩ : Fin h) =
              ⟨(m1 - lo) + 1, hlt_h⟩ :=
            Fin.ext (by dsimp only [lo]; have := ed.hpLo_ge; omega)
          have hfin2 : (⟨m1 - pieceLo bp.pieceLen β.2.1, by
              dsimp only [h, PatternBlueprint.pieceLenNat]
              have := ed.hpLo_ge; have := ed.hpHi_le; omega⟩ : Fin h) =
              ⟨m1 - lo, Nat.lt_of_succ_lt hlt_h⟩ :=
            Fin.ext rfl
          rw [hfin, hfin2] at hstep
          exact hred (m1 - lo) hlt_h hstep
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · -- Case `σ = +1`: `d ≠ 0`, periodic shift determines `w` outside a free set of size `h - (pHi - pLo)`
      have hd_ne : ed.d ≠ 0 := ed.hd_ne ⟨rfl, hss⟩
      let Im : Finset (Fin h) :=
        (Finset.Ico ed.pLo ed.pHi).attach.image (fun p =>
          ⟨(compMap ed.sameSign ed.d p.1).toNat - lo, by
            have hi' := ed.himg p.1 (Finset.mem_Ico.mp p.2).1 (Finset.mem_Ico.mp p.2).2
            omega⟩)
      have hIm_card : Im.card = ed.pHi - ed.pLo := by
        rw [Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
        intro x y hxy
        have hval : (compMap ed.sameSign ed.d x.1).toNat - lo =
            (compMap ed.sameSign ed.d y.1).toNat - lo := congrArg Fin.val hxy
        have hx := ed.himg x.1 (Finset.mem_Ico.mp x.2).1 (Finset.mem_Ico.mp x.2).2
        have hy := ed.himg y.1 (Finset.mem_Ico.mp y.2).1 (Finset.mem_Ico.mp y.2).2
        have hcmp : compMap ed.sameSign ed.d x.1 = compMap ed.sameSign ed.d y.1 := by omega
        unfold compMap at hcmp; simp only [hss, ite_true] at hcmp
        exact Subtype.ext (by omega)
      have hdet : ∀ w₁ w₂ : Fin h → SignedLetter D.S,
          P_β w₁ → P_β w₂ → (∀ q ∉ Im, w₁ q = w₂ q) → w₁ = w₂ := by
        intro w₁ w₂ hp1 hp2 hfree
        by_cases hd_pos : 0 < ed.d
        · -- Strong upward induction on `q.1`
          have hind_up : ∀ (n : ℕ) (hn : n < h), w₁ ⟨n, hn⟩ = w₂ ⟨n, hn⟩ := by
            intro n
            induction n using Nat.strong_induction_on with
            | ind n ih =>
              intro hn
              by_cases hq : (⟨n, hn⟩ : Fin h) ∈ Im
              · obtain ⟨p, _, hpq⟩ := Finset.mem_image.mp hq
                have hp_mem := Finset.mem_Ico.mp p.2
                have himg := ed.himg p.1 hp_mem.1 hp_mem.2
                have hcmp : compMap ed.sameSign ed.d p.1 = (p.1 : ℤ) + ed.d := by
                  unfold compMap; simp [hss]
                have hn_eq : n = (compMap ed.sameSign ed.d p.1).toNat - lo :=
                  (congrArg Fin.val hpq).symm
                have hp_lt_n : p.1 - lo < n := by
                  have := ed.hpLo_ge; omega
                have h1 := hp1.2 p.1 hp_mem.1 hp_mem.2
                have h2 := hp2.2 p.1 hp_mem.1 hp_mem.2
                simp only [hss, ite_true] at h1 h2
                rw [← hpq]
                simp only [hss, lo]
                rw [h1, h2]
                exact ih (p.1 - lo) hp_lt_n _
              · exact hfree ⟨n, hn⟩ hq
          funext q; exact hind_up q.1 q.2
        · -- `ed.d < 0`: strong downward induction on `h - 1 - q.1`
          have hd_neg : ed.d < 0 := by omega
          have hind_dn : ∀ (k : ℕ) (n : ℕ) (hn : n < h), h - 1 - n = k →
              w₁ ⟨n, hn⟩ = w₂ ⟨n, hn⟩ := by
            intro k
            induction k using Nat.strong_induction_on with
            | ind k ih =>
              intro n hn hkn
              by_cases hq : (⟨n, hn⟩ : Fin h) ∈ Im
              · obtain ⟨p, _, hpq⟩ := Finset.mem_image.mp hq
                have hp_mem := Finset.mem_Ico.mp p.2
                have himg := ed.himg p.1 hp_mem.1 hp_mem.2
                have hcmp : compMap ed.sameSign ed.d p.1 = (p.1 : ℤ) + ed.d := by
                  unfold compMap; simp [hss]
                have hn_eq : n = (compMap ed.sameSign ed.d p.1).toNat - lo :=
                  (congrArg Fin.val hpq).symm
                have hn_lt_p : n < p.1 - lo := by
                  have := ed.hpLo_ge; omega
                have h1 := hp1.2 p.1 hp_mem.1 hp_mem.2
                have h2 := hp2.2 p.1 hp_mem.1 hp_mem.2
                simp only [hss, ite_true] at h1 h2
                rw [← hpq]
                simp only [hss, lo]
                rw [h1, h2]
                have hp_lt_h : p.1 - lo < h := by
                  dsimp only [h, PatternBlueprint.pieceLenNat, lo]
                  have := ed.hpLo_ge; have := ed.hpHi_le; omega
                exact ih (h - 1 - (p.1 - lo)) (by omega) (p.1 - lo) hp_lt_h rfl
              · exact hfree ⟨n, hn⟩ hq
          funext q; exact hind_dn (h - 1 - q.1) q.1 q.2 rfl
      have hfree_le : Fintype.card (Fin h) - Im.card ≤
          Nat.ceil (bp.pieceKappa * bp.pieceLen + 1) := by
        rw [Fintype.card_fin, hIm_card]
        have hlen_hi := (bp.pieceLenNat_bounds (by linarith) β).2
        have hlen_lo := ed.hlen_ge
        have hceil : bp.pieceKappa * bp.pieceLen + 1 ≤
            (Nat.ceil (bp.pieceKappa * bp.pieceLen + 1) : ℝ) := Nat.le_ceil _
        have hreal : ((h - (ed.pHi - ed.pLo) : ℕ) : ℝ) ≤
            (Nat.ceil (bp.pieceKappa * bp.pieceLen + 1) : ℝ) := by
          by_cases hle : ed.pHi - ed.pLo ≤ h
          · rw [Nat.cast_sub hle]; linarith
          · have : h - (ed.pHi - ed.pLo) = 0 := by omega
            rw [this, Nat.cast_zero]; exact Nat.cast_nonneg _
        exact_mod_cast hreal
      calc (Finset.univ.filter P_β).card
          ≤ (Fintype.card (SignedLetter D.S)) ^ (Fintype.card (Fin h) - Im.card) :=
            card_determined_outside P_β Im hdet
        _ ≤ propBranch D bp :=
            Nat.pow_le_pow_right (by have := card_signedLetter_ge_five D; omega) hfree_le
  -- Step 2: Partition `compatSet U` by `a ⟨β, hβU⟩` and apply `propagation_extend`
  have hpart : (compatSet (D := D) bp hv hK0 hQ4 U).card =
      ∑ v ∈ Finset.univ.filter P_β,
        ((compatSet (D := D) bp hv hK0 hQ4 U).filter (fun a => a ⟨β, hβU⟩ = v)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ha
        have ha' := mem_compatSet.mp ha
        exact ⟨a ⟨β, hβU⟩, ⟨ha'.1 ⟨β, hβU⟩, ha'.2 ⟨β, hβU⟩ ⟨β, hβU⟩ hβloop⟩, ha, rfl⟩
      · rintro ⟨_, _, ha, _⟩; exact ha
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro a h1 h2; simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨β, hβU⟩
  calc ∑ v ∈ Finset.univ.filter P_β,
        ((compatSet (D := D) bp hv hK0 hQ4 U).filter (fun a => a ⟨β, hβU⟩ = v)).card
      ≤ ∑ _v ∈ Finset.univ.filter P_β, (propBranch D bp) ^ (U.card - 1) :=
        Finset.sum_le_sum (fun v _ => propagation_extend (D := D) bp hv hK0 hQ4 hU hβU v)
    _ = (Finset.univ.filter P_β).card * (propBranch D bp) ^ (U.card - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ propBranch D bp * (propBranch D bp) ^ (U.card - 1) :=
        Nat.mul_le_mul_right _ hβ_bound
    _ = (propBranch D bp) ^ U.card := by
        rw [← pow_succ', Nat.sub_add_cancel hUpos]

end Propagation

section WeightBinsAndPatterns

variable {K0 C_nat I L : ℕ}

/-- Weight bin index `⌊-log(P(w))⌋₊` of a word `w`. -/
noncomputable def weightBin (D : TwoPartDesign) {h : ℕ} (w : Fin h → SignedLetter D.S) : ℕ :=
  Nat.floor (-Real.log (wordWeight D.wMat w))

lemma wordWeight_pos_of_reduced (D : TwoPartDesign) {h : ℕ}
    {w : Fin h → SignedLetter D.S} (hred : IsReducedWord w) :
    D.wMin ^ (h - 1) ≤ wordWeight D.wMat w ∧ 0 < wordWeight D.wMat w := by
  unfold wordWeight
  have hle : D.wMin ^ (h - 1) ≤
      ∏ i : Fin (h - 1), D.wMat (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) := by
    have hconst : D.wMin ^ (h - 1) = ∏ _i : Fin (h - 1), D.wMin := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    exact finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => le_of_lt D.hwMin_pos)
      (fun i _ => D.hwMin_le _ _ (hred i.1 (by omega)))
  exact ⟨hle, lt_of_lt_of_le (pow_pos D.hwMin_pos _) hle⟩

lemma wordWeight_le_one (D : TwoPartDesign) {h : ℕ} (w : Fin h → SignedLetter D.S) :
    wordWeight D.wMat w ≤ 1 := by
  unfold wordWeight
  have h1 : (1 : ℝ) = ∏ _i : Fin (h - 1), (1 : ℝ) := by simp
  rw [h1]
  exact finset_prod_le_prod_nonneg Finset.univ _ _ (fun i _ => D.wMat_nonneg _ _)
    (fun i _ => D.wMat_le_one _ _)

lemma wordWeight_le_exp_neg_bin (D : TwoPartDesign) {h : ℕ}
    {w : Fin h → SignedLetter D.S} (hred : IsReducedWord w) :
    wordWeight D.wMat w ≤ Real.exp (-(weightBin D w : ℝ)) := by
  have hpos := (wordWeight_pos_of_reduced D hred).2
  have hle1 := wordWeight_le_one D w
  have hnn : 0 ≤ -Real.log (wordWeight D.wMat w) := by
    have := Real.log_nonpos (le_of_lt hpos) hle1; linarith
  have hfl : (weightBin D w : ℝ) ≤ -Real.log (wordWeight D.wMat w) := Nat.floor_le hnn
  calc wordWeight D.wMat w
      = Real.exp (Real.log (wordWeight D.wMat w)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (-(weightBin D w : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- Weight bins lemma (`lem:bins`): bin bounds and bin size bound for words of length
    `h ∈ (t - 1, t + 1)`. -/
lemma weight_bins_bound (D : TwoPartDesign) {t : ℝ} {h : ℕ}
    (ht_h0 : (D.h0 : ℝ) + 1 ≤ t) (ht_δ : 2 + 2 / D.δ ≤ t) (ht_8 : 8 ≤ t)
    (hh_lo : t - 1 < (h : ℝ)) (hh_hi : (h : ℝ) < t + 1) :
    (∀ w : Fin h → SignedLetter D.S, IsReducedWord w →
      D.δ * t / 2 ≤ (weightBin D w : ℝ) ∧
      (weightBin D w : ℝ) ≤ t * Real.log (1 / D.wMin)) ∧
    (∀ (d : ℕ) [DecidablePred (fun w : Fin h → SignedLetter D.S =>
        IsReducedWord w ∧ weightBin D w = d)],
      ((Finset.univ.filter (fun w : Fin h → SignedLetter D.S =>
        IsReducedWord w ∧ weightBin D w = d)).card : ℝ) ≤
        Real.exp (2 * (d : ℝ) - D.δ * t)) := by
  have hh0_le : D.h0 ≤ h := by
    have : (D.h0 : ℝ) < (h : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast this)
  have hdecay := D.wordWeight_sq_sum_le h hh0_le
  have hδt : 2 * D.δ + 2 ≤ D.δ * t := by
    have hmul := mul_le_mul_of_nonneg_left ht_δ (le_of_lt D.hδ_pos)
    have hne : D.δ ≠ 0 := ne_of_gt D.hδ_pos
    have : D.δ * (2 + 2 / D.δ) = 2 * D.δ + 2 := by field_simp
    linarith
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) < (h : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast this)
  constructor
  · intro w hred
    obtain ⟨hwMin_le, hw_pos⟩ := wordWeight_pos_of_reduced D hred
    have hw_le1 := wordWeight_le_one D w
    have hnn : 0 ≤ -Real.log (wordWeight D.wMat w) := by
      have := Real.log_nonpos (le_of_lt hw_pos) hw_le1; linarith
    have hsq_le : (wordWeight D.wMat w) ^ 2 ≤ Real.exp (-2 * D.δ * (h : ℝ)) := by
      calc (wordWeight D.wMat w) ^ 2
          ≤ ∑ v : Fin h → SignedLetter D.S, (wordWeight D.wMat v) ^ 2 :=
            Finset.single_le_sum (f := fun v : Fin h → SignedLetter D.S => (wordWeight D.wMat v) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ w)
        _ ≤ Real.exp (-2 * D.δ * (h : ℝ)) := hdecay
    have hlog_sq : Real.log ((wordWeight D.wMat w) ^ 2) ≤ -2 * D.δ * (h : ℝ) := by
      calc Real.log ((wordWeight D.wMat w) ^ 2)
          ≤ Real.log (Real.exp (-2 * D.δ * (h : ℝ))) :=
            Real.log_le_log (sq_pos_of_pos hw_pos) hsq_le
        _ = -2 * D.δ * (h : ℝ) := Real.log_exp _
    rw [Real.log_pow] at hlog_sq
    push_cast at hlog_sq
    have hneg_ge : D.δ * (h : ℝ) ≤ -Real.log (wordWeight D.wMat w) := by linarith
    have hfl_gt : -Real.log (wordWeight D.wMat w) < (weightBin D w : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hlo_bin : D.δ * t / 2 ≤ (weightBin D w : ℝ) := by
      have : D.δ * (t - 1) < D.δ * (h : ℝ) := mul_lt_mul_of_pos_left hh_lo D.hδ_pos
      linarith
    have hlog_wMin : Real.log (D.wMin ^ (h - 1)) ≤ Real.log (wordWeight D.wMat w) :=
      Real.log_le_log (pow_pos D.hwMin_pos _) hwMin_le
    rw [Real.log_pow] at hlog_wMin
    have hhi_bin : (weightBin D w : ℝ) ≤ t * Real.log (1 / D.wMin) := by
      have hfl_le : (weightBin D w : ℝ) ≤ -Real.log (wordWeight D.wMat w) := Nat.floor_le hnn
      have hlog_inv : -Real.log D.wMin = Real.log (1 / D.wMin) := by
        rw [one_div, Real.log_inv]
      have hhm1 : ((h - 1 : ℕ) : ℝ) ≤ t := by
        rw [Nat.cast_sub hh1, Nat.cast_one]; linarith
      calc (weightBin D w : ℝ)
          ≤ -Real.log (wordWeight D.wMat w) := hfl_le
        _ ≤ -(((h - 1 : ℕ) : ℝ) * Real.log D.wMin) := by linarith
        _ = ((h - 1 : ℕ) : ℝ) * Real.log (1 / D.wMin) := by rw [← hlog_inv]; ring
        _ ≤ t * Real.log (1 / D.wMin) :=
            mul_le_mul_of_nonneg_right hhm1 (log_inv_wMin_nonneg D)
    exact ⟨hlo_bin, hhi_bin⟩
  · intro d _
    let Bin := Finset.univ.filter (fun w : Fin h → SignedLetter D.S =>
      IsReducedWord w ∧ weightBin D w = d)
    have hper : ∀ w ∈ Bin, Real.exp (-2 * (d : ℝ) - 2) ≤ (wordWeight D.wMat w) ^ 2 := by
      intro w hw
      have ⟨hred, hbin⟩ := (Finset.mem_filter.mp hw).2
      have hw_pos := (wordWeight_pos_of_reduced D hred).2
      have hlt : -Real.log (wordWeight D.wMat w) < (d : ℝ) + 1 := by
        rw [← hbin]; exact Nat.lt_floor_add_one _
      have hw_gt : Real.exp (-(d : ℝ) - 1) ≤ wordWeight D.wMat w := by
        calc Real.exp (-(d : ℝ) - 1)
            ≤ Real.exp (Real.log (wordWeight D.wMat w)) := Real.exp_le_exp.mpr (by linarith)
          _ = wordWeight D.wMat w := Real.exp_log hw_pos
      calc Real.exp (-2 * (d : ℝ) - 2)
          = (Real.exp (-(d : ℝ) - 1)) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
        _ ≤ (wordWeight D.wMat w) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hw_gt 2
    have hsum_le : (Bin.card : ℝ) * Real.exp (-2 * (d : ℝ) - 2) ≤ Real.exp (-2 * D.δ * (h : ℝ)) := by
      calc (Bin.card : ℝ) * Real.exp (-2 * (d : ℝ) - 2)
          = ∑ _w ∈ Bin, Real.exp (-2 * (d : ℝ) - 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ Bin, (wordWeight D.wMat w) ^ 2 := Finset.sum_le_sum hper
        _ ≤ ∑ w : Fin h → SignedLetter D.S, (wordWeight D.wMat w) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
        _ ≤ Real.exp (-2 * D.δ * (h : ℝ)) := hdecay
    have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt (Real.exp_pos (2 * (d : ℝ) + 2)))
    have hcancel : Real.exp (-2 * (d : ℝ) - 2) * Real.exp (2 * (d : ℝ) + 2) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    have hlhs : (Bin.card : ℝ) * Real.exp (-2 * (d : ℝ) - 2) * Real.exp (2 * (d : ℝ) + 2) =
        (Bin.card : ℝ) := by rw [mul_assoc, hcancel, mul_one]
    rw [hlhs, ← Real.exp_add] at hmul
    refine le_trans hmul (Real.exp_le_exp.mpr ?_)
    have : 2 * D.δ * (t - 1) < 2 * D.δ * (h : ℝ) :=
      mul_lt_mul_of_pos_left hh_lo (by linarith [D.hδ_pos])
    linarith

/-- Upper bound `⌊L * log(1 / wMin)⌋₊ + 1` on piece weight bin indices at scale `L`. -/
noncomputable def dBinMax (D : TwoPartDesign) (L : ℕ) : ℕ :=
  Nat.floor ((L : ℝ) * Real.log (1 / D.wMin)) + 1

/-- A weighted pattern: a blueprint `bp` together with a target weight bin for each piece. -/
structure WeightedPattern (D : TwoPartDesign) (K0 C_nat I L : ℕ) where
  bp : PatternBlueprint K0 C_nat I L
  dBin : BpPiece bp → Fin (dBinMax D L)

/-- Validity of a weighted pattern: `bp.IsValid C ε` and every bin lies in `[δ*t/2, t*log(1/wMin)]`. -/
def WeightedPattern.IsValid {D : TwoPartDesign}
    (wp : WeightedPattern D K0 C_nat I L) (C ε : ℝ) : Prop :=
  wp.bp.IsValid C ε ∧
  ∀ β : BpPiece wp.bp,
    D.δ * wp.bp.pieceLen / 2 ≤ ((wp.dBin β).1 : ℝ) ∧
    ((wp.dBin β).1 : ℝ) ≤ wp.bp.pieceLen * Real.log (1 / D.wMin)

/-- Number of possible weight-bin assignments on a fixed valid `bp`. -/
lemma card_dBin_le {D : TwoPartDesign} {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L) :
    (Fintype.card (BpPiece bp → Fin (dBinMax D L)) : ℝ) ≤
      (dBinMax D L : ℝ) ^ (2 * C * Real.sqrt (L : ℝ)) := by
  obtain ⟨ht16, ht8, _, _, _⟩ := bp.pieceLen_large hK0 hQ4
  have hL_pos : 1 ≤ L := by
    have hQ1 : 1 ≤ dirichletQ (k0Const K0 C_nat I) L := by omega
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0; unfold dirichletQ at hQ1
    have hk0 : 0 < 2 * (k0Const K0 C_nat I : ℝ) + 2 := by positivity
    rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt (one_div_pos.mpr hk0)), Nat.floor_zero] at hQ1
    omega
  have hsqrt_le : Real.sqrt (L : ℝ) ≤ bp.pieceLen := (bp.pieceLen_spec (by omega) hL_pos).1
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hL_pos)
  have hpieces_le : (Fintype.card (BpPiece bp) : ℝ) ≤ 2 * C * Real.sqrt (L : ℝ) := by
    have h1 : (Fintype.card (BpPiece bp) : ℝ) ≤ (Fintype.card (BpOcc bp) : ℝ) := by
      exact_mod_cast bp.card_piece_le_card_occ hv
    have h2 := bp.card_occ_le hv ht8
    have hC_nn : 0 ≤ C := by
      have hH_ge := hv.totalLen_ge
      have hH_le := hv.totalLen_le
      have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      have hH_r : (L : ℝ) ≤ (bp.totalLen : ℝ) := by exact_mod_cast hH_ge
      nlinarith
    have hdiv : 2 * C * (L : ℝ) / bp.pieceLen ≤ 2 * C * (L : ℝ) / Real.sqrt (L : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
    have hsimp : 2 * C * (L : ℝ) / Real.sqrt (L : ℝ) = 2 * C * Real.sqrt (L : ℝ) := by
      have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg L)
      have hne : Real.sqrt (L : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
      field_simp
      rw [sq, hsq]
    linarith
  have hd_ge1 : (1 : ℝ) ≤ (dBinMax D L : ℝ) := by
    unfold dBinMax; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor ((L : ℝ) * Real.log (1 / D.wMin)))]
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hd_ge1 hpieces_le

end WeightBinsAndPatterns

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound
