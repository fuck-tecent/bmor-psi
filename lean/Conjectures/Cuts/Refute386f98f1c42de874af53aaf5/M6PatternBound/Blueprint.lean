import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core

/-!
# M6 Submodule 1: Constants, Canonical Pattern Blueprints, Counting, and Vertex Budget

Defines:
- Quantitative constants (`chosenEps`, `qBound`, `s0Const`, `jMaxConst`, `T0Const`, `k0Const`)
- Canonical `Fin`-indexed `PatternBlueprint` and `PatternBlueprint.IsValid`
- Finite cardinality upper bound for `PatternBlueprint` (`card_patternBlueprint_le`)
- Multi-stage subgraphs `stageEdges`, `stageVerts` and the vertex budget lemma (`vertex_budget`)
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section Constants

/-- Every two-part design has at least 5 signed letters. -/
lemma card_signedLetter_ge_five (D : TwoPartDesign) :
    5 ≤ Fintype.card (SignedLetter D.S) := by
  have hdeg : D.dMin ≤ (D.linkA 0 (D.xA 0)).card := (D.degA 0 (D.xA 0)).1
  have hle : (D.linkA 0 (D.xA 0)).card ≤ Fintype.card (SignedLetter D.S) :=
    Finset.card_le_univ _
  exact le_trans D.hdMin (le_trans hdeg hle)

/-- Minimum off-diagonal turn weight satisfies `D.wMin ≤ 1`. -/
lemma wMin_le_one (D : TwoPartDesign) : D.wMin ≤ 1 := by
  obtain ⟨s⟩ := D.nonemptyS
  let a : SignedLetter D.S := (s, true)
  have hne : a ≠ invLetter a := (invLetter_ne_self a).symm
  exact le_trans (D.hwMin_le a a hne) (D.wMat_le_one a a)

/-- Nonnegativity of `log (1 / D.wMin)`. -/
lemma log_inv_wMin_nonneg (D : TwoPartDesign) : 0 ≤ Real.log (1 / D.wMin) := by
  apply Real.log_nonneg
  rw [one_le_div D.hwMin_pos]
  exact wMin_le_one D

/-- Fixed isoperimetric constant `ε ∈ (0, 1]` depending only on `D`. -/
noncomputable def chosenEps (D : TwoPartDesign) : ℝ :=
  min (1 / 4) (D.δ / (16 * (1 + Real.log (1 / D.wMin))))

lemma chosenEps_pos (D : TwoPartDesign) : 0 < chosenEps D := by
  dsimp only [chosenEps]
  apply lt_min
  · norm_num
  · apply div_pos D.hδ_pos
    have hlog := log_inv_wMin_nonneg D
    linarith

lemma chosenEps_le_quarter (D : TwoPartDesign) : chosenEps D ≤ 1 / 4 :=
  min_le_left _ _

lemma chosenEps_le_one (D : TwoPartDesign) : chosenEps D ≤ 1 :=
  le_trans (chosenEps_le_quarter D) (by norm_num)

lemma chosenEps_mul_log_inv_wMin_le (D : TwoPartDesign) :
    chosenEps D * Real.log (1 / D.wMin) ≤ D.δ / 16 := by
  have hlog := log_inv_wMin_nonneg D
  have hden : 0 < 16 * (1 + Real.log (1 / D.wMin)) := by linarith
  have hle : chosenEps D ≤ D.δ / (16 * (1 + Real.log (1 / D.wMin))) := min_le_right _ _
  calc chosenEps D * Real.log (1 / D.wMin)
      ≤ (D.δ / (16 * (1 + Real.log (1 / D.wMin)))) * Real.log (1 / D.wMin) :=
        mul_le_mul_of_nonneg_right hle hlog
    _ = (D.δ / 16) * (Real.log (1 / D.wMin) / (1 + Real.log (1 / D.wMin))) := by
        have h1 : 1 + Real.log (1 / D.wMin) ≠ 0 := by linarith
        field_simp
    _ ≤ (D.δ / 16) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [D.hδ_pos])
        rw [div_le_one (by linarith)]
        linarith
    _ = D.δ / 16 := mul_one _

/-- Moore bound constant `q < qBound C_nat`. -/
def qBound (C_nat : ℕ) : ℕ := 1024 * C_nat ^ 2

/-- End-vertex degree sum bound `s_0`. -/
def s0Const (K0 C_nat : ℕ) : ℕ := 6 * qBound C_nat + 2 * K0 + 10

/-- Maximum multiplicity bound `j_max = 2 * (C_nat + K0)`. -/
def jMaxConst (K0 C_nat : ℕ) : ℕ := 2 * (C_nat + K0)

/-- Maximum total number of chain traversals `T_0 = j_max * s_0`. -/
def T0Const (K0 C_nat : ℕ) : ℕ := jMaxConst K0 C_nat * s0Const K0 C_nat

/-- Maximum number of elementary segments `k_0 = I + T_0`. -/
def k0Const (K0 C_nat I : ℕ) : ℕ := I + T0Const K0 C_nat

lemma s0Const_pos (K0 C_nat : ℕ) : 0 < s0Const K0 C_nat := by
  unfold s0Const; omega

lemma jMaxConst_pos (K0 C_nat : ℕ) (hK0 : 1 ≤ K0) : 0 < jMaxConst K0 C_nat := by
  unfold jMaxConst; omega

lemma T0Const_pos (K0 C_nat : ℕ) (hK0 : 1 ≤ K0) : 0 < T0Const K0 C_nat :=
  Nat.mul_pos (jMaxConst_pos K0 C_nat hK0) (s0Const_pos K0 C_nat)

lemma k0Const_pos (K0 C_nat I : ℕ) (hK0 : 1 ≤ K0) : 0 < k0Const K0 C_nat I := by
  unfold k0Const
  have := T0Const_pos K0 C_nat hK0
  omega

end Constants

section BlueprintDef

/-- Canonical `Fin`-indexed pattern blueprint at scale `L`. -/
structure PatternBlueprint (K0 C_nat I L : ℕ) where
  vEnd : ℕ
  hvEnd_pos : 0 < vEnd
  hvEnd_le : vEnd ≤ s0Const K0 C_nat
  numChains : ℕ
  hChains_pos : 0 < numChains
  hChains_le : numChains ≤ s0Const K0 C_nat
  chainSrc : Fin numChains → Fin vEnd
  chainDst : Fin numChains → Fin vEnd
  chainLen : Fin numChains → ℕ
  hLen_pos : ∀ ci, 0 < chainLen ci
  hLen_le : ∀ ci, chainLen ci ≤ C_nat * L
  vEndPart : Fin vEnd → Bool
  chainPart : Fin numChains → Bool
  hasRoot : Bool
  rootEnd : Fin vEnd
  k : ℕ
  hk_pos : 0 < k
  hk_le : k ≤ K0
  traversals : Fin k → List (Fin numChains × Bool)
  htrav_tot : ∑ f : Fin k, (traversals f).length ≤ T0Const K0 C_nat
  m : ℕ
  hm_le : m ≤ I
  pairs : Fin m → IntervalPair k
  hpair_bound : ∀ j : Fin m,
    (pairs j).a1 ≤ C_nat * L ∧ (pairs j).a2 ≤ C_nat * L ∧ (pairs j).len ≤ C_nat * L

variable {K0 C_nat I L : ℕ}

/-- Abstract vertices of the trace graph of `bp`: end vertices plus interior chain vertices. -/
abbrev BpVertex (bp : PatternBlueprint K0 C_nat I L) : Type :=
  Fin bp.vEnd ⊕ (Σ ci : Fin bp.numChains, Fin (bp.chainLen ci - 1))

/-- Abstract undirected edges of the trace graph of `bp`. -/
abbrev BpEdge (bp : PatternBlueprint K0 C_nat I L) : Type :=
  Σ ci : Fin bp.numChains, Fin (bp.chainLen ci)

/-- Vertex at position `pos ≤ bp.chainLen ci` along chain `ci`. -/
def PatternBlueprint.chainVertex (bp : PatternBlueprint K0 C_nat I L)
    (ci : Fin bp.numChains) (pos : ℕ) (h : pos ≤ bp.chainLen ci) : BpVertex bp :=
  if h0 : pos = 0 then
    Sum.inl (bp.chainSrc ci)
  else if he : pos = bp.chainLen ci then
    Sum.inl (bp.chainDst ci)
  else
    Sum.inr ⟨ci, ⟨pos - 1, by omega⟩⟩

/-- Start vertex of abstract edge `e` in its forward chain orientation. -/
def PatternBlueprint.edgeSrc (bp : PatternBlueprint K0 C_nat I L) (e : BpEdge bp) : BpVertex bp :=
  bp.chainVertex e.1 e.2.1 (Nat.le_of_lt e.2.2)

/-- End vertex of abstract edge `e` in its forward chain orientation. -/
def PatternBlueprint.edgeDst (bp : PatternBlueprint K0 C_nat I L) (e : BpEdge bp) : BpVertex bp :=
  bp.chainVertex e.1 (e.2.1 + 1) e.2.2

/-- Part assignment (`false` = A, `true` = B) of an abstract vertex. -/
def PatternBlueprint.vertexPart (bp : PatternBlueprint K0 C_nat I L) : BpVertex bp → Bool
  | Sum.inl u => bp.vEndPart u
  | Sum.inr ⟨ci, _⟩ => bp.chainPart ci

/-- Start end-vertex of an oriented chain traversal `(ci, dir)`. -/
def PatternBlueprint.travStart (bp : PatternBlueprint K0 C_nat I L)
    (t : Fin bp.numChains × Bool) : Fin bp.vEnd :=
  if t.2 then bp.chainSrc t.1 else bp.chainDst t.1

/-- End end-vertex of an oriented chain traversal `(ci, dir)`. -/
def PatternBlueprint.travEnd (bp : PatternBlueprint K0 C_nat I L)
    (t : Fin bp.numChains × Bool) : Fin bp.vEnd :=
  if t.2 then bp.chainDst t.1 else bp.chainSrc t.1

/-- Length of path `f` (sum of traversed chain lengths). -/
def PatternBlueprint.pathLen (bp : PatternBlueprint K0 C_nat I L) (f : Fin bp.k) : ℕ :=
  ((bp.traversals f).map (fun t => bp.chainLen t.1)).sum

/-- Total facet count `H = ∑ f, pathLen f`. -/
def PatternBlueprint.totalLen (bp : PatternBlueprint K0 C_nat I L) : ℕ :=
  ∑ f : Fin bp.k, bp.pathLen f

/-- Paired facet count `P = 2 * ∑ j, (pairs j).len`. -/
def PatternBlueprint.pairedLen (bp : PatternBlueprint K0 C_nat I L) : ℕ :=
  2 * ∑ j : Fin bp.m, (bp.pairs j).len

/-- Multiplicity of chain `ci` across all paths. -/
def PatternBlueprint.chainMult (bp : PatternBlueprint K0 C_nat I L)
    (ci : Fin bp.numChains) : ℕ :=
  ∑ f : Fin bp.k, ((bp.traversals f).filter (fun t => decide (t.1 = ci))).length

/-- Maximum chain multiplicity `j_*`. -/
def PatternBlueprint.jStar (bp : PatternBlueprint K0 C_nat I L) : ℕ :=
  Finset.univ.sup bp.chainMult

/-- Starting facet index of traversal `idx` in path `f`. -/
def PatternBlueprint.travOffset (bp : PatternBlueprint K0 C_nat I L)
    (f : Fin bp.k) (idx : ℕ) : ℕ :=
  (((bp.traversals f).take idx).map (fun t => bp.chainLen t.1)).sum

/-- Helper locating `(travIdx, offset)` for a facet index `pos` within a traversal list. -/
def locateInList {α : Type} (len : α → ℕ) :
    (l : List α) → (pos : ℕ) → pos < (l.map len).sum →
      Σ idx : Fin l.length, Fin (len (l[idx.1]'idx.2))
  | [], pos, h => by simp at h
  | a :: l, pos, h =>
    if hlt : pos < len a then
      ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨pos, hlt⟩⟩
    else
      have hrest : pos - len a < (l.map len).sum := by
        simp only [List.map_cons, List.sum_cons] at h
        omega
      let res := locateInList len l (pos - len a) hrest
      ⟨⟨res.1.1 + 1, Nat.succ_lt_succ res.1.2⟩, res.2⟩

lemma locateInList_offset {α : Type} (len : α → ℕ) :
    ∀ (l : List α) (pos : ℕ) (h : pos < (l.map len).sum),
      ((l.take (locateInList len l pos h).1.1).map len).sum +
        (locateInList len l pos h).2.1 = pos
  | [], pos, h => by simp at h
  | a :: l, pos, h => by
    by_cases hlt : pos < len a
    · have hloc : locateInList len (a :: l) pos h = ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨pos, hlt⟩⟩ := by
        unfold locateInList
        split_ifs
        rfl
      rw [hloc]
      simp
    · have hrest : pos - len a < (l.map len).sum := by
        simp only [List.map_cons, List.sum_cons] at h
        omega
      have hloc : locateInList len (a :: l) pos h =
          ⟨⟨(locateInList len l (pos - len a) hrest).1.1 + 1,
            Nat.succ_lt_succ (locateInList len l (pos - len a) hrest).1.2⟩,
           (locateInList len l (pos - len a) hrest).2⟩ := by
        unfold locateInList
        split_ifs
        rfl
      rw [hloc]
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      have ih := locateInList_offset len l (pos - len a) hrest
      omega

lemma locateInList_of_offset {α : Type} (len : α → ℕ) :
    ∀ (l : List α) (idx : Fin l.length) (off : Fin (len (l[idx.1]'idx.2)))
      (h : ((l.take idx.1).map len).sum + off.1 < (l.map len).sum),
      locateInList len l (((l.take idx.1).map len).sum + off.1) h = ⟨idx, off⟩
  | [], idx, _, _ => Fin.elim0 idx
  | a :: l, ⟨0, _⟩, off, h => by
    simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add] at h ⊢
    have hlt : off.1 < len a := off.2
    unfold locateInList
    split_ifs with h'
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    · exact absurd hlt h'
  | a :: l, ⟨idx + 1, hidx⟩, off, h => by
    have hrest : ((l.take idx).map len).sum + off.1 < (l.map len).sum := by
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at h
      omega
    have ih := locateInList_of_offset len l ⟨idx, Nat.lt_of_succ_lt_succ hidx⟩ off hrest
    have hsub : ((List.take (idx + 1) (a :: l)).map len).sum + off.1 - len a =
        ((l.take idx).map len).sum + off.1 := by
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega
    have hnot' : ¬ (((List.take (idx + 1) (a :: l)).map len).sum + off.1 < len a) := by
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega
    have hloc : locateInList len (a :: l) (((List.take (idx + 1) (a :: l)).map len).sum + off.1) h =
        ⟨⟨(locateInList len l (((List.take (idx + 1) (a :: l)).map len).sum + off.1 - len a)
            (by rw [hsub]; exact hrest)).1.1 + 1,
          Nat.succ_lt_succ (locateInList len l (((List.take (idx + 1) (a :: l)).map len).sum + off.1 - len a)
            (by rw [hsub]; exact hrest)).1.2⟩,
         (locateInList len l (((List.take (idx + 1) (a :: l)).map len).sum + off.1 - len a)
            (by rw [hsub]; exact hrest)).2⟩ := by
      unfold locateInList
      split_ifs
      rfl
    rw [hloc]
    have hstep : ∀ (n : ℕ) (hn : n < (l.map len).sum)
        (hn_eq : n = ((l.take idx).map len).sum + off.1),
        (⟨⟨(locateInList len l n hn).1.1 + 1, Nat.succ_lt_succ (locateInList len l n hn).1.2⟩,
          (locateInList len l n hn).2⟩ : Σ i : Fin (a :: l).length, Fin (len ((a :: l)[i.1]'i.2))) =
        ⟨⟨idx + 1, hidx⟩, off⟩ := by
      intro n hn hn_eq
      subst hn_eq
      rw [ih]
    exact hstep _ (by rw [hsub]; exact hrest) hsub

lemma sum_take_add_lt {α : Type} (len : α → ℕ) :
    ∀ (l : List α) (idx : Fin l.length) (off : Fin (len (l[idx.1]'idx.2))),
      ((l.take idx.1).map len).sum + off.1 < (l.map len).sum
  | [], idx, _ => Fin.elim0 idx
  | a :: l, ⟨0, _⟩, off => by
    simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons]
    have hlt : off.1 < len a := off.2
    omega
  | a :: l, ⟨idx + 1, hidx⟩, off => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    have ih := sum_take_add_lt len l ⟨idx, Nat.lt_of_succ_lt_succ hidx⟩ off
    dsimp only at ih
    omega

/-- A facet `(f, pos)` of the pattern blueprint. -/
abbrev BpFacet (bp : PatternBlueprint K0 C_nat I L) : Type :=
  Σ f : Fin bp.k, Fin (bp.pathLen f)

/-- A traversal-relative facet `(f, travIdx, offset)`. -/
abbrev BpTravFacet (bp : PatternBlueprint K0 C_nat I L) : Type :=
  Σ (f : Fin bp.k) (idx : Fin (bp.traversals f).length),
    Fin (bp.chainLen ((bp.traversals f)[idx.1]'idx.2).1)

/-- Bijection between linear facets and traversal-relative facets. -/
def PatternBlueprint.facetEquiv (bp : PatternBlueprint K0 C_nat I L) :
    BpFacet bp ≃ BpTravFacet bp where
  toFun ξ :=
    let res := locateInList (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
      (bp.traversals ξ.1) ξ.2.1 ξ.2.2
    ⟨ξ.1, res.1, res.2⟩
  invFun τ :=
    ⟨τ.1, ⟨bp.travOffset τ.1 τ.2.1.1 + τ.2.2.1,
      sum_take_add_lt (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
        (bp.traversals τ.1) τ.2.1 τ.2.2⟩⟩
  left_inv ξ := by
    cases ξ with
    | mk f p =>
      cases p with
      | mk pos hpos =>
        dsimp only [PatternBlueprint.travOffset]
        congr 1
        apply Fin.ext
        exact locateInList_offset _ (bp.traversals f) pos hpos
  right_inv τ := by
    cases τ with
    | mk f rest =>
      cases rest with
      | mk idx off =>
        have h := locateInList_of_offset
          (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
          (bp.traversals f) idx off
          (sum_take_add_lt (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
            (bp.traversals f) idx off)
        exact Sigma.ext rfl (heq_of_eq h)

/-- Chain edge traversed by a traversal-relative facet. -/
def PatternBlueprint.travFacetEdge (bp : PatternBlueprint K0 C_nat I L)
    (τ : BpTravFacet bp) : BpEdge bp :=
  let t := (bp.traversals τ.1)[τ.2.1.1]'τ.2.1.2
  if t.2 then
    ⟨t.1, τ.2.2⟩
  else
    ⟨t.1, ⟨bp.chainLen t.1 - 1 - τ.2.2.1,
      by have hlt : τ.2.2.1 < bp.chainLen t.1 := τ.2.2.2; omega⟩⟩

/-- Traversal direction (`true` = forward, `false` = backward) of a traversal-relative facet. -/
def PatternBlueprint.travFacetDir (bp : PatternBlueprint K0 C_nat I L)
    (τ : BpTravFacet bp) : Bool :=
  ((bp.traversals τ.1)[τ.2.1.1]'τ.2.1.2).2

/-- Abstract edge traversed by facet `ξ`. -/
def PatternBlueprint.facetEdge (bp : PatternBlueprint K0 C_nat I L)
    (ξ : BpFacet bp) : BpEdge bp :=
  bp.travFacetEdge (bp.facetEquiv ξ)

/-- Direction of facet `ξ` relative to its chain orientation. -/
def PatternBlueprint.facetDir (bp : PatternBlueprint K0 C_nat I L)
    (ξ : BpFacet bp) : Bool :=
  bp.travFacetDir (bp.facetEquiv ξ)

/-- Start vertex in `BpVertex bp` of facet `ξ`. -/
def PatternBlueprint.facetStartV (bp : PatternBlueprint K0 C_nat I L)
    (ξ : BpFacet bp) : BpVertex bp :=
  if bp.facetDir ξ then bp.edgeSrc (bp.facetEdge ξ) else bp.edgeDst (bp.facetEdge ξ)

/-- End vertex in `BpVertex bp` of facet `ξ`. -/
def PatternBlueprint.facetEndV (bp : PatternBlueprint K0 C_nat I L)
    (ξ : BpFacet bp) : BpVertex bp :=
  if bp.facetDir ξ then bp.edgeDst (bp.facetEdge ξ) else bp.edgeSrc (bp.facetEdge ξ)

/-- Combinatorial validity conditions on a `PatternBlueprint`. -/
structure PatternBlueprint.IsValid (bp : PatternBlueprint K0 C_nat I L) (C ε : ℝ) : Prop where
  part_src : ∀ ci, bp.vEndPart (bp.chainSrc ci) = bp.chainPart ci
  part_dst : ∀ ci, bp.vEndPart (bp.chainDst ci) = bp.chainPart ci
  root_part : bp.hasRoot = true → bp.vEndPart bp.rootEnd = true
  isSimple_noLoop : ∀ e : BpEdge bp, bp.edgeSrc e ≠ bp.edgeDst e
  isSimple_noPar : ∀ e₁ e₂ : BpEdge bp,
    ((bp.edgeSrc e₁ = bp.edgeSrc e₂ ∧ bp.edgeDst e₁ = bp.edgeDst e₂) ∨
     (bp.edgeSrc e₁ = bp.edgeDst e₂ ∧ bp.edgeDst e₁ = bp.edgeSrc e₂)) → e₁ = e₂
  trav_nonempty : ∀ f : Fin bp.k, bp.traversals f ≠ []
  trav_valid : ∀ (f : Fin bp.k) (i : ℕ) (h : i + 1 < (bp.traversals f).length),
    bp.travStart ((bp.traversals f)[i + 1]'h) =
      bp.travEnd ((bp.traversals f)[i]'(Nat.lt_of_succ_lt h)) ∧
    (bp.traversals f)[i + 1]'h ≠
      (((bp.traversals f)[i]'(Nat.lt_of_succ_lt h)).1,
        !((bp.traversals f)[i]'(Nat.lt_of_succ_lt h)).2)
  trav_closed : ∀ (f : Fin bp.k), (bp.hasRoot = true → f.1 ≠ 0) →
    ∀ (h : 0 < (bp.traversals f).length),
      bp.travStart ((bp.traversals f)[0]'h) =
        bp.travEnd ((bp.traversals f)[(bp.traversals f).length - 1]'(Nat.sub_lt h Nat.zero_lt_one)) ∧
      (bp.traversals f)[0]'h ≠
        (((bp.traversals f)[(bp.traversals f).length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).1,
          !((bp.traversals f)[(bp.traversals f).length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).2)
  root_start : bp.hasRoot = true →
    ∀ (h : 0 < (bp.traversals ⟨0, bp.hk_pos⟩).length),
      bp.travStart ((bp.traversals ⟨0, bp.hk_pos⟩)[0]'h) = bp.rootEnd
  chainMult_pos : ∀ ci : Fin bp.numChains, 1 ≤ bp.chainMult ci
  chainMult_le : ∀ ci : Fin bp.numChains, bp.chainMult ci ≤ jMaxConst K0 C_nat
  vEnd_covered : ∀ u : Fin bp.vEnd,
    ∃ ci : Fin bp.numChains, bp.chainSrc ci = u ∨ bp.chainDst ci = u
  totalLen_ge : L ≤ bp.totalLen
  totalLen_le : (bp.totalLen : ℝ) ≤ C * (L : ℝ)
  in_bounds_1 : ∀ j : Fin bp.m, (bp.pairs j).a1 + (bp.pairs j).len ≤ bp.pathLen (bp.pairs j).p1
  in_bounds_2 : ∀ j : Fin bp.m, (bp.pairs j).a2 + (bp.pairs j).len ≤ bp.pathLen (bp.pairs j).p2
  disjoint_sides : ∀ (j₁ j₂ : Fin bp.m) (b₁ b₂ : Bool),
    (j₁, b₁) ≠ (j₂, b₂) →
    ∀ (f : Fin bp.k) (pos : ℕ),
      ¬ ((bp.pairs j₁).contains b₁ f pos ∧ (bp.pairs j₂).contains b₂ f pos)
  pair_ne_edge : ∀ (j : Fin bp.m) (t : ℕ) (ht : t < (bp.pairs j).len),
    let ip := bp.pairs j
    let h1 : ip.a1 + t < bp.pathLen ip.p1 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) (in_bounds_1 j)
    let h2 : ip.a2 + (ip.len - 1 - t) < bp.pathLen ip.p2 := by
      have hsub : (bp.pairs j).len - 1 - t < (bp.pairs j).len := by omega
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsub _) (in_bounds_2 j)
    bp.facetEdge ⟨ip.p1, ⟨ip.a1 + t, h1⟩⟩ ≠
      bp.facetEdge ⟨ip.p2, ⟨ip.a2 + (ip.len - 1 - t), h2⟩⟩
  unpaired_le : (bp.totalLen : ℝ) - (bp.pairedLen : ℝ) ≤ ε * (bp.totalLen : ℝ)

end BlueprintDef

section CountingBlueprints

/-- Non-dependent `Fin`-padded encoding of a `PatternBlueprint` for effortless counting. -/
abbrev RawPair (K0 C_nat L : ℕ) : Type :=
  Fin K0 × Fin (C_nat * L + 1) × Fin K0 × Fin (C_nat * L + 1) × Fin (C_nat * L + 1)

structure RawBlueprint (K0 C_nat I L : ℕ) where
  vEnd : Fin (s0Const K0 C_nat + 1)
  numChains : Fin (s0Const K0 C_nat + 1)
  chainSrc : Fin (s0Const K0 C_nat) → Fin (s0Const K0 C_nat)
  chainDst : Fin (s0Const K0 C_nat) → Fin (s0Const K0 C_nat)
  chainLen : Fin (s0Const K0 C_nat) → Fin (C_nat * L + 1)
  vEndPart : Fin (s0Const K0 C_nat) → Bool
  chainPart : Fin (s0Const K0 C_nat) → Bool
  hasRoot : Bool
  rootEnd : Fin (s0Const K0 C_nat)
  k : Fin (K0 + 1)
  flatTrav : Fin (T0Const K0 C_nat) → Option (Fin K0 × Fin (s0Const K0 C_nat) × Bool)
  m : Fin (I + 1)
  pairs : Fin I → Option (RawPair K0 C_nat L)

def rawBlueprintEquiv (K0 C_nat I L : ℕ) :
    RawBlueprint K0 C_nat I L ≃
      (Fin (s0Const K0 C_nat + 1) ×
       Fin (s0Const K0 C_nat + 1) ×
       (Fin (s0Const K0 C_nat) → Fin (s0Const K0 C_nat)) ×
       (Fin (s0Const K0 C_nat) → Fin (s0Const K0 C_nat)) ×
       (Fin (s0Const K0 C_nat) → Fin (C_nat * L + 1)) ×
       (Fin (s0Const K0 C_nat) → Bool) ×
       (Fin (s0Const K0 C_nat) → Bool) ×
       Bool ×
       Fin (s0Const K0 C_nat) ×
       Fin (K0 + 1) ×
       (Fin (T0Const K0 C_nat) → Option (Fin K0 × Fin (s0Const K0 C_nat) × Bool)) ×
       Fin (I + 1) ×
       (Fin I → Option (RawPair K0 C_nat L))) where
  toFun r :=
    (r.vEnd, r.numChains, r.chainSrc, r.chainDst, r.chainLen, r.vEndPart,
     r.chainPart, r.hasRoot, r.rootEnd, r.k, r.flatTrav, r.m, r.pairs)
  invFun p :=
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
     p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1,
     p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1,
     p.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeRawBlueprint (K0 C_nat I L : ℕ) :
    Fintype (RawBlueprint K0 C_nat I L) :=
  Fintype.ofEquiv _ (rawBlueprintEquiv K0 C_nat I L).symm

/-- Flattened list of `(pathIdx, chainIdx, dir)` across all paths of `bp`. -/
def PatternBlueprint.flatTravList {K0 C_nat I L : ℕ}
    (bp : PatternBlueprint K0 C_nat I L) :
    List (Fin K0 × Fin (s0Const K0 C_nat) × Bool) :=
  (List.finRange bp.k).flatMap (fun f =>
    (bp.traversals f).map (fun t =>
      (⟨f.1, Nat.lt_of_lt_of_le f.2 bp.hk_le⟩,
       ⟨t.1.1, Nat.lt_of_lt_of_le t.1.2 bp.hChains_le⟩,
       t.2)))

lemma PatternBlueprint.flatTravList_length {K0 C_nat I L : ℕ}
    (bp : PatternBlueprint K0 C_nat I L) :
    bp.flatTravList.length ≤ T0Const K0 C_nat := by
  unfold PatternBlueprint.flatTravList
  rw [List.length_flatMap]
  have hsum : ((List.finRange bp.k).map (fun f =>
      ((bp.traversals f).map (fun t =>
        ((⟨f.1, Nat.lt_of_lt_of_le f.2 bp.hk_le⟩ : Fin K0),
         (⟨t.1.1, Nat.lt_of_lt_of_le t.1.2 bp.hChains_le⟩ : Fin (s0Const K0 C_nat)),
         t.2))).length)).sum = ∑ f : Fin bp.k, (bp.traversals f).length := by
    simp only [List.length_map]
    rw [← Fin.sum_univ_def]
  rw [hsum]
  exact bp.htrav_tot

lemma PatternBlueprint.filter_flatTravList {K0 C_nat I L : ℕ}
    (bp : PatternBlueprint K0 C_nat I L) (f : Fin bp.k) :
    (bp.flatTravList.filter (fun x => decide (x.1.1 = f.1))).map (fun x => (x.2.1.1, x.2.2)) =
      (bp.traversals f).map (fun t => (t.1.1, t.2)) := by
  unfold PatternBlueprint.flatTravList
  rw [List.filter_flatMap]
  have hsub : ∀ g : Fin bp.k,
      ((bp.traversals g).map (fun t =>
        ((⟨g.1, Nat.lt_of_lt_of_le g.2 bp.hk_le⟩ : Fin K0),
         (⟨t.1.1, Nat.lt_of_lt_of_le t.1.2 bp.hChains_le⟩ : Fin (s0Const K0 C_nat)),
         t.2))).filter (fun x => decide (x.1.1 = f.1)) =
      if g = f then
        (bp.traversals g).map (fun t =>
          ((⟨g.1, Nat.lt_of_lt_of_le g.2 bp.hk_le⟩ : Fin K0),
           (⟨t.1.1, Nat.lt_of_lt_of_le t.1.2 bp.hChains_le⟩ : Fin (s0Const K0 C_nat)),
           t.2))
      else [] := by
    intro g
    rw [List.filter_map]
    by_cases hgf : g = f
    · subst hgf
      simp [Function.comp_def]
    · have hne : g.1 ≠ f.1 := fun h => hgf (Fin.ext h)
      simp [hgf, hne, Function.comp_def]
  have hmap : ((List.finRange bp.k).flatMap (fun g =>
      ((bp.traversals g).map (fun t =>
        ((⟨g.1, Nat.lt_of_lt_of_le g.2 bp.hk_le⟩ : Fin K0),
         (⟨t.1.1, Nat.lt_of_lt_of_le t.1.2 bp.hChains_le⟩ : Fin (s0Const K0 C_nat)),
         t.2))).filter (fun x => decide (x.1.1 = f.1)))) =
      (bp.traversals f).map (fun t =>
        ((⟨f.1, Nat.lt_of_lt_of_le f.2 bp.hk_le⟩ : Fin K0),
         (⟨t.1.1, Nat.lt_of_lt_of_le t.1.2 bp.hChains_le⟩ : Fin (s0Const K0 C_nat)),
         t.2)) := by
    have h1 : ∀ (l : List (Fin bp.k)), l.Nodup → f ∈ l →
        (l.flatMap (fun g =>
          ((bp.traversals g).map (fun t =>
            ((⟨g.1, Nat.lt_of_lt_of_le g.2 bp.hk_le⟩ : Fin K0),
             (⟨t.1.1, Nat.lt_of_lt_of_le t.1.2 bp.hChains_le⟩ : Fin (s0Const K0 C_nat)),
             t.2))).filter (fun x => decide (x.1.1 = f.1)))) =
        (bp.traversals f).map (fun t =>
          ((⟨f.1, Nat.lt_of_lt_of_le f.2 bp.hk_le⟩ : Fin K0),
           (⟨t.1.1, Nat.lt_of_lt_of_le t.1.2 bp.hChains_le⟩ : Fin (s0Const K0 C_nat)),
           t.2)) := by
      intro l hnd hmem
      induction l with
      | nil => simp at hmem
      | cons a tl ih =>
        rw [List.flatMap_cons, hsub a]
        rw [List.nodup_cons] at hnd
        by_cases haf : a = f
        · subst haf
          simp only [↓reduceIte]
          have hnil : tl.flatMap (fun g =>
              ((bp.traversals g).map (fun t =>
                ((⟨g.1, Nat.lt_of_lt_of_le g.2 bp.hk_le⟩ : Fin K0),
                 (⟨t.1.1, Nat.lt_of_lt_of_le t.1.2 bp.hChains_le⟩ : Fin (s0Const K0 C_nat)),
                 t.2))).filter (fun x => decide (x.1.1 = a.1))) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro g hg
            rw [hsub g]
            have hne : g ≠ a := fun h => hnd.1 (h ▸ hg)
            simp [hne]
          rw [hnil, List.append_nil]
        · simp only [haf, ↓reduceIte, List.nil_append]
          have hmem' : f ∈ tl := by
            simp only [List.mem_cons] at hmem
            exact hmem.resolve_left (Ne.symm haf)
          exact ih hnd.2 hmem'
    exact h1 (List.finRange bp.k) (List.nodup_finRange bp.k) (List.mem_finRange f)
  rw [hmap, List.map_map]
  rfl

/-- Encode a `PatternBlueprint` injectively into `RawBlueprint`. -/
def encodeBlueprint {K0 C_nat I L : ℕ} (bp : PatternBlueprint K0 C_nat I L) :
    RawBlueprint K0 C_nat I L where
  vEnd := ⟨bp.vEnd, Nat.lt_succ_of_le bp.hvEnd_le⟩
  numChains := ⟨bp.numChains, Nat.lt_succ_of_le bp.hChains_le⟩
  chainSrc ci :=
    if h : ci.1 < bp.numChains then
      ⟨(bp.chainSrc ⟨ci.1, h⟩).1, Nat.lt_of_lt_of_le (bp.chainSrc ⟨ci.1, h⟩).2 bp.hvEnd_le⟩
    else ⟨0, s0Const_pos K0 C_nat⟩
  chainDst ci :=
    if h : ci.1 < bp.numChains then
      ⟨(bp.chainDst ⟨ci.1, h⟩).1, Nat.lt_of_lt_of_le (bp.chainDst ⟨ci.1, h⟩).2 bp.hvEnd_le⟩
    else ⟨0, s0Const_pos K0 C_nat⟩
  chainLen ci :=
    if h : ci.1 < bp.numChains then
      ⟨bp.chainLen ⟨ci.1, h⟩, Nat.lt_succ_of_le (bp.hLen_le ⟨ci.1, h⟩)⟩
    else ⟨0, Nat.zero_lt_succ _⟩
  vEndPart u :=
    if h : u.1 < bp.vEnd then bp.vEndPart ⟨u.1, h⟩ else false
  chainPart ci :=
    if h : ci.1 < bp.numChains then bp.chainPart ⟨ci.1, h⟩ else false
  hasRoot := bp.hasRoot
  rootEnd := ⟨bp.rootEnd.1, Nat.lt_of_lt_of_le bp.rootEnd.2 bp.hvEnd_le⟩
  k := ⟨bp.k, Nat.lt_succ_of_le bp.hk_le⟩
  flatTrav i :=
    if h : i.1 < bp.flatTravList.length then some (bp.flatTravList[i.1]'h) else none
  m := ⟨bp.m, Nat.lt_succ_of_le bp.hm_le⟩
  pairs j :=
    if h : j.1 < bp.m then
      let ip := bp.pairs ⟨j.1, h⟩
      let hb := bp.hpair_bound ⟨j.1, h⟩
      some (⟨ip.p1.1, Nat.lt_of_lt_of_le ip.p1.2 bp.hk_le⟩,
            ⟨ip.a1, Nat.lt_succ_of_le hb.1⟩,
            ⟨ip.p2.1, Nat.lt_of_lt_of_le ip.p2.2 bp.hk_le⟩,
            ⟨ip.a2, Nat.lt_succ_of_le hb.2.1⟩,
            ⟨ip.len, Nat.lt_succ_of_le hb.2.2⟩)
    else none

lemma encodeBlueprint_injective {K0 C_nat I L : ℕ} :
    Function.Injective (@encodeBlueprint K0 C_nat I L) := by
  intro bp₁ bp₂ heq
  have hvEnd : bp₁.vEnd = bp₂.vEnd := by
    have := congrArg (fun r => r.vEnd.1) heq; exact this
  have hChains : bp₁.numChains = bp₂.numChains := by
    have := congrArg (fun r => r.numChains.1) heq; exact this
  have hk : bp₁.k = bp₂.k := by
    have := congrArg (fun r => r.k.1) heq; exact this
  have hm : bp₁.m = bp₂.m := by
    have := congrArg (fun r => r.m.1) heq; exact this
  have hhasRoot : bp₁.hasRoot = bp₂.hasRoot := congrArg RawBlueprint.hasRoot heq
  cases bp₁ with
  | mk v1 hv1p hv1l c1 hc1p hc1l src1 dst1 len1 hlp1 hll1 vp1 cp1 hr1 re1 k1 hk1p hk1l tr1 htr1 m1 hm1l pr1 hpb1 =>
    cases bp₂ with
    | mk v2 hv2p hv2l c2 hc2p hc2l src2 dst2 len2 hlp2 hll2 vp2 cp2 hr2 re2 k2 hk2p hk2l tr2 htr2 m2 hm2l pr2 hpb2 =>
      dsimp only at hvEnd hChains hk hm hhasRoot
      subst hvEnd; subst hChains; subst hk; subst hm; subst hhasRoot
      have hsrc : src1 = src2 := by
        funext ci
        have h1 := congrArg (fun r => (r.chainSrc ⟨ci.1, Nat.lt_of_lt_of_le ci.2 hc1l⟩).1) heq
        simp only [encodeBlueprint, ci.2, ↓reduceDIte] at h1
        exact Fin.ext h1
      have hdst : dst1 = dst2 := by
        funext ci
        have h1 := congrArg (fun r => (r.chainDst ⟨ci.1, Nat.lt_of_lt_of_le ci.2 hc1l⟩).1) heq
        simp only [encodeBlueprint, ci.2, ↓reduceDIte] at h1
        exact Fin.ext h1
      have hlen : len1 = len2 := by
        funext ci
        have h1 := congrArg (fun r => (r.chainLen ⟨ci.1, Nat.lt_of_lt_of_le ci.2 hc1l⟩).1) heq
        simp only [encodeBlueprint, ci.2, ↓reduceDIte] at h1
        exact h1
      have hvp : vp1 = vp2 := by
        funext u
        have h1 := congrArg (fun r => r.vEndPart ⟨u.1, Nat.lt_of_lt_of_le u.2 hv1l⟩) heq
        simp only [encodeBlueprint, u.2, ↓reduceDIte] at h1
        exact h1
      have hcp : cp1 = cp2 := by
        funext ci
        have h1 := congrArg (fun r => r.chainPart ⟨ci.1, Nat.lt_of_lt_of_le ci.2 hc1l⟩) heq
        simp only [encodeBlueprint, ci.2, ↓reduceDIte] at h1
        exact h1
      have hre : re1 = re2 := by
        have h1 := congrArg (fun r => r.rootEnd.1) heq
        exact Fin.ext h1
      have hpr : pr1 = pr2 := by
        funext j
        have h1 := congrArg (fun r => r.pairs ⟨j.1, Nat.lt_of_lt_of_le j.2 hm1l⟩) heq
        simp only [encodeBlueprint, j.2, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h1
        cases hp1 : pr1 j with
        | mk p1a a1a p2a a2a lena hlena =>
          cases hp2 : pr2 j with
          | mk p1b a1b p2b a2b lenb hlenb =>
            rw [hp1, hp2] at h1
            dsimp only at h1
            rcases h1 with ⟨hp1eq, ha1eq, hp2eq, ha2eq, hleneq⟩
            have hfp1 : p1a = p1b := Fin.ext hp1eq
            have hfp2 : p2a = p2b := Fin.ext hp2eq
            subst hfp1; subst ha1eq; subst hfp2; subst ha2eq; subst hleneq
            rfl
      have htr : tr1 = tr2 := by
        let bpA : PatternBlueprint K0 C_nat I L :=
          ⟨v1, hv1p, hv1l, c1, hc1p, hc1l, src1, dst1, len1, hlp1, hll1,
           vp1, cp1, hr1, re1, k1, hk1p, hk1l, tr1, htr1, m1, hm1l, pr1, hpb1⟩
        let bpB : PatternBlueprint K0 C_nat I L :=
          ⟨v1, hv2p, hv2l, c1, hc2p, hc2l, src2, dst2, len2, hlp2, hll2,
           vp2, cp2, hr1, re2, k1, hk2p, hk2l, tr2, htr2, m1, hm2l, pr2, hpb2⟩
        have hflat : bpA.flatTravList = bpB.flatTravList := by
          have hget : ∀ i : ℕ, i < T0Const K0 C_nat →
              bpA.flatTravList[i]? = bpB.flatTravList[i]? := by
            intro i hi
            have h1 := congrArg (fun r => r.flatTrav ⟨i, hi⟩) heq
            change (if h : i < bpA.flatTravList.length then some (bpA.flatTravList[i]'h) else none) =
              (if h : i < bpB.flatTravList.length then some (bpB.flatTravList[i]'h) else none) at h1
            by_cases ha : i < bpA.flatTravList.length <;> by_cases hb : i < bpB.flatTravList.length
            · simp only [ha, hb, ↓reduceDIte] at h1
              rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
              exact h1
            · simp [ha, hb] at h1
            · simp [ha, hb] at h1
            · rw [List.getElem?_eq_none (Nat.le_of_not_lt ha),
                  List.getElem?_eq_none (Nat.le_of_not_lt hb)]
          apply List.ext_getElem?
          intro i
          by_cases hi : i < T0Const K0 C_nat
          · exact hget i hi
          · have ha : bpA.flatTravList.length ≤ i := le_trans bpA.flatTravList_length (Nat.le_of_not_lt hi)
            have hb : bpB.flatTravList.length ≤ i := le_trans bpB.flatTravList_length (Nat.le_of_not_lt hi)
            rw [List.getElem?_eq_none ha, List.getElem?_eq_none hb]
        funext f
        have hfA := bpA.filter_flatTravList f
        have hfB := bpB.filter_flatTravList f
        rw [hflat] at hfA
        have hmap : (tr1 f).map (fun t => (t.1.1, t.2)) = (tr2 f).map (fun t => (t.1.1, t.2)) :=
          hfA.symm.trans hfB
        apply List.map_injective_iff.mpr _ hmap
        intro x y hxy
        rcases x with ⟨xc, xb⟩
        rcases y with ⟨yc, yb⟩
        simp only [Prod.mk.injEq] at hxy
        exact Prod.ext (Fin.ext hxy.1) hxy.2
      subst hsrc; subst hdst; subst hlen; subst hvp; subst hcp; subst hre; subst hpr; subst htr
      rfl

noncomputable instance instFintypePatternBlueprint (K0 C_nat I L : ℕ) :
    Fintype (PatternBlueprint K0 C_nat I L) := by
  haveI : Finite (PatternBlueprint K0 C_nat I L) :=
    Finite.of_injective (@encodeBlueprint K0 C_nat I L) encodeBlueprint_injective
  exact Fintype.ofFinite _

/-- Explicit polynomial-in-`L` upper bound constant (independent of `L`) for `PatternBlueprint`. -/
def blueprintBaseConst (K0 C_nat I : ℕ) : ℕ :=
  let s0 := s0Const K0 C_nat
  let T0 := T0Const K0 C_nat
  (s0 + 1) ^ 2 * s0 ^ (2 * s0 + 1) * 2 ^ (2 * s0 + 1) * (K0 + 1) *
    (K0 * s0 * 2 + 1) ^ T0 * (I + 1) * (K0 * K0 + 1) ^ I

lemma blueprintBaseConst_pos (K0 C_nat I : ℕ) : 0 < blueprintBaseConst K0 C_nat I := by
  unfold blueprintBaseConst
  have hs0 : 0 < s0Const K0 C_nat := s0Const_pos K0 C_nat
  positivity

/-- Cardinality bound on `PatternBlueprint K0 C_nat I L`: at most `B * (C_nat * L + 1)^(s0 + 3*I)`. -/
lemma card_patternBlueprint_le (K0 C_nat I L : ℕ) :
    Fintype.card (PatternBlueprint K0 C_nat I L) ≤
      blueprintBaseConst K0 C_nat I * (C_nat * L + 1) ^ (s0Const K0 C_nat + 3 * I) := by
  have h1 : Fintype.card (PatternBlueprint K0 C_nat I L) ≤
      Fintype.card (RawBlueprint K0 C_nat I L) :=
    Fintype.card_le_of_injective encodeBlueprint encodeBlueprint_injective
  refine le_trans h1 ?_
  have hcard : Fintype.card (RawBlueprint K0 C_nat I L) =
      (s0Const K0 C_nat + 1) *
      (s0Const K0 C_nat + 1) *
      (s0Const K0 C_nat) ^ (s0Const K0 C_nat) *
      (s0Const K0 C_nat) ^ (s0Const K0 C_nat) *
      (C_nat * L + 1) ^ (s0Const K0 C_nat) *
      2 ^ (s0Const K0 C_nat) *
      2 ^ (s0Const K0 C_nat) *
      2 *
      (s0Const K0 C_nat) *
      (K0 + 1) *
      (K0 * s0Const K0 C_nat * 2 + 1) ^ (T0Const K0 C_nat) *
      (I + 1) *
      (K0 * (C_nat * L + 1) * K0 * (C_nat * L + 1) * (C_nat * L + 1) + 1) ^ I := by
    rw [Fintype.card_congr (rawBlueprintEquiv K0 C_nat I L)]
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_option, Finset.prod_const, Finset.card_univ]
    ring
  rw [hcard]
  have hpair_le :
      K0 * (C_nat * L + 1) * K0 * (C_nat * L + 1) * (C_nat * L + 1) + 1 ≤
        (K0 * K0 + 1) * (C_nat * L + 1) ^ 3 := by
    have hpos : 1 ≤ (C_nat * L + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
    calc K0 * (C_nat * L + 1) * K0 * (C_nat * L + 1) * (C_nat * L + 1) + 1
        = K0 * K0 * (C_nat * L + 1) ^ 3 + 1 := by ring
      _ ≤ K0 * K0 * (C_nat * L + 1) ^ 3 + (C_nat * L + 1) ^ 3 := Nat.add_le_add_left hpos _
      _ = (K0 * K0 + 1) * (C_nat * L + 1) ^ 3 := by ring
  have hpair_pow :
      (K0 * (C_nat * L + 1) * K0 * (C_nat * L + 1) * (C_nat * L + 1) + 1) ^ I ≤
        (K0 * K0 + 1) ^ I * ((C_nat * L + 1) ^ 3) ^ I := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hpair_le I
  have hpow3 : ((C_nat * L + 1) ^ 3) ^ I = (C_nat * L + 1) ^ (3 * I) := by
    rw [← pow_mul]
  rw [hpow3] at hpair_pow
  calc (s0Const K0 C_nat + 1) * (s0Const K0 C_nat + 1) *
        (s0Const K0 C_nat) ^ (s0Const K0 C_nat) * (s0Const K0 C_nat) ^ (s0Const K0 C_nat) *
        (C_nat * L + 1) ^ (s0Const K0 C_nat) * 2 ^ (s0Const K0 C_nat) * 2 ^ (s0Const K0 C_nat) *
        2 * (s0Const K0 C_nat) * (K0 + 1) *
        (K0 * s0Const K0 C_nat * 2 + 1) ^ (T0Const K0 C_nat) * (I + 1) *
        (K0 * (C_nat * L + 1) * K0 * (C_nat * L + 1) * (C_nat * L + 1) + 1) ^ I
      ≤ (s0Const K0 C_nat + 1) * (s0Const K0 C_nat + 1) *
        (s0Const K0 C_nat) ^ (s0Const K0 C_nat) * (s0Const K0 C_nat) ^ (s0Const K0 C_nat) *
        (C_nat * L + 1) ^ (s0Const K0 C_nat) * 2 ^ (s0Const K0 C_nat) * 2 ^ (s0Const K0 C_nat) *
        2 * (s0Const K0 C_nat) * (K0 + 1) *
        (K0 * s0Const K0 C_nat * 2 + 1) ^ (T0Const K0 C_nat) * (I + 1) *
        ((K0 * K0 + 1) ^ I * (C_nat * L + 1) ^ (3 * I)) :=
          Nat.mul_le_mul_left _ hpair_pow
    _ = blueprintBaseConst K0 C_nat I * (C_nat * L + 1) ^ (s0Const K0 C_nat + 3 * I) := by
          unfold blueprintBaseConst
          rw [pow_add]
          ring

end CountingBlueprints

section StagesAndBudget

variable {K0 C_nat I L : ℕ}

/-- Edges of stage `Δ_j`: edges on chains of multiplicity at least `j`. -/
def PatternBlueprint.stageEdges (bp : PatternBlueprint K0 C_nat I L) (j : ℕ) :
    Finset (BpEdge bp) :=
  Finset.univ.filter (fun e : BpEdge bp => j ≤ bp.chainMult e.1)

/-- Vertices of stage `Δ_j`: endpoints of edges in `stageEdges j`. -/
def PatternBlueprint.stageVerts (bp : PatternBlueprint K0 C_nat I L) (j : ℕ) :
    Finset (BpVertex bp) :=
  Finset.univ.filter (fun v : BpVertex bp =>
    ∃ e ∈ bp.stageEdges j, bp.edgeSrc e = v ∨ bp.edgeDst e = v)

/-- Incident edges of an abstract vertex `v`. -/
def PatternBlueprint.incEdges (bp : PatternBlueprint K0 C_nat I L) (v : BpVertex bp) :
    Finset (BpEdge bp) :=
  Finset.univ.filter (fun e : BpEdge bp => bp.edgeSrc e = v ∨ bp.edgeDst e = v)

lemma PatternBlueprint.pairedLen_le_totalLen {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε) :
    bp.pairedLen ≤ bp.totalLen := by
  let S : Finset (Fin bp.m × Bool × ℕ) :=
    Finset.univ.sigma (fun j : Fin bp.m =>
      Finset.univ.sigma (fun _ : Bool => Finset.range (bp.pairs j).len)) |>.map
        ⟨fun x => (x.1, x.2.1, x.2.2), fun a b h => by
          rcases a with ⟨j1, b1, t1⟩; rcases b with ⟨j2, b2, t2⟩
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩
  let toFacet : (j : Fin bp.m) → (b : Bool) → (t : ℕ) → t < (bp.pairs j).len → BpFacet bp :=
    fun j b t ht =>
      if b then
        ⟨(bp.pairs j).p2, ⟨(bp.pairs j).a2 + t,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) (hv.in_bounds_2 j)⟩⟩
      else
        ⟨(bp.pairs j).p1, ⟨(bp.pairs j).a1 + t,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) (hv.in_bounds_1 j)⟩⟩
  let T : Type := Σ (j : Fin bp.m) (_ : Bool), Fin (bp.pairs j).len
  let phi : T → BpFacet bp := fun x => toFacet x.1 x.2.1 x.2.2.1 x.2.2.2
  have hinj : Function.Injective phi := by
    intro x y hxy
    rcases x with ⟨j1, b1, ⟨t1, ht1⟩⟩
    rcases y with ⟨j2, b2, ⟨t2, ht2⟩⟩
    have hmem1 : (bp.pairs j1).contains b1 (phi ⟨j1, b1, ⟨t1, ht1⟩⟩).1
        (phi ⟨j1, b1, ⟨t1, ht1⟩⟩).2.1 := by
      cases b1 <;> simp [phi, toFacet, IntervalPair.contains] <;> omega
    have hmem2 : (bp.pairs j2).contains b2 (phi ⟨j2, b2, ⟨t2, ht2⟩⟩).1
        (phi ⟨j2, b2, ⟨t2, ht2⟩⟩).2.1 := by
      cases b2 <;> simp [phi, toFacet, IntervalPair.contains] <;> omega
    rw [← hxy] at hmem2
    have hjb : (j1, b1) = (j2, b2) := by
      by_contra hne
      exact hv.disjoint_sides j1 j2 b1 b2 hne _ _ ⟨hmem1, hmem2⟩
    simp only [Prod.mk.injEq] at hjb
    rcases hjb with ⟨rfl, rfl⟩
    dsimp only [phi, toFacet] at hxy
    have ht : t1 = t2 := by
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq, true_and,
          Fin.mk.injEq] at hxy
        omega
      · simp only [↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at hxy
        omega
    subst ht
    rfl
  have hle : Fintype.card T ≤ Fintype.card (BpFacet bp) := Fintype.card_le_of_injective phi hinj
  have hcardT : Fintype.card T = bp.pairedLen := by
    simp only [T, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, smul_eq_mul, PatternBlueprint.pairedLen, ← Finset.mul_sum]
  have hcardF : Fintype.card (BpFacet bp) = bp.totalLen := by
    simp only [BpFacet, Fintype.card_sigma, Fintype.card_fin, PatternBlueprint.totalLen]
  omega

lemma PatternBlueprint.card_facets_over_edge (bp : PatternBlueprint K0 C_nat I L)
    (e : BpEdge bp) :
    (Finset.univ.filter (fun ξ : BpFacet bp => bp.facetEdge ξ = e)).card = bp.chainMult e.1 := by
  have hbij : (Finset.univ.filter (fun ξ : BpFacet bp => bp.facetEdge ξ = e)).card =
      (Finset.univ.filter (fun τ : BpTravFacet bp => bp.travFacetEdge τ = e)).card := by
    refine Finset.card_bij (fun ξ _ => bp.facetEquiv ξ) ?_ ?_ ?_
    · intro ξ hξ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
      exact hξ
    · intro ξ₁ _ ξ₂ _ h
      exact bp.facetEquiv.injective h
    · intro τ hτ
      refine ⟨bp.facetEquiv.symm τ, ?_, bp.facetEquiv.apply_symm_apply τ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      simpa only [PatternBlueprint.facetEdge, bp.facetEquiv.apply_symm_apply] using hτ
  rw [hbij]
  unfold PatternBlueprint.chainMult
  let Tidx := Σ f : Fin bp.k, { idx : Fin (bp.traversals f).length //
    ((bp.traversals f)[idx.1]'idx.2).1 = e.1 }
  let Sfilt : Finset (BpTravFacet bp) :=
    Finset.univ.filter (fun τ : BpTravFacet bp => bp.travFacetEdge τ = e)
  have hcard1 : Sfilt.card = Fintype.card Tidx := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun τ (hτ : τ ∈ Sfilt) =>
        ⟨τ.1, ⟨τ.2.1, by
          have hτ' : bp.travFacetEdge τ = e := (Finset.mem_filter.mp hτ).2
          unfold PatternBlueprint.travFacetEdge at hτ'
          dsimp only at hτ'
          split_ifs at hτ'
          · exact congrArg Sigma.fst hτ'
          · exact congrArg Sigma.fst hτ'⟩⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      have h1 : bp.travFacetEdge τ₁ = e := (Finset.mem_filter.mp hτ₁).2
      have h2 : bp.travFacetEdge τ₂ = e := (Finset.mem_filter.mp hτ₂).2
      rcases τ₁ with ⟨f1, idx1, off1⟩
      rcases τ₂ with ⟨f2, idx2, off2⟩
      have hf : f1 = f2 := congrArg Sigma.fst heq
      subst hf
      have hidx' : idx1 = idx2 := by
        have hsub := congrArg (fun x : Tidx => x.2.1.1) heq
        exact Fin.ext hsub
      subst hidx'
      unfold PatternBlueprint.travFacetEdge at h1 h2
      dsimp only at h1 h2
      have heq12 := h1.trans h2.symm
      split_ifs at heq12 with hdir
      · have hpos : off1.1 = off2.1 := congrArg (fun x : BpEdge bp => x.2.1) heq12
        have hoff : off1 = off2 := Fin.ext hpos
        subst hoff
        rfl
      · have hpos : bp.chainLen ((bp.traversals f1)[idx1.1]'idx1.2).1 - 1 - off1.1 =
            bp.chainLen ((bp.traversals f1)[idx1.1]'idx1.2).1 - 1 - off2.1 :=
          congrArg (fun x : BpEdge bp => x.2.1) heq12
        have ho1 : off1.1 < bp.chainLen ((bp.traversals f1)[idx1.1]'idx1.2).1 := off1.2
        have ho2 : off2.1 < bp.chainLen ((bp.traversals f1)[idx1.1]'idx1.2).1 := off2.2
        have hoff : off1 = off2 := Fin.ext (by omega)
        subst hoff
        rfl
    · intro x _
      rcases x with ⟨f, ⟨idx, hci⟩⟩
      let t := (bp.traversals f)[idx.1]'idx.2
      have hlen : bp.chainLen t.1 = bp.chainLen e.1 := by rw [hci]
      let off : Fin (bp.chainLen t.1) :=
        if t.2 then ⟨e.2.1, by rw [hlen]; exact e.2.2⟩
        else ⟨bp.chainLen t.1 - 1 - e.2.1, by have := e.2.2; omega⟩
      refine ⟨⟨f, idx, off⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold PatternBlueprint.travFacetEdge
        change (if t.2 then (⟨t.1, off⟩ : BpEdge bp)
          else ⟨t.1, ⟨bp.chainLen t.1 - 1 - off.1, _⟩⟩) = e
        cases hdir : t.2
        · simp only [hdir, Bool.false_eq_true, ↓reduceIte, off]
          cases e with
          | mk eci epos =>
            dsimp only at hci
            subst hci
            refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
            dsimp only [t]
            have := epos.2
            omega
        · simp only [hdir, ↓reduceIte, off]
          cases e with
          | mk eci epos =>
            dsimp only at hci
            subst hci
            rfl
      · rfl
  change Sfilt.card = _
  rw [hcard1]
  simp only [Tidx, Fintype.card_sigma]
  refine Finset.sum_congr rfl ?_
  intro f _
  have hfilt : ∀ (l : List (Fin bp.numChains × Bool)),
      Fintype.card { idx : Fin l.length // (l[idx.1]'idx.2).1 = e.1 } =
        (l.filter (fun t => decide (t.1 = e.1))).length := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.filter_cons]
      by_cases ha : a.1 = e.1
      · simp only [ha, decide_true, ↓reduceIte, List.length_cons]
        rw [← ih]
        let eEquiv : { idx : Fin (a :: tl).length // ((a :: tl)[idx.1]'idx.2).1 = e.1 } ≃
            Option { idx : Fin tl.length // (tl[idx.1]'idx.2).1 = e.1 } :=
          { toFun := fun ⟨⟨i, hi⟩, h⟩ =>
              match i, hi, h with
              | 0, _, _ => none
              | i + 1, hi, h => some ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, h⟩
            invFun := fun
              | none => ⟨⟨0, Nat.zero_lt_succ _⟩, ha⟩
              | some ⟨⟨i, hi⟩, h⟩ => ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, h⟩
            left_inv := by
              rintro ⟨⟨i, hi⟩, h⟩
              cases i <;> rfl
            right_inv := by
              rintro (rfl | ⟨⟨i, hi⟩, h⟩) <;> rfl }
        exact (Fintype.card_congr eEquiv).trans Fintype.card_option
      · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [← ih]
        let eEquiv : { idx : Fin (a :: tl).length // ((a :: tl)[idx.1]'idx.2).1 = e.1 } ≃
            { idx : Fin tl.length // (tl[idx.1]'idx.2).1 = e.1 } :=
          { toFun := fun ⟨⟨i, hi⟩, h⟩ =>
              match i, hi, h with
              | 0, _, h => absurd h ha
              | i + 1, hi, h => ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, h⟩
            invFun := fun ⟨⟨i, hi⟩, h⟩ => ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, h⟩
            left_inv := by
              rintro ⟨⟨i, hi⟩, h⟩
              cases i
              · exact absurd h ha
              · rfl
            right_inv := by rintro ⟨⟨i, hi⟩, h⟩; rfl }
        exact Fintype.card_congr eEquiv
  exact hfilt (bp.traversals f)

lemma PatternBlueprint.sum_edge_mult (bp : PatternBlueprint K0 C_nat I L) :
    ∑ e : BpEdge bp, bp.chainMult e.1 = bp.totalLen := by
  have h1 : ∑ e : BpEdge bp, bp.chainMult e.1 =
      ∑ e : BpEdge bp, (Finset.univ.filter (fun ξ : BpFacet bp => bp.facetEdge ξ = e)).card :=
    Finset.sum_congr rfl (fun e _ => (bp.card_facets_over_edge e).symm)
  rw [h1, ← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion
        (fun e : BpEdge bp => Finset.univ.filter (fun ξ : BpFacet bp => bp.facetEdge ξ = e)) =
        Finset.univ := by
      ext ξ
      simp
    rw [huniv, Finset.card_univ]
    simp only [BpFacet, Fintype.card_sigma, Fintype.card_fin, PatternBlueprint.totalLen]
  · intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ξ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

lemma PatternBlueprint.stage_edge_sum (bp : PatternBlueprint K0 C_nat I L) :
    ∑ j ∈ Finset.Icc 1 bp.jStar, (bp.stageEdges j).card = bp.totalLen := by
  rw [← bp.sum_edge_mult]
  trans ∑ j ∈ Finset.Icc 1 bp.jStar, ∑ e : BpEdge bp, if j ≤ bp.chainMult e.1 then 1 else 0
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [PatternBlueprint.stageEdges]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hle : bp.chainMult e.1 ≤ bp.jStar :=
    Finset.le_sup (f := bp.chainMult) (Finset.mem_univ e.1)
  have hfilt : (Finset.Icc 1 bp.jStar).filter (fun j => j ≤ bp.chainMult e.1) =
      Finset.Icc 1 (bp.chainMult e.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.card_filter, hfilt, Nat.card_Icc]
  omega

/-- Endpoint continuity along consecutive facets within a path. -/
lemma PatternBlueprint.edgeSrc_zero (bp : PatternBlueprint K0 C_nat I L) (ci : Fin bp.numChains) :
    bp.edgeSrc ⟨ci, ⟨0, bp.hLen_pos ci⟩⟩ = Sum.inl (bp.chainSrc ci) := rfl

lemma PatternBlueprint.edgeDst_last (bp : PatternBlueprint K0 C_nat I L) (ci : Fin bp.numChains) :
    bp.edgeDst ⟨ci, ⟨bp.chainLen ci - 1, Nat.sub_lt (bp.hLen_pos ci) Nat.zero_lt_one⟩⟩ =
      Sum.inl (bp.chainDst ci) := by
  unfold PatternBlueprint.edgeDst PatternBlueprint.chainVertex
  have hpos := bp.hLen_pos ci
  have h0 : bp.chainLen ci ≠ 0 := by omega
  have h2 : bp.chainLen ci - 1 + 1 = bp.chainLen ci := by omega
  simp [h2, h0]

lemma PatternBlueprint.facet_step_match {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (f : Fin bp.k) (pos : ℕ) (h : pos + 1 < bp.pathLen f) :
    bp.facetStartV ⟨f, ⟨pos + 1, h⟩⟩ = bp.facetEndV ⟨f, ⟨pos, Nat.lt_of_succ_lt h⟩⟩ ∧
    bp.facetEdge ⟨f, ⟨pos + 1, h⟩⟩ ≠ bp.facetEdge ⟨f, ⟨pos, Nat.lt_of_succ_lt h⟩⟩ := by
  let ξ₁ : BpFacet bp := ⟨f, ⟨pos, Nat.lt_of_succ_lt h⟩⟩
  let ξ₂ : BpFacet bp := ⟨f, ⟨pos + 1, h⟩⟩
  let idx : Fin (bp.traversals f).length := (bp.facetEquiv ξ₁).2.1
  let off : Fin (bp.chainLen ((bp.traversals f)[idx.1]'idx.2).1) := (bp.facetEquiv ξ₁).2.2
  have hτ1_eq : bp.facetEquiv ξ₁ = ⟨f, idx, off⟩ := rfl
  have hpos1 : bp.travOffset f idx.1 + off.1 = pos := by
    have h1 := bp.facetEquiv.symm_apply_apply ξ₁
    exact congrArg (fun x : BpFacet bp => x.2.1) h1
  let t1 := (bp.traversals f)[idx.1]'idx.2
  by_cases hoff : off.1 + 1 < bp.chainLen t1.1
  · let τ₂ : BpTravFacet bp := ⟨f, idx, ⟨off.1 + 1, hoff⟩⟩
    have hξ2 : bp.facetEquiv ξ₂ = τ₂ := by
      apply bp.facetEquiv.symm.injective
      rw [bp.facetEquiv.symm_apply_apply]
      dsimp only [PatternBlueprint.facetEquiv, ξ₂, τ₂]
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      change pos + 1 = bp.travOffset f idx.1 + (off.1 + 1)
      omega
    have hdir1 : bp.facetDir ξ₁ = t1.2 := rfl
    have hdir2 : bp.facetDir ξ₂ = t1.2 := by
      change bp.travFacetDir (bp.facetEquiv ξ₂) = t1.2
      rw [hξ2]; rfl
    have hedge1 : bp.facetEdge ξ₁ =
        if t1.2 then ⟨t1.1, off⟩
        else ⟨t1.1, ⟨bp.chainLen t1.1 - 1 - off.1, by have : off.1 < bp.chainLen t1.1 := off.2; omega⟩⟩ := by
      change bp.travFacetEdge (bp.facetEquiv ξ₁) = _
      rw [hτ1_eq]; rfl
    have hedge2 : bp.facetEdge ξ₂ =
        if t1.2 then ⟨t1.1, ⟨off.1 + 1, hoff⟩⟩
        else ⟨t1.1, ⟨bp.chainLen t1.1 - 1 - (off.1 + 1), by omega⟩⟩ := by
      change bp.travFacetEdge (bp.facetEquiv ξ₂) = _
      rw [hξ2]; rfl
    change bp.facetStartV ξ₂ = bp.facetEndV ξ₁ ∧ bp.facetEdge ξ₂ ≠ bp.facetEdge ξ₁
    rw [PatternBlueprint.facetStartV, PatternBlueprint.facetEndV, hdir1, hdir2, hedge1, hedge2]
    cases hd : t1.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · unfold PatternBlueprint.edgeSrc PatternBlueprint.edgeDst
        congr 1
        dsimp only
        omega
      · intro he
        have hpos := congrArg (fun e : BpEdge bp => e.2.1) he
        dsimp only at hpos
        omega
    · simp only [↓reduceIte]
      constructor
      · rfl
      · intro he
        have hpos := congrArg (fun e : BpEdge bp => e.2.1) he
        dsimp only at hpos
        omega
  · have hoff_eq : off.1 + 1 = bp.chainLen t1.1 := by
      have : off.1 < bp.chainLen t1.1 := off.2
      omega
    have hidx_next : idx.1 + 1 < (bp.traversals f).length := by
      by_contra hge
      have hlast : idx.1 + 1 = (bp.traversals f).length := by have := idx.2; omega
      have htot : bp.travOffset f idx.1 + bp.chainLen t1.1 = bp.pathLen f := by
        have htake : (bp.traversals f).take (idx.1 + 1) = bp.traversals f :=
          List.take_of_length_le (le_of_eq hlast.symm)
        calc bp.travOffset f idx.1 + bp.chainLen t1.1
            = (((bp.traversals f).take idx.1).map (fun t => bp.chainLen t.1)).sum +
                ([(bp.traversals f)[idx.1]'idx.2].map (fun t => bp.chainLen t.1)).sum := by
                  simp [PatternBlueprint.travOffset, t1]
          _ = (((bp.traversals f).take (idx.1 + 1)).map (fun t => bp.chainLen t.1)).sum := by
                  rw [List.take_add_one, List.getElem?_eq_getElem idx.2, Option.toList_some,
                    List.map_append, List.sum_append]
          _ = bp.pathLen f := by rw [htake]; rfl
      omega
    let t2 := (bp.traversals f)[idx.1 + 1]'hidx_next
    let τ₂ : BpTravFacet bp := ⟨f, ⟨idx.1 + 1, hidx_next⟩, ⟨0, bp.hLen_pos t2.1⟩⟩
    have htake_succ : bp.travOffset f (idx.1 + 1) = bp.travOffset f idx.1 + bp.chainLen t1.1 := by
      unfold PatternBlueprint.travOffset
      rw [List.take_add_one, List.getElem?_eq_getElem idx.2, Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hξ2 : bp.facetEquiv ξ₂ = τ₂ := by
      apply bp.facetEquiv.symm.injective
      rw [bp.facetEquiv.symm_apply_apply]
      dsimp only [PatternBlueprint.facetEquiv, ξ₂, τ₂]
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      change pos + 1 = bp.travOffset f (idx.1 + 1) + 0
      omega
    have hval : bp.travStart t2 = bp.travEnd t1 ∧ t2 ≠ (t1.1, !t1.2) :=
      hv.trav_valid f idx.1 hidx_next
    have hdir1 : bp.facetDir ξ₁ = t1.2 := rfl
    have hdir2 : bp.facetDir ξ₂ = t2.2 := by
      change bp.travFacetDir (bp.facetEquiv ξ₂) = t2.2; rw [hξ2]; rfl
    have hedge1 : bp.facetEdge ξ₁ =
        if t1.2 then ⟨t1.1, ⟨bp.chainLen t1.1 - 1, Nat.sub_lt (bp.hLen_pos t1.1) Nat.zero_lt_one⟩⟩
        else ⟨t1.1, ⟨0, bp.hLen_pos t1.1⟩⟩ := by
      change bp.travFacetEdge (bp.facetEquiv ξ₁) = _
      rw [hτ1_eq]
      unfold PatternBlueprint.travFacetEdge
      change (if t1.2 then (⟨t1.1, off⟩ : BpEdge bp)
        else ⟨t1.1, ⟨bp.chainLen t1.1 - 1 - off.1, _⟩⟩) = _
      cases ht1 : t1.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        dsimp only; omega
      · simp only [↓reduceIte]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        dsimp only; omega
    have hedge2 : bp.facetEdge ξ₂ =
        if t2.2 then ⟨t2.1, ⟨0, bp.hLen_pos t2.1⟩⟩
        else ⟨t2.1, ⟨bp.chainLen t2.1 - 1, Nat.sub_lt (bp.hLen_pos t2.1) Nat.zero_lt_one⟩⟩ := by
      change bp.travFacetEdge (bp.facetEquiv ξ₂) = _
      rw [hξ2]
      unfold PatternBlueprint.travFacetEdge
      dsimp only [τ₂, t2]
      cases ((bp.traversals f)[idx.1 + 1]'hidx_next).2 <;> simp
    change bp.facetStartV ξ₂ = bp.facetEndV ξ₁ ∧ bp.facetEdge ξ₂ ≠ bp.facetEdge ξ₁
    rw [PatternBlueprint.facetStartV, PatternBlueprint.facetEndV, hdir1, hdir2, hedge1, hedge2]
    have hs2 : (if t2.2 then bp.edgeSrc (if t2.2 then ⟨t2.1, ⟨0, bp.hLen_pos t2.1⟩⟩
          else ⟨t2.1, ⟨bp.chainLen t2.1 - 1, Nat.sub_lt (bp.hLen_pos t2.1) Nat.zero_lt_one⟩⟩)
        else bp.edgeDst (if t2.2 then ⟨t2.1, ⟨0, bp.hLen_pos t2.1⟩⟩
          else ⟨t2.1, ⟨bp.chainLen t2.1 - 1, Nat.sub_lt (bp.hLen_pos t2.1) Nat.zero_lt_one⟩⟩)) =
        Sum.inl (bp.travStart t2) := by
      cases ht2 : t2.2 <;>
        simp [PatternBlueprint.travStart, ht2, bp.edgeSrc_zero, bp.edgeDst_last]
    have he1 : (if t1.2 then bp.edgeDst (if t1.2 then ⟨t1.1, ⟨bp.chainLen t1.1 - 1, Nat.sub_lt (bp.hLen_pos t1.1) Nat.zero_lt_one⟩⟩
          else ⟨t1.1, ⟨0, bp.hLen_pos t1.1⟩⟩)
        else bp.edgeSrc (if t1.2 then ⟨t1.1, ⟨bp.chainLen t1.1 - 1, Nat.sub_lt (bp.hLen_pos t1.1) Nat.zero_lt_one⟩⟩
          else ⟨t1.1, ⟨0, bp.hLen_pos t1.1⟩⟩)) =
        Sum.inl (bp.travEnd t1) := by
      cases ht1 : t1.2 <;>
        simp [PatternBlueprint.travEnd, ht1, bp.edgeSrc_zero, bp.edgeDst_last]
    constructor
    · rw [hs2, he1]
      exact congrArg Sum.inl hval.1
    · intro he
      by_cases hci : t2.1 = t1.1
      · have hdir_eq : t2.2 = t1.2 := by
          by_contra hne
          have hnot : t2.2 = !t1.2 := by cases ht1 : t1.2 <;> cases ht2 : t2.2 <;> simp_all
          exact hval.2 (Prod.ext hci hnot)
        have hlen1 : bp.chainLen t1.1 = 1 := by
          cases ht1 : t1.2
          · have ht2 : t2.2 = false := hdir_eq.trans ht1
            simp only [ht1, ht2, Bool.false_eq_true, ↓reduceIte] at he
            have hpos := congrArg (fun e : BpEdge bp => e.2.1) he
            dsimp only at hpos
            rw [hci] at hpos
            have := bp.hLen_pos t1.1
            omega
          · have ht2 : t2.2 = true := hdir_eq.trans ht1
            simp only [ht1, ht2, ↓reduceIte] at he
            have hpos := congrArg (fun e : BpEdge bp => e.2.1) he
            dsimp only at hpos
            have := bp.hLen_pos t1.1
            omega
        have hsrc_dst : bp.chainSrc t1.1 = bp.chainDst t1.1 := by
          have hv1 := hval.1
          unfold PatternBlueprint.travStart PatternBlueprint.travEnd at hv1
          rw [hci, hdir_eq] at hv1
          cases ht1 : t1.2
          · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hv1
            exact hv1.symm
          · simp only [ht1, ↓reduceIte] at hv1
            exact hv1
        have hloop := hv.isSimple_noLoop ⟨t1.1, ⟨0, bp.hLen_pos t1.1⟩⟩
        unfold PatternBlueprint.edgeSrc PatternBlueprint.edgeDst PatternBlueprint.chainVertex at hloop
        simp [hlen1, hsrc_dst] at hloop
      · have hc : (if t2.2 then (⟨t2.1, ⟨0, bp.hLen_pos t2.1⟩⟩ : BpEdge bp)
            else ⟨t2.1, ⟨bp.chainLen t2.1 - 1, Nat.sub_lt (bp.hLen_pos t2.1) Nat.zero_lt_one⟩⟩).1 = t2.1 := by
          split_ifs <;> rfl
        have hc' : (if t1.2 then (⟨t1.1, ⟨bp.chainLen t1.1 - 1, Nat.sub_lt (bp.hLen_pos t1.1) Nat.zero_lt_one⟩⟩ : BpEdge bp)
            else ⟨t1.1, ⟨0, bp.hLen_pos t1.1⟩⟩).1 = t1.1 := by
          split_ifs <;> rfl
        exact hci (hc.symm.trans ((congrArg Sigma.fst he).trans hc'))

/-- Wrap-around endpoint continuity for closed (non-root) paths. -/
lemma PatternBlueprint.facet_wrap_match {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (f : Fin bp.k) (hclosed : bp.hasRoot = true → f.1 ≠ 0)
    (hlen : 0 < bp.pathLen f) :
    bp.facetStartV ⟨f, ⟨0, hlen⟩⟩ =
      bp.facetEndV ⟨f, ⟨bp.pathLen f - 1, Nat.sub_lt hlen Nat.zero_lt_one⟩⟩ ∧
    bp.facetEdge ⟨f, ⟨0, hlen⟩⟩ ≠
      bp.facetEdge ⟨f, ⟨bp.pathLen f - 1, Nat.sub_lt hlen Nat.zero_lt_one⟩⟩ := by
  have htr_pos : 0 < (bp.traversals f).length :=
    List.length_pos_iff.mpr (hv.trav_nonempty f)
  set t0 := (bp.traversals f)[0]'htr_pos
  set tl := (bp.traversals f)[(bp.traversals f).length - 1]'(Nat.sub_lt htr_pos Nat.zero_lt_one)
  let τ0 : BpTravFacet bp := ⟨f, ⟨0, htr_pos⟩, ⟨0, bp.hLen_pos t0.1⟩⟩
  let τl : BpTravFacet bp :=
    ⟨f, ⟨(bp.traversals f).length - 1, Nat.sub_lt htr_pos Nat.zero_lt_one⟩,
      ⟨bp.chainLen tl.1 - 1, Nat.sub_lt (bp.hLen_pos tl.1) Nat.zero_lt_one⟩⟩
  have hξ0 : bp.facetEquiv ⟨f, ⟨0, hlen⟩⟩ = τ0 := by
    apply bp.facetEquiv.symm.injective
    rw [bp.facetEquiv.symm_apply_apply]
    dsimp only [PatternBlueprint.facetEquiv, τ0]
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Fin.ext
    simp
  have hξl : bp.facetEquiv ⟨f, ⟨bp.pathLen f - 1, Nat.sub_lt hlen Nat.zero_lt_one⟩⟩ = τl := by
    apply bp.facetEquiv.symm.injective
    rw [bp.facetEquiv.symm_apply_apply]
    dsimp only [PatternBlueprint.facetEquiv, τl]
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    change bp.pathLen f - 1 = bp.travOffset f ((bp.traversals f).length - 1) + (bp.chainLen tl.1 - 1)
    have htake : (bp.traversals f).take ((bp.traversals f).length - 1 + 1) = bp.traversals f :=
      List.take_of_length_le (by omega)
    have htot : bp.travOffset f ((bp.traversals f).length - 1) + bp.chainLen tl.1 = bp.pathLen f := by
      calc bp.travOffset f ((bp.traversals f).length - 1) + bp.chainLen tl.1
          = (((bp.traversals f).take ((bp.traversals f).length - 1)).map (fun t => bp.chainLen t.1)).sum +
              ([(bp.traversals f)[(bp.traversals f).length - 1]'(Nat.sub_lt htr_pos Nat.zero_lt_one)].map
                (fun t => bp.chainLen t.1)).sum := by
                simp [PatternBlueprint.travOffset, tl]
        _ = (((bp.traversals f).take ((bp.traversals f).length - 1 + 1)).map (fun t => bp.chainLen t.1)).sum := by
                rw [List.take_add_one, List.getElem?_eq_getElem (Nat.sub_lt htr_pos Nat.zero_lt_one),
                  Option.toList_some, List.map_append, List.sum_append]
        _ = bp.pathLen f := by rw [htake]; rfl
    have hlp := bp.hLen_pos tl.1
    omega
  have hval : bp.travStart t0 = bp.travEnd tl ∧ t0 ≠ (tl.1, !tl.2) :=
    hv.trav_closed f hclosed htr_pos
  have hdir0 : bp.facetDir ⟨f, ⟨0, hlen⟩⟩ = t0.2 := by
    change bp.travFacetDir (bp.facetEquiv _) = t0.2; rw [hξ0]; rfl
  have hdirl : bp.facetDir ⟨f, ⟨bp.pathLen f - 1, Nat.sub_lt hlen Nat.zero_lt_one⟩⟩ = tl.2 := by
    change bp.travFacetDir (bp.facetEquiv _) = tl.2; rw [hξl]; rfl
  have hedge0 : bp.facetEdge ⟨f, ⟨0, hlen⟩⟩ = bp.travFacetEdge τ0 := by
    change bp.travFacetEdge (bp.facetEquiv _) = _; rw [hξ0]
  have hedgel : bp.facetEdge ⟨f, ⟨bp.pathLen f - 1, Nat.sub_lt hlen Nat.zero_lt_one⟩⟩ =
      bp.travFacetEdge τl := by
    change bp.travFacetEdge (bp.facetEquiv _) = _; rw [hξl]
  rw [PatternBlueprint.facetStartV, PatternBlueprint.facetEndV, hdir0, hdirl, hedge0, hedgel]
  have hfe0 : bp.travFacetEdge τ0 =
      if t0.2 then ⟨t0.1, ⟨0, bp.hLen_pos t0.1⟩⟩
      else ⟨t0.1, ⟨bp.chainLen t0.1 - 1, Nat.sub_lt (bp.hLen_pos t0.1) Nat.zero_lt_one⟩⟩ := by
    unfold PatternBlueprint.travFacetEdge
    dsimp only [τ0, t0]
    cases ((bp.traversals f)[0]'htr_pos).2 <;> simp
  have hfel : bp.travFacetEdge τl =
      if tl.2 then ⟨tl.1, ⟨bp.chainLen tl.1 - 1, Nat.sub_lt (bp.hLen_pos tl.1) Nat.zero_lt_one⟩⟩
      else ⟨tl.1, ⟨0, bp.hLen_pos tl.1⟩⟩ := by
    unfold PatternBlueprint.travFacetEdge
    dsimp only [τl, tl]
    cases ((bp.traversals f)[(bp.traversals f).length - 1]'(Nat.sub_lt htr_pos Nat.zero_lt_one)).2 <;> simp
  rw [hfe0, hfel]
  have hs0 : (if t0.2 then bp.edgeSrc (if t0.2 then ⟨t0.1, ⟨0, bp.hLen_pos t0.1⟩⟩
        else ⟨t0.1, ⟨bp.chainLen t0.1 - 1, Nat.sub_lt (bp.hLen_pos t0.1) Nat.zero_lt_one⟩⟩)
      else bp.edgeDst (if t0.2 then ⟨t0.1, ⟨0, bp.hLen_pos t0.1⟩⟩
        else ⟨t0.1, ⟨bp.chainLen t0.1 - 1, Nat.sub_lt (bp.hLen_pos t0.1) Nat.zero_lt_one⟩⟩)) =
      Sum.inl (bp.travStart t0) := by
    cases ht0 : t0.2 <;>
      simp [PatternBlueprint.travStart, ht0, bp.edgeSrc_zero, bp.edgeDst_last]
  have hel : (if tl.2 then bp.edgeDst (if tl.2 then ⟨tl.1, ⟨bp.chainLen tl.1 - 1, Nat.sub_lt (bp.hLen_pos tl.1) Nat.zero_lt_one⟩⟩
        else ⟨tl.1, ⟨0, bp.hLen_pos tl.1⟩⟩)
      else bp.edgeSrc (if tl.2 then ⟨tl.1, ⟨bp.chainLen tl.1 - 1, Nat.sub_lt (bp.hLen_pos tl.1) Nat.zero_lt_one⟩⟩
        else ⟨tl.1, ⟨0, bp.hLen_pos tl.1⟩⟩)) =
      Sum.inl (bp.travEnd tl) := by
    cases htl : tl.2 <;>
      simp [PatternBlueprint.travEnd, htl, bp.edgeSrc_zero, bp.edgeDst_last]
  constructor
  · rw [hs0, hel]
    exact congrArg Sum.inl hval.1
  · intro he
    by_cases hci : t0.1 = tl.1
    · have hdir_eq : t0.2 = tl.2 := by
        by_contra hne
        have hnot : t0.2 = !tl.2 := by cases ht0 : t0.2 <;> cases htl : tl.2 <;> simp_all
        exact hval.2 (Prod.ext hci hnot)
      have hlen1 : bp.chainLen tl.1 = 1 := by
        cases htl : tl.2
        · have ht0 : t0.2 = false := hdir_eq.trans htl
          simp only [ht0, htl, Bool.false_eq_true, ↓reduceIte] at he
          have hpos := congrArg (fun e : BpEdge bp => e.2.1) he
          dsimp only at hpos
          rw [hci] at hpos
          have := bp.hLen_pos tl.1
          omega
        · have ht0 : t0.2 = true := hdir_eq.trans htl
          simp only [ht0, htl, ↓reduceIte] at he
          have hpos := congrArg (fun e : BpEdge bp => e.2.1) he
          dsimp only at hpos
          have := bp.hLen_pos tl.1
          omega
      have hsrc_dst : bp.chainSrc tl.1 = bp.chainDst tl.1 := by
        have hv1 := hval.1
        unfold PatternBlueprint.travStart PatternBlueprint.travEnd at hv1
        rw [hci, hdir_eq] at hv1
        cases htl : tl.2
        · simp only [htl, Bool.false_eq_true, ↓reduceIte] at hv1
          exact hv1.symm
        · simp only [htl, ↓reduceIte] at hv1
          exact hv1
      have hloop := hv.isSimple_noLoop ⟨tl.1, ⟨0, bp.hLen_pos tl.1⟩⟩
      unfold PatternBlueprint.edgeSrc PatternBlueprint.edgeDst PatternBlueprint.chainVertex at hloop
      simp [hlen1, hsrc_dst] at hloop
    · have hc0 : (if t0.2 then (⟨t0.1, ⟨0, bp.hLen_pos t0.1⟩⟩ : BpEdge bp)
          else ⟨t0.1, ⟨bp.chainLen t0.1 - 1, Nat.sub_lt (bp.hLen_pos t0.1) Nat.zero_lt_one⟩⟩).1 = t0.1 := by
        split_ifs <;> rfl
      have hcl : (if tl.2 then (⟨tl.1, ⟨bp.chainLen tl.1 - 1, Nat.sub_lt (bp.hLen_pos tl.1) Nat.zero_lt_one⟩⟩ : BpEdge bp)
          else ⟨tl.1, ⟨0, bp.hLen_pos tl.1⟩⟩).1 = tl.1 := by
        split_ifs <;> rfl
      exact hci (hc0.symm.trans ((congrArg Sigma.fst he).trans hcl))

lemma PatternBlueprint.pathLen_pos {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε) (f : Fin bp.k) :
    0 < bp.pathLen f := by
  unfold PatternBlueprint.pathLen
  cases hl : bp.traversals f with
  | nil => exact absurd hl (hv.trav_nonempty f)
  | cons t tl =>
    simp only [List.map_cons, List.sum_cons]
    have := bp.hLen_pos t.1
    omega

/-- Vertex budget lemma (`lem:budget`): `∑_j |V(Δ_j)| ≤ H + ι_root`. -/
theorem PatternBlueprint.vertex_budget {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε) :
    ∑ j ∈ Finset.Icc 1 bp.jStar, (bp.stageVerts j).card ≤
      bp.totalLen + if bp.hasRoot then 1 else 0 := by
  let maxM : BpVertex bp → ℕ := fun v => (bp.incEdges v).sup (fun e => bp.chainMult e.1)
  have hsumV : ∑ j ∈ Finset.Icc 1 bp.jStar, (bp.stageVerts j).card =
      ∑ v : BpVertex bp, maxM v := by
    trans ∑ j ∈ Finset.Icc 1 bp.jStar, ∑ v : BpVertex bp, if j ≤ maxM v then 1 else 0
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      simp only [Finset.mem_Icc] at hj
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [PatternBlueprint.stageVerts, PatternBlueprint.stageEdges, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, hje, hinc⟩
        exact le_trans hje (Finset.le_sup (f := fun e : BpEdge bp => bp.chainMult e.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩))
      · intro hle
        have hpos : 0 < maxM v := lt_of_lt_of_le hj.1 hle
        have hne : (bp.incEdges v).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          simp [maxM, hempty] at hpos
        obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup (bp.incEdges v) hne
          (fun e : BpEdge bp => bp.chainMult e.1)
        simp only [PatternBlueprint.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨e, hle.trans_eq hmax, he⟩
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hle : maxM v ≤ bp.jStar := by
      apply Finset.sup_le
      intro e _
      exact Finset.le_sup (f := bp.chainMult) (Finset.mem_univ e.1)
    have hfilt : (Finset.Icc 1 bp.jStar).filter (fun j => j ≤ maxM v) = Finset.Icc 1 (maxM v) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.card_filter, hfilt, Nat.card_Icc]
    omega
  rw [hsumV]
  have hf0len : 0 < bp.pathLen ⟨0, bp.hk_pos⟩ := bp.pathLen_pos hv ⟨0, bp.hk_pos⟩
  let rootFirst : BpFacet bp := ⟨⟨0, bp.hk_pos⟩, ⟨0, hf0len⟩⟩
  let rootLast : BpFacet bp :=
    ⟨⟨0, bp.hk_pos⟩, ⟨bp.pathLen ⟨0, bp.hk_pos⟩ - 1, Nat.sub_lt hf0len Nat.zero_lt_one⟩⟩
  let kArr : BpVertex bp → ℕ :=
    fun v => if bp.hasRoot = true ∧ bp.facetEndV rootLast = v then 1 else 0
  let kDep : BpVertex bp → ℕ :=
    fun v => if bp.hasRoot = true ∧ bp.facetStartV rootFirst = v then 1 else 0
  have hlocal : ∀ v : BpVertex bp,
      2 * maxM v ≤ (∑ e ∈ bp.incEdges v, bp.chainMult e.1) + kArr v + kDep v := by
    intro v
    by_cases hne : (bp.incEdges v).Nonempty
    · obtain ⟨e0, he0, hmax⟩ := Finset.exists_mem_eq_sup (bp.incEdges v) hne
        (fun e : BpEdge bp => bp.chainMult e.1)
      dsimp only [maxM]
      rw [hmax]
      let Arr : Finset (BpFacet bp) := Finset.univ.filter (fun ξ => bp.facetEndV ξ = v)
      let Dep : Finset (BpFacet bp) := Finset.univ.filter (fun ξ => bp.facetStartV ξ = v)
      have hsplit : ∀ e ∈ bp.incEdges v,
          bp.chainMult e.1 =
            (Arr.filter (fun ξ => bp.facetEdge ξ = e)).card +
            (Dep.filter (fun ξ => bp.facetEdge ξ = e)).card := by
        intro e he
        rw [← bp.card_facets_over_edge e]
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext ξ
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Arr, Dep]
          constructor
          · intro hξ
            subst hξ
            simp only [PatternBlueprint.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
            unfold PatternBlueprint.facetEndV PatternBlueprint.facetStartV
            cases bp.facetDir ξ <;> simp only [Bool.false_eq_true, ↓reduceIte, and_true]
            · exact he
            · exact he.symm
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · rw [Finset.disjoint_left]
          intro ξ h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Arr, Dep] at h1 h2
          have hne_end := hv.isSimple_noLoop (bp.facetEdge ξ)
          unfold PatternBlueprint.facetEndV at h1
          unfold PatternBlueprint.facetStartV at h2
          cases hd : bp.facetDir ξ
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h1 h2
            exact hne_end (h1.1.trans h2.1.symm)
          · simp only [hd, ↓reduceIte] at h1 h2
            exact hne_end (h2.1.trans h1.1.symm)
      have hArr_e0 : (Arr.filter (fun ξ => bp.facetEdge ξ = e0)).card ≤
          (Dep.filter (fun ξ => bp.facetEdge ξ ≠ e0)).card + kArr v := by
        let S := (Arr.filter (fun ξ => bp.facetEdge ξ = e0)).filter
          (fun ξ => ¬ (bp.hasRoot = true ∧ ξ = rootLast))
        have hS : (Arr.filter (fun ξ => bp.facetEdge ξ = e0)).card ≤ S.card + kArr v := by
          by_cases hrl : bp.hasRoot = true ∧ rootLast ∈ Arr.filter (fun ξ => bp.facetEdge ξ = e0)
          · have hkv : kArr v = 1 := by
              simp only [Finset.mem_filter, Arr, Finset.mem_univ, true_and] at hrl
              simp [kArr, hrl.1, hrl.2.1]
            have hsub : Arr.filter (fun ξ => bp.facetEdge ξ = e0) ⊆ insert rootLast S := by
              intro ξ hξ
              by_cases hq : ξ = rootLast
              · subst hq; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hξ, fun h => hq h.2⟩)
            have hc := Finset.card_le_card hsub
            have hi := Finset.card_insert_le rootLast S
            omega
          · have heq : S = Arr.filter (fun ξ => bp.facetEdge ξ = e0) := by
              ext ξ
              simp only [S, Finset.mem_filter, and_iff_left_iff_imp]
              intro hξ hbad
              exact hrl ⟨hbad.1, hbad.2 ▸ Finset.mem_filter.mpr hξ⟩
            rw [heq]
            omega
        refine le_trans hS (Nat.add_le_add_right ?_ _)
        let nxt : BpFacet bp → BpFacet bp := fun ξ =>
          if hlt : ξ.2.1 + 1 < bp.pathLen ξ.1 then
            ⟨ξ.1, ⟨ξ.2.1 + 1, hlt⟩⟩
          else
            ⟨ξ.1, ⟨0, bp.pathLen_pos hv ξ.1⟩⟩
        refine Finset.card_le_card_of_injOn nxt ?_ ?_
        · intro ξ hξ
          rw [Finset.mem_coe] at hξ
          simp only [S, Arr, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
          rcases hξ with ⟨⟨hend, he_eq⟩, hnotlast⟩
          rw [Finset.mem_coe]
          simp only [Dep, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [nxt]
          by_cases hlt : ξ.2.1 + 1 < bp.pathLen ξ.1
          · simp only [hlt, ↓reduceDIte]
            have hstep := bp.facet_step_match hv ξ.1 ξ.2.1 hlt
            rw [← he_eq]
            exact ⟨hstep.1.trans hend, hstep.2⟩
          · simp only [hlt, ↓reduceDIte]
            have hpos_last : ξ.2.1 = bp.pathLen ξ.1 - 1 := by have := ξ.2.2; omega
            have hclosed : bp.hasRoot = true → ξ.1.1 ≠ 0 := by
              intro hr hf0
              apply hnotlast
              refine ⟨hr, ?_⟩
              cases ξ with
              | mk f p =>
                dsimp only at hf0 hpos_last
                have hfeq : f = ⟨0, bp.hk_pos⟩ := Fin.ext hf0
                subst hfeq
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hpos_last))
            have hwrap := bp.facet_wrap_match hv ξ.1 hclosed (bp.pathLen_pos hv ξ.1)
            have hξeq : (⟨ξ.1, ⟨bp.pathLen ξ.1 - 1,
                Nat.sub_lt (bp.pathLen_pos hv ξ.1) Nat.zero_lt_one⟩⟩ : BpFacet bp) = ξ := by
              cases ξ with
              | mk f p =>
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hpos_last.symm))
            rw [hξeq] at hwrap
            rw [← he_eq]
            exact ⟨hwrap.1.trans hend, hwrap.2⟩
        · intro ξ₁ _ ξ₂ _ hnxt
          rcases ξ₁ with ⟨f1, ⟨p1, hp1⟩⟩
          rcases ξ₂ with ⟨f2, ⟨p2, hp2⟩⟩
          dsimp only [nxt] at hnxt
          have hfeq : f1 = f2 := by
            split_ifs at hnxt <;> exact congrArg Sigma.fst hnxt
          subst hfeq
          by_cases h1 : p1 + 1 < bp.pathLen f1 <;> by_cases h2 : p2 + 1 < bp.pathLen f1
          · simp only [h1, h2, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and,
              Fin.mk.injEq] at hnxt
            have : p1 = p2 := by omega
            subst this; rfl
          · simp only [h1, h2, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and,
              Fin.mk.injEq] at hnxt
            omega
          · simp only [h1, h2, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and,
              Fin.mk.injEq] at hnxt
            omega
          · have : p1 = p2 := by omega
            subst this; rfl
      have hDep_e0 : (Dep.filter (fun ξ => bp.facetEdge ξ = e0)).card ≤
          (Arr.filter (fun ξ => bp.facetEdge ξ ≠ e0)).card + kDep v := by
        let S := (Dep.filter (fun ξ => bp.facetEdge ξ = e0)).filter
          (fun ξ => ¬ (bp.hasRoot = true ∧ ξ = rootFirst))
        have hS : (Dep.filter (fun ξ => bp.facetEdge ξ = e0)).card ≤ S.card + kDep v := by
          by_cases hrf : bp.hasRoot = true ∧ rootFirst ∈ Dep.filter (fun ξ => bp.facetEdge ξ = e0)
          · have hkv : kDep v = 1 := by
              simp only [Finset.mem_filter, Dep, Finset.mem_univ, true_and] at hrf
              simp [kDep, hrf.1, hrf.2.1]
            have hsub : Dep.filter (fun ξ => bp.facetEdge ξ = e0) ⊆ insert rootFirst S := by
              intro ξ hξ
              by_cases hq : ξ = rootFirst
              · subst hq; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hξ, fun h => hq h.2⟩)
            have hc := Finset.card_le_card hsub
            have hi := Finset.card_insert_le rootFirst S
            omega
          · have heq : S = Dep.filter (fun ξ => bp.facetEdge ξ = e0) := by
              ext ξ
              simp only [S, Finset.mem_filter, and_iff_left_iff_imp]
              intro hξ hbad
              exact hrf ⟨hbad.1, hbad.2 ▸ Finset.mem_filter.mpr hξ⟩
            rw [heq]
            omega
        refine le_trans hS (Nat.add_le_add_right ?_ _)
        let prv : BpFacet bp → BpFacet bp := fun ξ =>
          if hgt : 0 < ξ.2.1 then
            ⟨ξ.1, ⟨ξ.2.1 - 1, by have := ξ.2.2; omega⟩⟩
          else
            ⟨ξ.1, ⟨bp.pathLen ξ.1 - 1, Nat.sub_lt (bp.pathLen_pos hv ξ.1) Nat.zero_lt_one⟩⟩
        refine Finset.card_le_card_of_injOn prv ?_ ?_
        · intro ξ hξ
          rw [Finset.mem_coe] at hξ
          simp only [S, Dep, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
          rcases hξ with ⟨⟨hstart, he_eq⟩, hnotfirst⟩
          rw [Finset.mem_coe]
          simp only [Arr, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [prv]
          by_cases hgt : 0 < ξ.2.1
          · simp only [hgt, ↓reduceDIte]
            have hlt : (ξ.2.1 - 1) + 1 < bp.pathLen ξ.1 := by have := ξ.2.2; omega
            have hstep := bp.facet_step_match hv ξ.1 (ξ.2.1 - 1) hlt
            have hξeq : (⟨ξ.1, ⟨ξ.2.1 - 1 + 1, hlt⟩⟩ : BpFacet bp) = ξ := by
              cases ξ with
              | mk f p =>
                exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only at hgt ⊢; omega)))
            rw [hξeq] at hstep
            rw [← he_eq]
            exact ⟨hstep.1.symm.trans hstart, hstep.2.symm⟩
          · simp only [hgt, ↓reduceDIte]
            have hpos0 : ξ.2.1 = 0 := by omega
            have hclosed : bp.hasRoot = true → ξ.1.1 ≠ 0 := by
              intro hr hf0
              apply hnotfirst
              refine ⟨hr, ?_⟩
              cases ξ with
              | mk f p =>
                dsimp only at hf0 hpos0
                have hfeq : f = ⟨0, bp.hk_pos⟩ := Fin.ext hf0
                subst hfeq
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hpos0))
            have hwrap := bp.facet_wrap_match hv ξ.1 hclosed (bp.pathLen_pos hv ξ.1)
            have hξeq : (⟨ξ.1, ⟨0, bp.pathLen_pos hv ξ.1⟩⟩ : BpFacet bp) = ξ := by
              cases ξ with
              | mk f p =>
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hpos0.symm))
            rw [hξeq] at hwrap
            rw [← he_eq]
            exact ⟨hwrap.1.symm.trans hstart, hwrap.2.symm⟩
        · intro ξ₁ _ ξ₂ _ hprv
          rcases ξ₁ with ⟨f1, ⟨p1, hp1⟩⟩
          rcases ξ₂ with ⟨f2, ⟨p2, hp2⟩⟩
          dsimp only [prv] at hprv
          have hfeq : f1 = f2 := by
            split_ifs at hprv <;> exact congrArg Sigma.fst hprv
          subst hfeq
          by_cases h1 : 0 < p1 <;> by_cases h2 : 0 < p2
          · simp only [h1, h2, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and,
              Fin.mk.injEq] at hprv
            have : p1 = p2 := by omega
            subst this; rfl
          · simp only [h1, h2, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and,
              Fin.mk.injEq] at hprv
            omega
          · simp only [h1, h2, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and,
              Fin.mk.injEq] at hprv
            omega
          · have : p1 = p2 := by omega
            subst this; rfl
      have hsum_inc : ∑ e ∈ bp.incEdges v, bp.chainMult e.1 = Arr.card + Dep.card := by
        have h1 := Finset.sum_congr rfl hsplit
        rw [h1, Finset.sum_add_distrib]
        have hA : ∑ e ∈ bp.incEdges v, (Arr.filter (fun ξ => bp.facetEdge ξ = e)).card = Arr.card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext ξ
            simp only [Finset.mem_biUnion, Finset.mem_filter, PatternBlueprint.incEdges,
              Finset.mem_univ, true_and, Arr]
            constructor
            · rintro ⟨_, _, hξ, _⟩; exact hξ
            · intro hξ
              refine ⟨bp.facetEdge ξ, ?_, hξ, rfl⟩
              unfold PatternBlueprint.facetEndV at hξ
              cases hd : bp.facetDir ξ
              · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hξ
                exact Or.inl hξ
              · simp only [hd, ↓reduceIte] at hξ
                exact Or.inr hξ
          · intro e₁ _ e₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro ξ h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        have hD : ∑ e ∈ bp.incEdges v, (Dep.filter (fun ξ => bp.facetEdge ξ = e)).card = Dep.card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext ξ
            simp only [Finset.mem_biUnion, Finset.mem_filter, PatternBlueprint.incEdges,
              Finset.mem_univ, true_and, Dep]
            constructor
            · rintro ⟨_, _, hξ, _⟩; exact hξ
            · intro hξ
              refine ⟨bp.facetEdge ξ, ?_, hξ, rfl⟩
              unfold PatternBlueprint.facetStartV at hξ
              cases hd : bp.facetDir ξ
              · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hξ
                exact Or.inr hξ
              · simp only [hd, ↓reduceIte] at hξ
                exact Or.inl hξ
          · intro e₁ _ e₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro ξ h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        rw [hA, hD]
      have hArr_tot : (Arr.filter (fun ξ => bp.facetEdge ξ = e0)).card +
          (Arr.filter (fun ξ => bp.facetEdge ξ ≠ e0)).card = Arr.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext ξ
          simp only [Finset.mem_union, Finset.mem_filter]
          tauto
        · rw [Finset.disjoint_left]
          intro ξ h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact h2.2 h1.2
      have hDep_tot : (Dep.filter (fun ξ => bp.facetEdge ξ = e0)).card +
          (Dep.filter (fun ξ => bp.facetEdge ξ ≠ e0)).card = Dep.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext ξ
          simp only [Finset.mem_union, Finset.mem_filter]
          tauto
        · rw [Finset.disjoint_left]
          intro ξ h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact h2.2 h1.2
      have he0_split := hsplit e0 he0
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [maxM, hne]
  have hsum_all := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (BpVertex bp))) => hlocal v)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  have hdouble : ∑ v : BpVertex bp, ∑ e ∈ bp.incEdges v, bp.chainMult e.1 = 2 * bp.totalLen := by
    rw [← bp.sum_edge_mult, Finset.mul_sum]
    trans ∑ v : BpVertex bp, ∑ e : BpEdge bp,
        if bp.edgeSrc e = v ∨ bp.edgeDst e = v then bp.chainMult e.1 else 0
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      simp [PatternBlueprint.incEdges, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    have hne := hv.isSimple_noLoop e
    have hpair : (Finset.univ.filter (fun v : BpVertex bp => bp.edgeSrc e = v ∨ bp.edgeDst e = v)) =
        {bp.edgeSrc e, bp.edgeDst e} := by
      ext v
      simp [eq_comm]
    rw [← Finset.sum_filter, hpair, Finset.sum_pair hne]
    ring
  have hkArr_sum : ∑ v : BpVertex bp, kArr v = if bp.hasRoot then 1 else 0 := by
    by_cases hr : bp.hasRoot = true
    · simp [kArr, hr]
    · simp [kArr, hr]
  have hkDep_sum : ∑ v : BpVertex bp, kDep v = if bp.hasRoot then 1 else 0 := by
    by_cases hr : bp.hasRoot = true
    · simp [kDep, hr]
    · simp [kDep, hr]
  rw [hdouble, hkArr_sum, hkDep_sum] at hsum_all
  omega

lemma PatternBlueprint.vertex_budget_int {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε) :
    ∑ j ∈ Finset.Icc 1 bp.jStar,
      (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ)) ≤
      if bp.hasRoot then (1 : ℤ) else 0 := by
  rw [Finset.sum_sub_distrib]
  have hV := bp.vertex_budget hv
  have hE := bp.stage_edge_sum
  have hVz : (∑ j ∈ Finset.Icc 1 bp.jStar, ((bp.stageVerts j).card : ℤ)) ≤
      (bp.totalLen : ℤ) + if bp.hasRoot then (1 : ℤ) else 0 := by
    have : (∑ j ∈ Finset.Icc 1 bp.jStar, ((bp.stageVerts j).card : ℤ)) =
        ((∑ j ∈ Finset.Icc 1 bp.jStar, (bp.stageVerts j).card : ℕ) : ℤ) := by
      push_cast; rfl
    rw [this]
    cases h : bp.hasRoot <;> simp [h] at hV ⊢ <;> omega
  have hEz : (∑ j ∈ Finset.Icc 1 bp.jStar, ((bp.stageEdges j).card : ℤ)) = (bp.totalLen : ℤ) := by
    have : (∑ j ∈ Finset.Icc 1 bp.jStar, ((bp.stageEdges j).card : ℤ)) =
        ((∑ j ∈ Finset.Icc 1 bp.jStar, (bp.stageEdges j).card : ℕ) : ℤ) := by
      push_cast; rfl
    rw [this, hE]
  linarith

end StagesAndBudget

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound
