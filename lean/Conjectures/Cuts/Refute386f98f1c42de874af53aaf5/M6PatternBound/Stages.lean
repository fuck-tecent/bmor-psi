import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound.ConstraintGraph
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph

/-!
# M6 Submodule 8: Stage Embeddings, Stage Expectations & Multi-Stage Summation

Proves:
- `realizes_implies_stagePairs_pos`: any realization of a weighted pattern restricts to
  each stage `j`
- `stage_embed_bound` (`lem:embed`): expected embeddings of stage `Δ_j` with fixed
  permitted stage labeling `ℓ_j`
- `stage_expectation_bound` (`lem:stage`): expected number `N_j` of stage embeddings
  bounded by `stageErrFactor * stageNPlus`
- `sum_log_stageNPlus_le` (`lem:sum`): summation of `log (stageNPlus)` across stages
  `1 ≤ j ≤ j_*`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section StageDefs

variable {K0 C_nat I L : ℕ}

/-- A full edge labeling `ℓ` is permitted for weighted pattern `wp` if it is admissible
    and every piece word falls in its prescribed weight bin. -/
def IsPermitted {D : TwoPartDesign} (wp : WeightedPattern D K0 C_nat I L)
    (ht : 1 ≤ wp.bp.pieceLen) (ℓ : BpEdge wp.bp → SignedLetter D.S) : Prop :=
  wp.bp.IsAdmissible ℓ ∧
  ∀ β : BpPiece wp.bp, weightBin D (pieceWord wp.bp ht ℓ β) = (wp.dBin β).1

/-- Configuration `Φ` realizes weighted pattern `wp` if there is a blueprint realization
    whose induced edge labeling is permitted. -/
def WeightedPattern.Realizes (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (wp : WeightedPattern D K0 C_nat I L) (ht : 1 ≤ wp.bp.pieceLen) : Prop :=
  ∃ R : BpRealization D r Φ wp.bp, IsPermitted wp ht R.ℓ

/-- A stage-`j` edge labeling is permitted if it is the restriction of a full permitted labeling. -/
def IsPermittedStageLabel (D : TwoPartDesign) (wp : WeightedPattern D K0 C_nat I L)
    (ht : 1 ≤ wp.bp.pieceLen) (j : ℕ)
    (ℓ_j : {e : BpEdge wp.bp // e ∈ wp.bp.stageEdges j} → SignedLetter D.S) : Prop :=
  ∃ ℓ : BpEdge wp.bp → SignedLetter D.S,
    IsPermitted wp ht ℓ ∧ ∀ e : {e : BpEdge wp.bp // e ∈ wp.bp.stageEdges j}, ℓ_j e = ℓ e.1

lemma edgeSrc_mem_stageVerts {bp : PatternBlueprint K0 C_nat I L} {j : ℕ}
    {e : BpEdge bp} (he : e ∈ bp.stageEdges j) :
    bp.edgeSrc e ∈ bp.stageVerts j := by
  unfold PatternBlueprint.stageVerts
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩

lemma edgeDst_mem_stageVerts {bp : PatternBlueprint K0 C_nat I L} {j : ℕ}
    {e : BpEdge bp} (he : e ∈ bp.stageEdges j) :
    bp.edgeDst e ∈ bp.stageVerts j := by
  unfold PatternBlueprint.stageVerts
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr rfl⟩

lemma rootEnd_mem_stageVerts_one {C ε : ℝ} {bp : PatternBlueprint K0 C_nat I L}
    (hv : bp.IsValid C ε) (hr : bp.hasRoot = true) :
    Sum.inl bp.rootEnd ∈ bp.stageVerts 1 := by
  have htr_pos : 0 < (bp.traversals ⟨0, bp.hk_pos⟩).length :=
    List.length_pos_iff.mpr (hv.trav_nonempty ⟨0, bp.hk_pos⟩)
  let t0 := (bp.traversals ⟨0, bp.hk_pos⟩)[0]'htr_pos
  have hstart : bp.travStart t0 = bp.rootEnd := hv.root_start hr htr_pos
  have hmult : 1 ≤ bp.chainMult t0.1 := hv.chainMult_pos t0.1
  unfold PatternBlueprint.travStart at hstart
  cases hd : t0.2
  · simp only [hd, Bool.false_eq_true, ite_false] at hstart
    let e : BpEdge bp := ⟨t0.1, ⟨bp.chainLen t0.1 - 1, Nat.sub_lt (bp.hLen_pos t0.1) Nat.zero_lt_one⟩⟩
    have he : e ∈ bp.stageEdges 1 := by
      unfold PatternBlueprint.stageEdges
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmult⟩
    have hdst : bp.edgeDst e = Sum.inl bp.rootEnd := by
      rw [bp.edgeDst_last, hstart]
    rw [← hdst]
    exact edgeDst_mem_stageVerts he
  · simp only [hd, ite_true] at hstart
    let e : BpEdge bp := ⟨t0.1, ⟨0, bp.hLen_pos t0.1⟩⟩
    have he : e ∈ bp.stageEdges 1 := by
      unfold PatternBlueprint.stageEdges
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmult⟩
    have hsrc : bp.edgeSrc e = Sum.inl bp.rootEnd := by
      rw [bp.edgeSrc_zero, hstart]
    rw [← hsrc]
    exact edgeSrc_mem_stageVerts he

lemma jStar_pos_of_valid {C ε : ℝ} {bp : PatternBlueprint K0 C_nat I L}
    (hv : bp.IsValid C ε) (hL : 1 ≤ L) : 1 ≤ bp.jStar := by
  have hpos : 0 < ∑ e : BpEdge bp, bp.chainMult e.1 := by
    rw [bp.sum_edge_mult]; have := hv.totalLen_ge; omega
  obtain ⟨e, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  exact le_trans (hv.chainMult_pos e.1) (Finset.le_sup (f := bp.chainMult) (Finset.mem_univ e.1))

lemma mem_stageVerts_inr_iff {bp : PatternBlueprint K0 C_nat I L} {j : ℕ}
    (ci : Fin bp.numChains) (q : Fin (bp.chainLen ci - 1)) :
    Sum.inr ⟨ci, q⟩ ∈ bp.stageVerts j ↔ j ≤ bp.chainMult ci := by
  unfold PatternBlueprint.stageVerts PatternBlueprint.stageEdges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, hje, hinc⟩
    have hci : e.1 = ci := by
      rcases hinc with hs | hd
      · unfold PatternBlueprint.edgeSrc PatternBlueprint.chainVertex at hs
        by_cases h0 : e.2.1 = 0
        · simp only [h0, ↓reduceDIte] at hs; cases hs
        · by_cases he : e.2.1 = bp.chainLen e.1
          · simp only [h0, ↓reduceDIte] at hs; simp only [he, ↓reduceDIte] at hs; cases hs
          · simp only [h0, he, ↓reduceDIte] at hs; exact congrArg Sigma.fst (Sum.inr.inj hs)
      · unfold PatternBlueprint.edgeDst PatternBlueprint.chainVertex at hd
        by_cases h0 : e.2.1 + 1 = 0
        · simp only [h0, ↓reduceDIte] at hd; cases hd
        · by_cases he : e.2.1 + 1 = bp.chainLen e.1
          · simp only [h0, ↓reduceDIte] at hd; simp only [he, ↓reduceDIte] at hd; cases hd
          · simp only [h0, he, ↓reduceDIte] at hd; exact congrArg Sigma.fst (Sum.inr.inj hd)
    exact hci ▸ hje
  · intro hje
    refine ⟨⟨ci, ⟨q.1, by have := q.2; omega⟩⟩, hje, Or.inr ?_⟩
    unfold PatternBlueprint.edgeDst PatternBlueprint.chainVertex
    have hq := q.2
    have h1 : ¬ q.1 + 1 = 0 := by omega
    have h2 : ¬ q.1 + 1 = bp.chainLen ci := by omega
    simp only [h1, h2, ↓reduceDIte]
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))

lemma edgeDst_interior {bp : PatternBlueprint K0 C_nat I L}
    (ci : Fin bp.numChains) (q : Fin (bp.chainLen ci - 1)) :
    bp.edgeDst ⟨ci, ⟨q.1, by have := q.2; omega⟩⟩ = Sum.inr ⟨ci, q⟩ := by
  unfold PatternBlueprint.edgeDst PatternBlueprint.chainVertex
  have hq := q.2
  have h1 : ¬ q.1 + 1 = 0 := by omega
  have h2 : ¬ q.1 + 1 = bp.chainLen ci := by omega
  simp only [h1, h2, ↓reduceDIte]
  exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))

lemma edgeSrc_interior {bp : PatternBlueprint K0 C_nat I L}
    (ci : Fin bp.numChains) (q : Fin (bp.chainLen ci - 1)) :
    bp.edgeSrc ⟨ci, ⟨q.1 + 1, by have := q.2; omega⟩⟩ = Sum.inr ⟨ci, q⟩ := by
  unfold PatternBlueprint.edgeSrc PatternBlueprint.chainVertex
  have hq := q.2
  have h1 : ¬ q.1 + 1 = 0 := by omega
  have h2 : ¬ q.1 + 1 = bp.chainLen ci := by omega
  simp only [h1, h2, ↓reduceDIte]
  exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))

/-- Predicate asserting that `(ψ, ℓ_j)` is a valid vertex-injective labeled embedding of stage `Δ_j`
    into `configGraph D r Φ`. -/
def IsStageEmbed (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (bp : PatternBlueprint K0 C_nat I L) (j : ℕ)
    (ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r)
    (ℓ_j : {e : BpEdge bp // e ∈ bp.stageEdges j} → SignedLetter D.S) : Prop :=
  Function.Injective ψ ∧
  (∀ v : {v : BpVertex bp // v ∈ bp.stageVerts j}, (ψ v).isRight = bp.vertexPart v.1) ∧
  (∀ (_hj1 : j = 1) (_hr : bp.hasRoot = true) (hmem : Sum.inl bp.rootEnd ∈ bp.stageVerts j),
    ψ ⟨Sum.inl bp.rootEnd, hmem⟩ = Sum.inr (D.xB r)) ∧
  (∀ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
    (configGraph D r Φ).step
      (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩) (ℓ_j e) =
      some (ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩))

/-- Finset of all stage-`j` labeled embeddings `(ψ, ℓ_j)` in `Φ` with permitted `ℓ_j`. -/
noncomputable def StagePairs (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (wp : WeightedPattern D K0 C_nat I L) (ht : 1 ≤ wp.bp.pieceLen) (j : ℕ) :
    Finset (({v : BpVertex wp.bp // v ∈ wp.bp.stageVerts j} → D.VA r ⊕ D.VB r) ×
            ({e : BpEdge wp.bp // e ∈ wp.bp.stageEdges j} → SignedLetter D.S)) :=
  letI := Classical.decPred
    (fun p : ({v : BpVertex wp.bp // v ∈ wp.bp.stageVerts j} → D.VA r ⊕ D.VB r) ×
             ({e : BpEdge wp.bp // e ∈ wp.bp.stageEdges j} → SignedLetter D.S) =>
      IsPermittedStageLabel D wp ht j p.2 ∧ IsStageEmbed D r Φ wp.bp j p.1 p.2)
  Finset.univ.filter (fun p =>
    IsPermittedStageLabel D wp ht j p.2 ∧ IsStageEmbed D r Φ wp.bp j p.1 p.2)

lemma mem_stagePairs {D : TwoPartDesign} {r : ℕ} {Φ : ConfigSpace D r}
    {wp : WeightedPattern D K0 C_nat I L} {ht : 1 ≤ wp.bp.pieceLen} {j : ℕ}
    {p : ({v : BpVertex wp.bp // v ∈ wp.bp.stageVerts j} → D.VA r ⊕ D.VB r) ×
         ({e : BpEdge wp.bp // e ∈ wp.bp.stageEdges j} → SignedLetter D.S)} :
    p ∈ StagePairs D r Φ wp ht j ↔
      IsPermittedStageLabel D wp ht j p.2 ∧ IsStageEmbed D r Φ wp.bp j p.1 p.2 := by
  unfold StagePairs
  simp

lemma realizes_implies_stagePairs_pos (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (wp : WeightedPattern D K0 C_nat I L) (ht : 1 ≤ wp.bp.pieceLen) (j : ℕ)
    (hreal : wp.Realizes D r Φ ht) :
    1 ≤ (StagePairs D r Φ wp ht j).card := by
  rcases hreal with ⟨R, hperm⟩
  let ψ_j : {v : BpVertex wp.bp // v ∈ wp.bp.stageVerts j} → D.VA r ⊕ D.VB r :=
    fun v => R.ψ v.1
  let ℓ_j : {e : BpEdge wp.bp // e ∈ wp.bp.stageEdges j} → SignedLetter D.S :=
    fun e => R.ℓ e.1
  refine Finset.card_pos.mpr ⟨(ψ_j, ℓ_j), mem_stagePairs.mpr ⟨⟨R.ℓ, hperm, fun _ => rfl⟩, ?_⟩⟩
  refine ⟨fun u v huv => Subtype.ext (R.ψ_inj huv), fun v => R.part_ok v.1,
    fun _ hr _ => R.root_ok hr, fun e => R.edge_ok e.1⟩

end StageDefs

section EmbedBound

variable {K0 C_nat I L : ℕ}

lemma design_n_ge_two (D : TwoPartDesign) (r : ℕ) : 2 ≤ D.n r := by
  unfold TwoPartDesign.n
  have hA : 1 ≤ Fintype.card (D.VA r) := Fintype.card_pos_iff.mpr ⟨D.xA r⟩
  have hB : 1 ≤ Fintype.card (D.VB r) := Fintype.card_pos_iff.mpr ⟨D.xB r⟩
  omega

/-- Number of vertices in part `part` (`false` = A, `true` = B) carrying outlabel `t`. -/
def partLinkCount (D : TwoPartDesign) (r : ℕ) (part : Bool) (t : SignedLetter D.S) : ℕ :=
  if part then
    (Finset.univ.filter (fun y : D.VB r => t ∈ D.linkB r y)).card
  else
    (Finset.univ.filter (fun x : D.VA r => t ∈ D.linkA r x)).card

lemma partLinkCount_inv (D : TwoPartDesign) (r : ℕ) (part : Bool) (t : SignedLetter D.S) :
    partLinkCount D r part (invLetter t) = partLinkCount D r part t := by
  unfold partLinkCount
  cases part
  · simp only [Bool.false_eq_true, ite_false]; exact (D.balancedA r t).symm
  · simp only [ite_true]; exact (D.balancedB r t).symm

lemma pMin_mul_n_le_partLinkCount (D : TwoPartDesign) (r : ℕ) (part : Bool) (t : SignedLetter D.S) :
    D.pMin * (D.n r : ℝ) ≤ (partLinkCount D r part t : ℝ) := by
  unfold partLinkCount TwoPartDesign.n
  cases part
  · simp only [Bool.false_eq_true, ite_false]; exact D.pMinA r t
  · simp only [ite_true]; exact D.pMinB r t

lemma partLinkCount_pos (D : TwoPartDesign) (r : ℕ) (part : Bool) (t : SignedLetter D.S) :
    0 < (partLinkCount D r part t : ℝ) := by
  have hn : (2 : ℝ) ≤ (D.n r : ℝ) := by exact_mod_cast design_n_ge_two D r
  have hp : 0 < D.pMin * (D.n r : ℝ) := mul_pos D.hpMin_pos (by linarith)
  exact lt_of_lt_of_le hp (pMin_mul_n_le_partLinkCount D r part t)

lemma card_VA_at_eq (D : TwoPartDesign) (r : ℕ) (t : SignedLetter D.S) :
    Fintype.card (VA_at D r t) = partLinkCount D r false t := by
  unfold VA_at partLinkCount
  simp only [Bool.false_eq_true, ite_false, Fintype.card_subtype]

lemma card_VB_at_eq (D : TwoPartDesign) (r : ℕ) (t : SignedLetter D.S) :
    Fintype.card (VB_at D r t) = partLinkCount D r true t := by
  unfold VB_at partLinkCount
  simp only [ite_true, Fintype.card_subtype]

private lemma configStep_to_presc {D : TwoPartDesign} {r : ℕ} {Φ : ConfigSpace D r}
    {u v : D.VA r ⊕ D.VB r} {l : SignedLetter D.S}
    (hstep : (configGraph D r Φ).step u l = some v) :
    ∃ p : Prescription D r,
      p.partSize = partLinkCount D r u.isRight l ∧
      (∀ Φ' : ConfigSpace D r, (configGraph D r Φ').step u l = some v → p.holds Φ') ∧
      (match p with
       | .inA _ x y => (u = Sum.inl x.1 ∧ v = Sum.inl y.1) ∨ (u = Sum.inl y.1 ∧ v = Sum.inl x.1)
       | .inB _ x y => (u = Sum.inr x.1 ∧ v = Sum.inr y.1) ∨ (u = Sum.inr y.1 ∧ v = Sum.inr x.1)) := by
  rcases u with x | y <;> rcases l with ⟨s, b⟩ <;> cases b
  · simp only [configGraph, configStep_inl_false] at hstep
    split_ifs at hstep with hx
    simp only [Option.some.injEq] at hstep
    let y' : VA_at D r (s, true) := (Φ.matchA s).symm ⟨x, hx⟩
    have hv : v = Sum.inl y'.1 := hstep.symm
    subst hv
    refine ⟨Prescription.inA s y' ⟨x, hx⟩, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · simp only [Prescription.partSize, Sum.isRight_inl, card_VA_at_eq]
      exact (partLinkCount_inv D r false (s, true)).symm
    · intro Φ' hst'
      simp only [configGraph, configStep_inl_false, hx, ↓reduceDIte, Option.some.injEq,
        Sum.inl.injEq] at hst'
      have hsub : (Φ'.matchA s).symm ⟨x, hx⟩ = y' := Subtype.ext hst'
      exact ((Equiv.symm_apply_eq _).mp hsub).symm
  · simp only [configGraph, configStep_inl_true] at hstep
    split_ifs at hstep with hx
    simp only [Option.some.injEq] at hstep
    let y' : VA_at D r (s, false) := Φ.matchA s ⟨x, hx⟩
    have hv : v = Sum.inl y'.1 := hstep.symm
    subst hv
    refine ⟨Prescription.inA s ⟨x, hx⟩ y', ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [Prescription.partSize, Sum.isRight_inl, card_VA_at_eq]
    · intro Φ' hst'
      simp only [configGraph, configStep_inl_true, hx, ↓reduceDIte, Option.some.injEq,
        Sum.inl.injEq] at hst'
      exact Subtype.ext hst'
  · simp only [configGraph, configStep_inr_false] at hstep
    split_ifs at hstep with hy
    simp only [Option.some.injEq] at hstep
    let y' : VB_at D r (s, true) := (Φ.matchB s).symm ⟨y, hy⟩
    have hv : v = Sum.inr y'.1 := hstep.symm
    subst hv
    refine ⟨Prescription.inB s y' ⟨y, hy⟩, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · simp only [Prescription.partSize, Sum.isRight_inr, card_VB_at_eq]
      exact (partLinkCount_inv D r true (s, true)).symm
    · intro Φ' hst'
      simp only [configGraph, configStep_inr_false, hy, ↓reduceDIte, Option.some.injEq,
        Sum.inr.injEq] at hst'
      have hsub : (Φ'.matchB s).symm ⟨y, hy⟩ = y' := Subtype.ext hst'
      exact ((Equiv.symm_apply_eq _).mp hsub).symm
  · simp only [configGraph, configStep_inr_true] at hstep
    split_ifs at hstep with hy
    simp only [Option.some.injEq] at hstep
    let y' : VB_at D r (s, false) := Φ.matchB s ⟨y, hy⟩
    have hv : v = Sum.inr y'.1 := hstep.symm
    subst hv
    refine ⟨Prescription.inB s ⟨y, hy⟩ y', ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [Prescription.partSize, Sum.isRight_inr, card_VB_at_eq]
    · intro Φ' hst'
      simp only [configGraph, configStep_inr_true, hy, ↓reduceDIte, Option.some.injEq,
        Sum.inr.injEq] at hst'
      exact Subtype.ext hst'

/-- Conditioned prescription bound for a fixed `(ψ, ℓ_j)` on stage `Δ_j`. -/
private lemma fixed_embed_prob_bound {D : TwoPartDesign} {r : ℕ} {C ε η : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε) (j : ℕ)
    (hpresc : ∀ S : Finset (Prescription D r), (S.card : ℝ) ≤ C * (L : ℝ) →
      letI := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
      (((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card : ℝ) ≤
        ((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) *
          ∏ e ∈ S, ((e.partSize : ℝ)⁻¹))
    (ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r)
    (ℓ_j : {e : BpEdge bp // e ∈ bp.stageEdges j} → SignedLetter D.S)
    [DecidablePred (fun Φ : ConfigSpace D r => IsStageEmbed D r Φ bp j ψ ℓ_j)] :
    (((GirthConfigs D r L).filter (fun Φ => IsStageEmbed D r Φ bp j ψ ℓ_j)).card : ℝ) ≤
      ((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) *
        ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
          ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹) := by
  by_cases hex : ∃ Φ₀ ∈ GirthConfigs D r L, IsStageEmbed D r Φ₀ bp j ψ ℓ_j
  · rcases hex with ⟨Φ₀, _, hEmb0⟩
    have hspec : ∀ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
        ∃ p : Prescription D r,
          p.partSize = partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) ∧
          (∀ Φ' : ConfigSpace D r,
            (configGraph D r Φ').step
              (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩) (ℓ_j e) =
              some (ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩) → p.holds Φ') ∧
          (match p with
           | .inA _ x y =>
             (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩ = Sum.inl x.1 ∧
              ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩ = Sum.inl y.1) ∨
             (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩ = Sum.inl y.1 ∧
              ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩ = Sum.inl x.1)
           | .inB _ x y =>
             (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩ = Sum.inr x.1 ∧
              ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩ = Sum.inr y.1) ∨
             (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩ = Sum.inr y.1 ∧
              ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩ = Sum.inr x.1)) := by
      intro e
      obtain ⟨p, hp1, hp2, hp3⟩ := configStep_to_presc (hEmb0.2.2.2 e)
      have hpart : (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩).isRight = bp.chainPart e.1.1 := by
        rw [hEmb0.2.1 ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩]
        unfold PatternBlueprint.edgeSrc PatternBlueprint.chainVertex PatternBlueprint.vertexPart
        split_ifs
        · exact hv.part_src e.1.1
        · exact hv.part_dst e.1.1
        · rfl
      rw [hpart] at hp1
      exact ⟨p, hp1, hp2, hp3⟩
    let _ : DecidableEq (Prescription D r) := Classical.decEq _
    let prescOf : {e : BpEdge bp // e ∈ bp.stageEdges j} → Prescription D r :=
      fun e => Classical.choose (hspec e)
    have hprescOf : ∀ e,
        (prescOf e).partSize = partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) ∧
        (∀ Φ' : ConfigSpace D r,
          (configGraph D r Φ').step
            (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩) (ℓ_j e) =
            some (ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩) → (prescOf e).holds Φ') ∧
        (match prescOf e with
         | .inA _ x y =>
           (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩ = Sum.inl x.1 ∧
            ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩ = Sum.inl y.1) ∨
           (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩ = Sum.inl y.1 ∧
            ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩ = Sum.inl x.1)
         | .inB _ x y =>
           (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩ = Sum.inr x.1 ∧
            ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩ = Sum.inr y.1) ∨
           (ψ ⟨bp.edgeSrc e.1, edgeSrc_mem_stageVerts e.2⟩ = Sum.inr y.1 ∧
            ψ ⟨bp.edgeDst e.1, edgeDst_mem_stageVerts e.2⟩ = Sum.inr x.1)) :=
      fun e => Classical.choose_spec (hspec e)
    have hinj : Function.Injective prescOf := by
      intro e₁ e₂ heq
      have h1 := (hprescOf e₁).2.2
      have h2 := (hprescOf e₂).2.2
      rw [heq] at h1
      have hpair :
          (bp.edgeSrc e₁.1 = bp.edgeSrc e₂.1 ∧ bp.edgeDst e₁.1 = bp.edgeDst e₂.1) ∨
          (bp.edgeSrc e₁.1 = bp.edgeDst e₂.1 ∧ bp.edgeDst e₁.1 = bp.edgeSrc e₂.1) := by
        cases hpe : prescOf e₂ with
        | inA s x y =>
          rw [hpe] at h1 h2
          rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
          · left; exact ⟨congrArg Subtype.val (hEmb0.1 (ha1.trans ha2.symm)),
                         congrArg Subtype.val (hEmb0.1 (hb1.trans hb2.symm))⟩
          · right; exact ⟨congrArg Subtype.val (hEmb0.1 (ha1.trans hb2.symm)),
                          congrArg Subtype.val (hEmb0.1 (hb1.trans ha2.symm))⟩
          · right; exact ⟨congrArg Subtype.val (hEmb0.1 (ha1.trans hb2.symm)),
                          congrArg Subtype.val (hEmb0.1 (hb1.trans ha2.symm))⟩
          · left; exact ⟨congrArg Subtype.val (hEmb0.1 (ha1.trans ha2.symm)),
                         congrArg Subtype.val (hEmb0.1 (hb1.trans hb2.symm))⟩
        | inB s x y =>
          rw [hpe] at h1 h2
          rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
          · left; exact ⟨congrArg Subtype.val (hEmb0.1 (ha1.trans ha2.symm)),
                         congrArg Subtype.val (hEmb0.1 (hb1.trans hb2.symm))⟩
          · right; exact ⟨congrArg Subtype.val (hEmb0.1 (ha1.trans hb2.symm)),
                          congrArg Subtype.val (hEmb0.1 (hb1.trans ha2.symm))⟩
          · right; exact ⟨congrArg Subtype.val (hEmb0.1 (ha1.trans hb2.symm)),
                          congrArg Subtype.val (hEmb0.1 (hb1.trans ha2.symm))⟩
          · left; exact ⟨congrArg Subtype.val (hEmb0.1 (ha1.trans ha2.symm)),
                         congrArg Subtype.val (hEmb0.1 (hb1.trans hb2.symm))⟩
      exact Subtype.ext (hv.isSimple_noPar e₁.1 e₂.1 hpair)
    let S : Finset (Prescription D r) := Finset.univ.image prescOf
    have hS_card : S.card = (bp.stageEdges j).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    have hS_le : (S.card : ℝ) ≤ C * (L : ℝ) := by
      have hle_tot : (bp.stageEdges j).card ≤ bp.totalLen := by
        calc (bp.stageEdges j).card
            ≤ (Finset.univ : Finset (BpEdge bp)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = ∑ _e : BpEdge bp, 1 := by simp
          _ ≤ ∑ e : BpEdge bp, bp.chainMult e.1 := Finset.sum_le_sum (fun e _ => hv.chainMult_pos e.1)
          _ = bp.totalLen := bp.sum_edge_mult
      have hreal : ((bp.stageEdges j).card : ℝ) ≤ (bp.totalLen : ℝ) := by exact_mod_cast hle_tot
      rw [hS_card]
      exact le_trans hreal hv.totalLen_le
    let _ : DecidablePred (fun Φ : ConfigSpace D r => ∀ p ∈ S, p.holds Φ) := Classical.decPred _
    have hsub : (GirthConfigs D r L).filter (fun Φ => IsStageEmbed D r Φ bp j ψ ℓ_j) ⊆
        (GirthConfigs D r L).filter (fun Φ => ∀ p ∈ S, p.holds Φ) := by
      intro Φ hΦ
      rw [Finset.mem_filter] at hΦ ⊢
      refine ⟨hΦ.1, fun p hp => ?_⟩
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
      exact (hprescOf e).2.1 Φ (hΦ.2.2.2.2 e)
    have hbd := hpresc S hS_le
    have hprod_eq : ∏ p ∈ S, ((p.partSize : ℝ)⁻¹) =
        ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
          ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹) := by
      rw [Finset.prod_image (fun a _ b _ h => hinj h)]
      exact Finset.prod_congr rfl (fun e _ => by rw [(hprescOf e).1])
    calc (((GirthConfigs D r L).filter (fun Φ => IsStageEmbed D r Φ bp j ψ ℓ_j)).card : ℝ)
        ≤ (((GirthConfigs D r L).filter (fun Φ => ∀ p ∈ S, p.holds Φ)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) * ∏ p ∈ S, ((p.partSize : ℝ)⁻¹) := by
          convert hbd using 2
      _ = ((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) *
            ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
              ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹) := by rw [hprod_eq]
  · have hempty : (GirthConfigs D r L).filter (fun Φ => IsStageEmbed D r Φ bp j ψ ℓ_j) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro Φ hΦ
      rw [Finset.mem_filter] at hΦ
      exact hex ⟨Φ, hΦ.1, hΦ.2⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma finset_prod_le_of_subset_unit {ι : Type} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) {f : ι → ℝ}
    (hf0 : ∀ x ∈ t, 0 ≤ f x) (hf1 : ∀ x ∈ t, f x ≤ 1) :
    ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : ∏ x ∈ t \ s, f x ≤ 1 := by
    calc ∏ x ∈ t \ s, f x
        ≤ ∏ _x ∈ t \ s, (1 : ℝ) :=
          finset_prod_le_prod_nonneg (t \ s) _ _
            (fun x hx => hf0 x (Finset.sdiff_subset hx))
            (fun x hx => hf1 x (Finset.sdiff_subset hx))
      _ = 1 := by simp
  have h2 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => hf0 x (hst hx))
  calc (∏ x ∈ t \ s, f x) * (∏ x ∈ s, f x)
      ≤ 1 * (∏ x ∈ s, f x) := mul_le_mul_of_nonneg_right h1 h2
    _ = ∏ x ∈ s, f x := one_mul _

/-- Product of interior turn weights along stage `Δ_j` is bounded by `exp (- ∑_{mult ≥ j} d_β)`. -/
private lemma stage_turn_prod_bound {D : TwoPartDesign}
    (wp : WeightedPattern D K0 C_nat I L) (ht : 1 ≤ wp.bp.pieceLen) (j : ℕ)
    {ℓ : BpEdge wp.bp → SignedLetter D.S} (hperm : IsPermitted wp ht ℓ) :
    let Vint : Finset (BpVertex wp.bp) := (wp.bp.stageVerts j).filter (fun v => v.isRight)
    let turnW : BpVertex wp.bp → ℝ := fun v =>
      match v with
      | Sum.inl _ => 1
      | Sum.inr ⟨ci, q⟩ =>
        D.wMat (ℓ ⟨ci, ⟨q.1, by have := q.2; omega⟩⟩) (ℓ ⟨ci, ⟨q.1 + 1, by have := q.2; omega⟩⟩)
    ∏ v ∈ Vint, turnW v ≤
      Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece wp.bp => j ≤ wp.bp.pieceMult β),
        ((wp.dBin β).1 : ℝ)) := by
  dsimp only
  let bp := wp.bp
  let Vint : Finset (BpVertex wp.bp) := (wp.bp.stageVerts j).filter (fun v => v.isRight)
  let turnW : BpVertex wp.bp → ℝ := fun v =>
    match v with
    | Sum.inl _ => 1
    | Sum.inr ⟨ci, q⟩ =>
      D.wMat (ℓ ⟨ci, ⟨q.1, by have := q.2; omega⟩⟩) (ℓ ⟨ci, ⟨q.1 + 1, by have := q.2; omega⟩⟩)
  let ActP : Finset (BpPiece bp) := Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β)
  let pVerts : BpPiece bp → Finset (BpVertex bp) := fun β =>
    (Finset.univ : Finset (Fin (bp.pieceLenNat β - 1))).image (fun i =>
      Sum.inr ⟨β.1, ⟨pieceLo bp.pieceLen β.2.1 + i.1, by
        have hle := bp.pieceLo_succ_le_chainLen (by linarith) β.1 β.2.1 β.2.2
        have hi : i.1 < pieceLo bp.pieceLen (β.2.1 + 1) - pieceLo bp.pieceLen β.2.1 - 1 := i.2
        omega⟩⟩)
  have hsub : ActP.biUnion pVerts ⊆ Vint := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    rcases hv with ⟨β, hβ, hvβ⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvβ
    have hjβ : j ≤ bp.chainMult β.1 := (Finset.mem_filter.mp hβ).2
    exact Finset.mem_filter.mpr ⟨(mem_stageVerts_inr_iff β.1 _).mpr hjβ, rfl⟩
  have hdisj : Set.PairwiseDisjoint (ActP : Set (BpPiece bp)) pVerts := by
    intro β₁ _ β₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, heq⟩ := Finset.mem_image.mp h2
    have hsig := Sum.inr.inj heq
    have hc : β₂.1 = β₁.1 :=
      congrArg (fun z : Σ ci : Fin bp.numChains, Fin (bp.chainLen ci - 1) => z.1) hsig
    rcases β₁ with ⟨c1, ⟨k1, hk1⟩⟩
    rcases β₂ with ⟨c2, ⟨k2, hk2⟩⟩
    dsimp only at hc hsig
    subst hc
    have hq : pieceLo bp.pieceLen k2 + i2.1 = pieceLo bp.pieceLen k1 + i1.1 :=
      congrArg (fun x : Fin (bp.chainLen c2 - 1) => x.1) (eq_of_heq (Sigma.mk.inj hsig).2)
    have hi1 : i1.1 < pieceLo bp.pieceLen (k1 + 1) - pieceLo bp.pieceLen k1 - 1 := i1.2
    have hi2 : i2.1 < pieceLo bp.pieceLen (k2 + 1) - pieceLo bp.pieceLen k2 - 1 := i2.2
    have hk : k1 = k2 := by
      by_contra hkne
      rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
      · have := pieceLo_mono (by linarith : 0 ≤ bp.pieceLen) (by omega : k1 + 1 ≤ k2); omega
      · have := pieceLo_mono (by linarith : 0 ≤ bp.pieceLen) (by omega : k2 + 1 ≤ k1); omega
    subst hk
    exact hne rfl
  have hturn0 : ∀ v ∈ Vint, 0 ≤ turnW v := by
    intro v _; rcases v with u | ⟨ci, q⟩
    · exact zero_le_one
    · exact D.wMat_nonneg _ _
  have hturn1 : ∀ v ∈ Vint, turnW v ≤ 1 := by
    intro v _; rcases v with u | ⟨ci, q⟩
    · exact le_rfl
    · exact D.wMat_le_one _ _
  have hpiece_prod : ∀ β ∈ ActP, ∏ v ∈ pVerts β, turnW v = wordWeight D.wMat (pieceWord bp ht ℓ β) := by
    intro β _
    dsimp only [pVerts]
    rw [Finset.prod_image]
    · unfold wordWeight pieceWord
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rfl
    · intro i1 _ i2 _ heq
      have hsig := Sum.inr.inj heq
      have hq : pieceLo bp.pieceLen β.2.1 + i1.1 = pieceLo bp.pieceLen β.2.1 + i2.1 :=
        congrArg (fun x : Fin (bp.chainLen β.1 - 1) => x.1) (eq_of_heq (Sigma.mk.inj hsig).2)
      exact Fin.ext (by omega)
  calc ∏ v ∈ Vint, turnW v
      ≤ ∏ v ∈ ActP.biUnion pVerts, turnW v := finset_prod_le_of_subset_unit hsub hturn0 hturn1
    _ = ∏ β ∈ ActP, ∏ v ∈ pVerts β, turnW v := Finset.prod_biUnion hdisj
    _ = ∏ β ∈ ActP, wordWeight D.wMat (pieceWord bp ht ℓ β) := Finset.prod_congr rfl hpiece_prod
    _ ≤ ∏ β ∈ ActP, Real.exp (-((wp.dBin β).1 : ℝ)) := by
        refine finset_prod_le_prod_nonneg ActP _ _
          (fun β _ => le_of_lt (wordWeight_pos_of_reduced D (pieceWord_reduced bp ht hperm.1 β)).2)
          (fun β _ => ?_)
        rw [← hperm.2 β]
        exact wordWeight_le_exp_neg_bin D (pieceWord_reduced bp ht hperm.1 β)
    _ = Real.exp (- ∑ β ∈ ActP, ((wp.dBin β).1 : ℝ)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- Per-vertex candidate domain for stage embeddings given a full labeling `ℓ`. -/
private def stageVertDom (D : TwoPartDesign) (r : ℕ) (bp : PatternBlueprint K0 C_nat I L)
    (j : ℕ) (ℓ : BpEdge bp → SignedLetter D.S)
    (v : {v : BpVertex bp // v ∈ bp.stageVerts j}) : Finset (D.VA r ⊕ D.VB r) :=
  match v.1 with
  | Sum.inl u =>
    if j = 1 ∧ bp.hasRoot = true ∧ u = bp.rootEnd then {Sum.inr (D.xB r)}
    else Finset.univ
  | Sum.inr ⟨ci, q⟩ =>
    let a := ℓ ⟨ci, ⟨q.1, by have := q.2; omega⟩⟩
    let b := ℓ ⟨ci, ⟨q.1 + 1, by have := q.2; omega⟩⟩
    if bp.chainPart ci then
      (Finset.univ.filter (fun y : D.VB r => invLetter a ∈ D.linkB r y ∧ b ∈ D.linkB r y)).image Sum.inr
    else
      (Finset.univ.filter (fun x : D.VA r => invLetter a ∈ D.linkA r x ∧ b ∈ D.linkA r x)).image Sum.inl

/-- Double-sum reduction of stage embeddings to `Fintype.piFinset (stageVertDom ...)`. -/
private lemma stage_embed_double_sum_le {D : TwoPartDesign} {r : ℕ} {C ε η : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε) (j : ℕ)
    (hpresc : ∀ S : Finset (Prescription D r), (S.card : ℝ) ≤ C * (L : ℝ) →
      letI := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
      (((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card : ℝ) ≤
        ((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) *
          ∏ e ∈ S, ((e.partSize : ℝ)⁻¹))
    (ℓ : BpEdge bp → SignedLetter D.S)
    (ℓ_j : {e : BpEdge bp // e ∈ bp.stageEdges j} → SignedLetter D.S)
    (hℓ_eq : ∀ e, ℓ_j e = ℓ e.1)
    [hdec : ∀ Φ, DecidablePred (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
      IsStageEmbed D r Φ bp j ψ ℓ_j)] :
    ∑ Φ ∈ GirthConfigs D r L,
      ((Finset.univ.filter (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
        IsStageEmbed D r Φ bp j ψ ℓ_j)).card : ℝ) ≤
      (((Fintype.piFinset (stageVertDom D r bp j ℓ)).card : ℝ) *
        ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
          ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹)) *
      (((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ))) := by
  let ΨDom : Finset ({v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r) :=
    Fintype.piFinset (stageVertDom D r bp j ℓ)
  have hmem_dom : ∀ Φ ψ, IsStageEmbed D r Φ bp j ψ ℓ_j → ψ ∈ ΨDom := by
    intro Φ ψ hEmb
    rw [Fintype.mem_piFinset]
    intro ⟨v, hv_mem⟩
    rcases v with u | ⟨ci, q⟩
    · dsimp only [stageVertDom]
      split_ifs with hr
      · rw [Finset.mem_singleton]
        rcases hr with ⟨hj1, hroot, hu⟩
        subst hu
        exact hEmb.2.2.1 hj1 hroot hv_mem
      · exact Finset.mem_univ _
    · have hjci : j ≤ bp.chainMult ci := (mem_stageVerts_inr_iff ci q).mp hv_mem
      let eIn : BpEdge bp := ⟨ci, ⟨q.1, by have := q.2; omega⟩⟩
      let eOut : BpEdge bp := ⟨ci, ⟨q.1 + 1, by have := q.2; omega⟩⟩
      have heIn : eIn ∈ bp.stageEdges j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjci⟩
      have heOut : eOut ∈ bp.stageEdges j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjci⟩
      have hstIn := hEmb.2.2.2 ⟨eIn, heIn⟩
      have hstOut := hEmb.2.2.2 ⟨eOut, heOut⟩
      rw [hℓ_eq ⟨eIn, heIn⟩] at hstIn
      rw [hℓ_eq ⟨eOut, heOut⟩] at hstOut
      have hdst : (⟨bp.edgeDst eIn, edgeDst_mem_stageVerts heIn⟩ : {v // v ∈ bp.stageVerts j}) =
          ⟨Sum.inr ⟨ci, q⟩, hv_mem⟩ := Subtype.ext (edgeDst_interior ci q)
      have hsrc : (⟨bp.edgeSrc eOut, edgeSrc_mem_stageVerts heOut⟩ : {v // v ∈ bp.stageVerts j}) =
          ⟨Sum.inr ⟨ci, q⟩, hv_mem⟩ := Subtype.ext (edgeSrc_interior ci q)
      rw [hdst] at hstIn
      rw [hsrc] at hstOut
      have hback := (configGraph D r Φ).step_symm _ _ _ hstIn
      have hpart := hEmb.2.1 ⟨Sum.inr ⟨ci, q⟩, hv_mem⟩
      dsimp only [PatternBlueprint.vertexPart] at hpart
      dsimp only [stageVertDom]
      cases hcp : bp.chainPart ci
      · rw [hcp] at hpart
        simp only [Bool.false_eq_true, ite_false]
        cases hψv : ψ ⟨Sum.inr ⟨ci, q⟩, hv_mem⟩ with
        | inl x =>
          rw [hψv] at hback hstOut
          have ha_mem : invLetter (ℓ eIn) ∈ D.linkA r x := by
            rw [← configGraph_outLabels_inl D r Φ x]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hback]; rfl⟩
          have hb_mem : ℓ eOut ∈ D.linkA r x := by
            rw [← configGraph_outLabels_inl D r Φ x]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hstOut]; rfl⟩
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_mem, hb_mem⟩, rfl⟩
        | inr y => rw [hψv] at hpart; simp at hpart
      · rw [hcp] at hpart
        simp only [ite_true]
        cases hψv : ψ ⟨Sum.inr ⟨ci, q⟩, hv_mem⟩ with
        | inl x => rw [hψv] at hpart; simp at hpart
        | inr y =>
          rw [hψv] at hback hstOut
          have ha_mem : invLetter (ℓ eIn) ∈ D.linkB r y := by
            rw [← configGraph_outLabels_inr D r Φ y]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hback]; rfl⟩
          have hb_mem : ℓ eOut ∈ D.linkB r y := by
            rw [← configGraph_outLabels_inr D r Φ y]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hstOut]; rfl⟩
          exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_mem, hb_mem⟩, rfl⟩
  let _ : ∀ ψ, DecidablePred (fun Φ : ConfigSpace D r => IsStageEmbed D r Φ bp j ψ ℓ_j) :=
    fun ψ Φ => hdec Φ ψ
  have hswap :
      ∑ Φ ∈ GirthConfigs D r L,
        ((Finset.univ.filter (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
          IsStageEmbed D r Φ bp j ψ ℓ_j)).card : ℝ) =
      ∑ ψ ∈ ΨDom,
        (((GirthConfigs D r L).filter (fun Φ => IsStageEmbed D r Φ bp j ψ ℓ_j)).card : ℝ) := by
    have hnat :
        ∑ Φ ∈ GirthConfigs D r L,
          (Finset.univ.filter (fun ψ => IsStageEmbed D r Φ bp j ψ ℓ_j)).card =
        ∑ ψ ∈ ΨDom,
          ((GirthConfigs D r L).filter (fun Φ => IsStageEmbed D r Φ bp j ψ ℓ_j)).card := by
      have hl : ∀ Φ, (Finset.univ.filter (fun ψ => IsStageEmbed D r Φ bp j ψ ℓ_j)).card =
          (ΨDom.filter (fun ψ => IsStageEmbed D r Φ bp j ψ ℓ_j)).card := by
        intro Φ; congr 1; ext ψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨hmem_dom Φ ψ h, h⟩, fun h => h.2⟩
      simp_rw [hl, Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  refine le_trans (le_of_eq hswap) ?_
  calc ∑ ψ ∈ ΨDom,
        (((GirthConfigs D r L).filter (fun Φ => IsStageEmbed D r Φ bp j ψ ℓ_j)).card : ℝ)
      ≤ ∑ _ψ ∈ ΨDom,
          (((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) *
            ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
              ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹)) :=
        Finset.sum_le_sum (fun ψ _ => fixed_embed_prob_bound bp hv j hpresc ψ ℓ_j)
    _ = (ΨDom.card : ℝ) *
          (((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) *
            ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
              ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by ring

/-- Upper bound on the domain-size times inverse link-count product for `stage_embed_bound`. -/
private lemma stage_dom_prod_bound {D : TwoPartDesign} {r : ℕ} {C ε : ℝ}
    (wp : WeightedPattern D K0 C_nat I L) (hv : wp.bp.IsValid C ε)
    (ht : 1 ≤ wp.bp.pieceLen) (j : ℕ)
    (ℓ : BpEdge wp.bp → SignedLetter D.S) (hperm : IsPermitted wp ht ℓ)
    (ℓ_j : {e : BpEdge wp.bp // e ∈ wp.bp.stageEdges j} → SignedLetter D.S)
    (hℓ_eq : ∀ e, ℓ_j e = ℓ e.1) :
    let bp := wp.bp
    ((Fintype.piFinset (stageVertDom D r bp j ℓ)).card : ℝ) *
      ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
        ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹) ≤
      Real.exp (C * (L : ℝ) / (4 * ((r : ℝ) + 1)) +
        (s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) *
      (D.n r : ℝ) ^ (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
        (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) *
      Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β),
        ((wp.dBin β).1 : ℝ)) := by
  dsimp only
  let bp := wp.bp
  let ΨDom : Finset ({v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r) :=
    Fintype.piFinset (stageVertDom D r bp j ℓ)
  have hΨ_card : (ΨDom.card : ℝ) =
      ∏ v : {v : BpVertex bp // v ∈ bp.stageVerts j}, ((stageVertDom D r bp j ℓ v).card : ℝ) := by
    have hnat : ΨDom.card = ∏ v : {v : BpVertex bp // v ∈ bp.stageVerts j}, (stageVertDom D r bp j ℓ v).card :=
      Fintype.card_piFinset (stageVertDom D r bp j ℓ)
    rw [hnat, Nat.cast_prod]
  -- Split `stageVerts j` into `V0` (end vertices) and `Vint` (interior vertices)
  let V0 : Finset (BpVertex bp) := (bp.stageVerts j).filter (fun v => v.isLeft)
  let Vint : Finset (BpVertex bp) := (bp.stageVerts j).filter (fun v => v.isRight)
  have hV_disj : Disjoint V0 Vint := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [V0, Vint, Finset.mem_filter] at h1 h2
    rcases v with u | w <;> simp at h1 h2
  have hV_union : V0 ∪ Vint = bp.stageVerts j := by
    ext v; simp only [Finset.mem_union, V0, Vint, Finset.mem_filter]
    rcases v with u | w <;> simp
  have hV_card : V0.card + Vint.card = (bp.stageVerts j).card := by
    rw [← Finset.card_union_of_disjoint hV_disj, hV_union]
  -- Split `stageEdges j` into `E_in` (non-last chain edges) and `E_last` (last chain edges)
  let E_in : Finset (BpEdge bp) := (bp.stageEdges j).filter (fun e => e.2.1 + 1 < bp.chainLen e.1)
  let E_last : Finset (BpEdge bp) := (bp.stageEdges j).filter (fun e => e.2.1 + 1 = bp.chainLen e.1)
  have hE_disj : Disjoint E_in E_last := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [E_in, E_last, Finset.mem_filter] at h1 h2; omega
  have hE_union : E_in ∪ E_last = bp.stageEdges j := by
    ext e; simp only [Finset.mem_union, E_in, E_last, Finset.mem_filter]
    have hlt := e.2.2; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hc : e.2.1 + 1 < bp.chainLen e.1
      · exact Or.inl ⟨h, hc⟩
      · exact Or.inr ⟨h, by omega⟩
  have hE_card : E_in.card + E_last.card = (bp.stageEdges j).card := by
    rw [← Finset.card_union_of_disjoint hE_disj, hE_union]
  -- Bijection `E_in ↔ Vint` (`e ↦ Sum.inr ⟨e.1, ⟨e.2.1, _⟩⟩`)
  have hEin_Vint_card : E_in.card = Vint.card := by
    refine Finset.card_bij (fun e he => Sum.inr ⟨e.1, ⟨e.2.1, by
      have := (Finset.mem_filter.mp he).2; omega⟩⟩) ?_ ?_ ?_
    · intro e he
      have ⟨he_st, he_lt⟩ := Finset.mem_filter.mp he
      have hjci : j ≤ bp.chainMult e.1 := (Finset.mem_filter.mp he_st).2
      exact Finset.mem_filter.mpr ⟨(mem_stageVerts_inr_iff e.1 _).mpr hjci, rfl⟩
    · intro e₁ _ e₂ _ heq
      have hsig := Sum.inr.inj heq
      rcases e₁ with ⟨c1, p1⟩; rcases e₂ with ⟨c2, p2⟩
      have hc : c1 = c2 := congrArg Sigma.fst hsig
      dsimp only at hc hsig
      subst hc
      have hp : p1.1 = p2.1 := congrArg (fun x : Fin (bp.chainLen c1 - 1) => x.1) (eq_of_heq (Sigma.mk.inj hsig).2)
      exact bpEdge_ext rfl hp
    · intro v hv
      rcases v with u | ⟨ci, q⟩
      · simp [Vint] at hv
      · have hjci : j ≤ bp.chainMult ci := (mem_stageVerts_inr_iff ci q).mp (Finset.mem_filter.mp hv).1
        refine ⟨⟨ci, ⟨q.1, by have := q.2; omega⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjci⟩, by dsimp only; have := q.2; omega⟩, rfl⟩
  have hElast_le : E_last.card ≤ s0Const K0 C_nat := by
    have hinj_c : Set.InjOn (fun e : BpEdge bp => e.1) (E_last : Set (BpEdge bp)) := by
      intro e₁ h1 e₂ h2 hc
      rw [Finset.mem_coe] at h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases e₁ with ⟨c1, p1⟩; rcases e₂ with ⟨c2, p2⟩
      dsimp only at hc h1' h2'
      subst hc
      exact bpEdge_ext rfl (by omega)
    calc E_last.card
        = (E_last.image (fun e : BpEdge bp => e.1)).card := (Finset.card_image_of_injOn hinj_c).symm
      _ ≤ (Finset.univ : Finset (Fin bp.numChains)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = bp.numChains := by simp
      _ ≤ s0Const K0 C_nat := bp.hChains_le
  -- Bound the product over `V0`
  let domCard : BpVertex bp → ℝ := fun v =>
    match v with
    | Sum.inl u =>
      if j = 1 ∧ bp.hasRoot = true ∧ u = bp.rootEnd then (1 : ℝ) else (D.n r : ℝ)
    | Sum.inr ⟨ci, q⟩ =>
      let a := ℓ ⟨ci, ⟨q.1, by have hq := q.2; dsimp only [bp] at hq; omega⟩⟩
      let b := ℓ ⟨ci, ⟨q.1 + 1, by have hq := q.2; dsimp only [bp] at hq; omega⟩⟩
      ((partLinkCount D r (bp.chainPart ci) a : ℝ) *
        (1 + 1 / (4 * ((r : ℝ) + 1))) * D.wMat a b)
  have hdom_le : ∀ v : {v : BpVertex bp // v ∈ bp.stageVerts j},
      ((stageVertDom D r bp j ℓ v).card : ℝ) ≤ domCard v.1 := by
    intro ⟨v, _⟩
    rcases v with u | ⟨ci, q⟩
    · dsimp only [stageVertDom, domCard]
      split_ifs
      · simp
      · rw [Finset.card_univ, configGraph_card_V]
    · dsimp only [stageVertDom, domCard]
      have hnb : ℓ ⟨ci, ⟨q.1 + 1, by have hq := q.2; dsimp only [bp] at hq; omega⟩⟩ ≠
          invLetter (ℓ ⟨ci, ⟨q.1, by have hq := q.2; dsimp only [bp] at hq; omega⟩⟩) :=
        hperm.1.nonbacktrack ci q.1 (by have hq := q.2; dsimp only [bp] at hq; omega)
      cases hcp : bp.chainPart ci
      · simp only [Bool.false_eq_true, ite_false]
        rw [Finset.card_image_of_injective _ Sum.inl_injective]
        unfold partLinkCount; simp only [Bool.false_eq_true, ite_false]
        exact D.turnA r _ _ hnb
      · simp only [ite_true]
        rw [Finset.card_image_of_injective _ Sum.inr_injective]
        unfold partLinkCount; simp only [ite_true]
        exact D.turnB r _ _ hnb
  have hΨ_le : (ΨDom.card : ℝ) ≤ (∏ v ∈ V0, domCard v) * (∏ v ∈ Vint, domCard v) := by
    rw [hΨ_card]
    calc ∏ v : {v : BpVertex bp // v ∈ bp.stageVerts j}, ((stageVertDom D r bp j ℓ v).card : ℝ)
        ≤ ∏ v : {v : BpVertex bp // v ∈ bp.stageVerts j}, domCard v.1 :=
          finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => Nat.cast_nonneg _) (fun v _ => hdom_le v)
      _ = ∏ v ∈ bp.stageVerts j, domCard v := Finset.prod_coe_sort (bp.stageVerts j) domCard
      _ = (∏ v ∈ V0, domCard v) * (∏ v ∈ Vint, domCard v) := by
          rw [← hV_union, Finset.prod_union hV_disj]
  have hn_pos : (0 : ℝ) < (D.n r : ℝ) := by
    have : (2 : ℝ) ≤ (D.n r : ℝ) := by exact_mod_cast design_n_ge_two D r
    linarith
  have hV0_prod : ∏ v ∈ V0, domCard v =
      (D.n r : ℝ) ^ ((V0.card : ℤ) - (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) := by
    by_cases hr : j = 1 ∧ bp.hasRoot = true
    · rcases hr with ⟨rfl, hroot⟩
      simp only [true_and, hroot, ite_true]
      have hrmem : (Sum.inl bp.rootEnd : BpVertex bp) ∈ V0 :=
        Finset.mem_filter.mpr ⟨rootEnd_mem_stageVerts_one hv hroot, rfl⟩
      rw [← Finset.mul_prod_erase V0 domCard hrmem]
      have h1 : domCard (Sum.inl bp.rootEnd) = 1 := by simp [domCard, hroot]
      have hrest : ∏ v ∈ V0.erase (Sum.inl bp.rootEnd), domCard v =
          (D.n r : ℝ) ^ (V0.card - 1) := by
        have hcongr : ∀ v ∈ V0.erase (Sum.inl bp.rootEnd), domCard v = (D.n r : ℝ) := by
          intro v hv_e
          have hne : v ≠ Sum.inl bp.rootEnd := (Finset.mem_erase.mp hv_e).1
          have hv0 : v ∈ V0 := (Finset.mem_erase.mp hv_e).2
          rcases v with u | w
          · have hune : u ≠ bp.rootEnd := fun h => hne (congrArg Sum.inl h)
            simp [domCard, hune]
          · simp [V0] at hv0
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem hrmem]
      rw [h1, one_mul, hrest]
      have hV0_pos : 1 ≤ V0.card := Finset.card_pos.mpr ⟨_, hrmem⟩
      rw [← zpow_natCast, Nat.cast_sub hV0_pos, Nat.cast_one]
    · simp only [hr, ite_false, sub_zero]
      have hcongr : ∀ v ∈ V0, domCard v = (D.n r : ℝ) := by
        intro v hv0
        rcases v with u | w
        · dsimp only [domCard]
          have hnot : ¬ (j = 1 ∧ bp.hasRoot = true ∧ u = bp.rootEnd) := fun h => hr ⟨h.1, h.2.1⟩
          simp [hnot]
        · simp [V0] at hv0
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, zpow_natCast]
  -- Split the edge product into `E_in` and `E_last`
  let edgeInv : BpEdge bp → ℝ := fun e => (partLinkCount D r (bp.chainPart e.1) (ℓ e) : ℝ)⁻¹
  have hE_prod_eq :
      ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
        ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹) =
      (∏ e ∈ E_in, edgeInv e) * (∏ e ∈ E_last, edgeInv e) := by
    have h1 : ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
        ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹) =
        ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j}, edgeInv e.1 :=
      Finset.prod_congr rfl (fun e _ => by dsimp only [edgeInv]; rw [hℓ_eq e])
    rw [h1, Finset.prod_coe_sort (bp.stageEdges j) edgeInv, ← hE_union, Finset.prod_union hE_disj]
  -- Cancel `partLinkCount` between `Vint` and `E_in`
  let turnW : BpVertex bp → ℝ := fun v =>
    match v with
    | Sum.inl _ => 1
    | Sum.inr ⟨ci, q⟩ =>
      D.wMat (ℓ ⟨ci, ⟨q.1, by have hq := q.2; dsimp only [bp] at hq; omega⟩⟩)
        (ℓ ⟨ci, ⟨q.1 + 1, by have hq := q.2; dsimp only [bp] at hq; omega⟩⟩)
  let inLink : BpVertex bp → ℝ := fun v =>
    match v with
    | Sum.inl _ => 1
    | Sum.inr ⟨ci, q⟩ =>
      (partLinkCount D r (bp.chainPart ci) (ℓ ⟨ci, ⟨q.1, by have hq := q.2; dsimp only [bp] at hq; omega⟩⟩) : ℝ)
  have hVint_split :
      ∏ v ∈ Vint, domCard v =
        (∏ v ∈ Vint, inLink v) *
        (1 + 1 / (4 * ((r : ℝ) + 1))) ^ Vint.card *
        (∏ v ∈ Vint, turnW v) := by
    have hfactor : ∀ v ∈ Vint, domCard v = inLink v * (1 + 1 / (4 * ((r : ℝ) + 1))) * turnW v := by
      intro v hv_m; rcases v with u | ⟨ci, q⟩
      · simp [Vint] at hv_m
      · rfl
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const]
  have hcancel : (∏ v ∈ Vint, inLink v) * (∏ e ∈ E_in, edgeInv e) = 1 := by
    have hbij : ∏ v ∈ Vint, inLink v =
        ∏ e ∈ E_in, (partLinkCount D r (bp.chainPart e.1) (ℓ e) : ℝ) := by
      symm
      refine Finset.prod_bij (fun e he => Sum.inr ⟨e.1, ⟨e.2.1, by
        have := (Finset.mem_filter.mp he).2; omega⟩⟩) ?_ ?_ ?_ ?_
      · intro e he
        have ⟨he_st, _⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨(mem_stageVerts_inr_iff e.1 _).mpr (Finset.mem_filter.mp he_st).2, rfl⟩
      · intro e₁ _ e₂ _ heq
        have hsig := Sum.inr.inj heq
        rcases e₁ with ⟨c1, p1⟩; rcases e₂ with ⟨c2, p2⟩
        have hc : c1 = c2 := congrArg Sigma.fst hsig
        dsimp only at hc hsig; subst hc
        have hp : p1.1 = p2.1 := congrArg (fun x : Fin (bp.chainLen c1 - 1) => x.1) (eq_of_heq (Sigma.mk.inj hsig).2)
        exact bpEdge_ext rfl hp
      · intro v hv_m
        rcases v with u | ⟨ci, q⟩
        · simp [Vint] at hv_m
        · have hjci : j ≤ bp.chainMult ci := (mem_stageVerts_inr_iff ci q).mp (Finset.mem_filter.mp hv_m).1
          refine ⟨⟨ci, ⟨q.1, by have := q.2; omega⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjci⟩, by dsimp only; have := q.2; omega⟩, rfl⟩
      · intro e _; rfl
    rw [hbij, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun e _ => ?_)
    dsimp only [edgeInv]
    exact mul_inv_cancel₀ (ne_of_gt (partLinkCount_pos D r _ _))
  -- Bound `∏ e ∈ E_last, edgeInv e`
  have hElast_prod : ∏ e ∈ E_last, edgeInv e ≤
      Real.exp ((s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) *
        (D.n r : ℝ) ^ (-(E_last.card : ℤ)) := by
    have hper : ∀ e ∈ E_last, edgeInv e ≤ (1 / D.pMin) * (D.n r : ℝ)⁻¹ := by
      intro e _
      dsimp only [edgeInv]
      have hge := pMin_mul_n_le_partLinkCount D r (bp.chainPart e.1) (ℓ e)
      have hpos : 0 < D.pMin * (D.n r : ℝ) := mul_pos D.hpMin_pos hn_pos
      calc (partLinkCount D r (bp.chainPart e.1) (ℓ e) : ℝ)⁻¹
          ≤ (D.pMin * (D.n r : ℝ))⁻¹ := inv_anti₀ hpos hge
        _ = (1 / D.pMin) * (D.n r : ℝ)⁻¹ := by rw [one_div, mul_inv]
    have hge1 : (1 : ℝ) ≤ 1 / D.pMin := by
      rw [one_le_div D.hpMin_pos]; exact D.hpMin_le_one
    have hpow : (1 / D.pMin) ^ E_last.card ≤ (1 / D.pMin) ^ (s0Const K0 C_nat) :=
      pow_le_pow_right₀ hge1 hElast_le
    have hexp_p : (1 / D.pMin) ^ (s0Const K0 C_nat) =
        Real.exp ((s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (one_div_pos.mpr D.hpMin_pos), mul_comm]
    calc ∏ e ∈ E_last, edgeInv e
        ≤ ∏ _e ∈ E_last, ((1 / D.pMin) * (D.n r : ℝ)⁻¹) :=
          finset_prod_le_prod_nonneg E_last _ _ (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hper
      _ = (1 / D.pMin) ^ E_last.card * ((D.n r : ℝ)⁻¹) ^ E_last.card := by
          rw [Finset.prod_const, mul_pow]
      _ ≤ (1 / D.pMin) ^ (s0Const K0 C_nat) * ((D.n r : ℝ)⁻¹) ^ E_last.card :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg (inv_nonneg.mpr (le_of_lt hn_pos)) _)
      _ = Real.exp ((s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) * (D.n r : ℝ) ^ (-(E_last.card : ℤ)) := by
          rw [hexp_p, zpow_neg, zpow_natCast, inv_pow]
  -- Bound `(1 + 1 / (4 * (r + 1))) ^ Vint.card ≤ exp (C * L / (4 * (r + 1)))`
  have hVint_le_CL : (Vint.card : ℝ) ≤ C * (L : ℝ) := by
    have h1 : Vint.card ≤ bp.totalLen := by
      have h2 : E_in.card ≤ (bp.stageEdges j).card := Finset.card_le_card (Finset.filter_subset _ _)
      have h3 : (bp.stageEdges j).card ≤ bp.totalLen := by
        calc (bp.stageEdges j).card
            ≤ (Finset.univ : Finset (BpEdge bp)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = ∑ _e : BpEdge bp, 1 := by simp
          _ ≤ ∑ e : BpEdge bp, bp.chainMult e.1 := Finset.sum_le_sum (fun e _ => hv.chainMult_pos e.1)
          _ = bp.totalLen := bp.sum_edge_mult
      omega
    exact le_trans (by exact_mod_cast h1) hv.totalLen_le
  have h1p_le : (1 + 1 / (4 * ((r : ℝ) + 1))) ^ Vint.card ≤
      Real.exp (C * (L : ℝ) / (4 * ((r : ℝ) + 1))) := by
    have hbase : 1 + 1 / (4 * ((r : ℝ) + 1)) ≤ Real.exp (1 / (4 * ((r : ℝ) + 1))) := by
      linarith [Real.add_one_le_exp (1 / (4 * ((r : ℝ) + 1)))]
    have hnn : 0 ≤ 1 + 1 / (4 * ((r : ℝ) + 1)) := by positivity
    calc (1 + 1 / (4 * ((r : ℝ) + 1))) ^ Vint.card
        ≤ (Real.exp (1 / (4 * ((r : ℝ) + 1)))) ^ Vint.card := pow_le_pow_left₀ hnn hbase _
      _ = Real.exp ((Vint.card : ℝ) * (1 / (4 * ((r : ℝ) + 1)))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (C * (L : ℝ) / (4 * ((r : ℝ) + 1))) := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hVint_le_CL (by positivity)
  have hturn_bd : ∏ v ∈ Vint, turnW v ≤
      Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β),
        ((wp.dBin β).1 : ℝ)) := by
    have h := stage_turn_prod_bound wp ht j hperm
    dsimp only at h
    refine le_trans (le_of_eq ?_) h
    exact Finset.prod_congr rfl (fun v _ => by rcases v with u | ⟨ci, q⟩ <;> rfl)
  -- Combine powers of `D.n r`
  have hnpow_eq :
      (D.n r : ℝ) ^ ((V0.card : ℤ) - (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) *
        (D.n r : ℝ) ^ (-(E_last.card : ℤ)) =
      (D.n r : ℝ) ^ (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
        (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) := by
    rw [← zpow_add₀ (ne_of_gt hn_pos)]
    congr 1
    omega
  -- Combine everything!
  have hE_nn : 0 ≤ ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
      ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹) :=
    Finset.prod_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hstep1 : (ΨDom.card : ℝ) *
      ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
        ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹) ≤
      ((∏ v ∈ V0, domCard v) * (∏ e ∈ E_last, edgeInv e)) *
      ((1 + 1 / (4 * ((r : ℝ) + 1))) ^ Vint.card * (∏ v ∈ Vint, turnW v)) := by
    calc (ΨDom.card : ℝ) *
          ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
            ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹)
        ≤ ((∏ v ∈ V0, domCard v) * (∏ v ∈ Vint, domCard v)) *
            ((∏ e ∈ E_in, edgeInv e) * (∏ e ∈ E_last, edgeInv e)) := by
          rw [← hE_prod_eq]; exact mul_le_mul_of_nonneg_right hΨ_le hE_nn
      _ = ((∏ v ∈ V0, domCard v) * (∏ e ∈ E_last, edgeInv e)) *
            ((∏ v ∈ Vint, inLink v) * (∏ e ∈ E_in, edgeInv e)) *
            ((1 + 1 / (4 * ((r : ℝ) + 1))) ^ Vint.card * (∏ v ∈ Vint, turnW v)) := by
          rw [hVint_split]; ring
      _ = ((∏ v ∈ V0, domCard v) * (∏ e ∈ E_last, edgeInv e)) *
            ((1 + 1 / (4 * ((r : ℝ) + 1))) ^ Vint.card * (∏ v ∈ Vint, turnW v)) := by
          rw [hcancel, mul_one]
  have hA_le : (∏ v ∈ V0, domCard v) * (∏ e ∈ E_last, edgeInv e) ≤
      Real.exp ((s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) *
      (D.n r : ℝ) ^ (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
        (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) := by
    rw [hV0_prod, ← hnpow_eq]
    calc (D.n r : ℝ) ^ ((V0.card : ℤ) - (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) *
          (∏ e ∈ E_last, edgeInv e)
        ≤ (D.n r : ℝ) ^ ((V0.card : ℤ) - (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) *
          (Real.exp ((s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) * (D.n r : ℝ) ^ (-(E_last.card : ℤ))) :=
        mul_le_mul_of_nonneg_left hElast_prod (zpow_nonneg (le_of_lt hn_pos) _)
      _ = _ := by ring
  have hB_le : (1 + 1 / (4 * ((r : ℝ) + 1))) ^ Vint.card * (∏ v ∈ Vint, turnW v) ≤
      Real.exp (C * (L : ℝ) / (4 * ((r : ℝ) + 1))) *
      Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β),
        ((wp.dBin β).1 : ℝ)) := by
    refine mul_le_mul h1p_le hturn_bd ?_ (le_of_lt (Real.exp_pos _))
    refine Finset.prod_nonneg (fun v _ => ?_)
    rcases v with u | ⟨ci, q⟩
    · exact zero_le_one
    · exact D.wMat_nonneg _ _
  have hB_nn : 0 ≤ (1 + 1 / (4 * ((r : ℝ) + 1))) ^ Vint.card * (∏ v ∈ Vint, turnW v) := by
    refine mul_nonneg (by positivity) (Finset.prod_nonneg (fun v _ => ?_))
    rcases v with u | ⟨ci, q⟩
    · exact zero_le_one
    · exact D.wMat_nonneg _ _
  calc (ΨDom.card : ℝ) *
        ∏ e : {e : BpEdge bp // e ∈ bp.stageEdges j},
          ((partLinkCount D r (bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹)
      ≤ ((∏ v ∈ V0, domCard v) * (∏ e ∈ E_last, edgeInv e)) *
        ((1 + 1 / (4 * ((r : ℝ) + 1))) ^ Vint.card * (∏ v ∈ Vint, turnW v)) := hstep1
    _ ≤ (Real.exp ((s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) *
          (D.n r : ℝ) ^ (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
            (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0))) *
        (Real.exp (C * (L : ℝ) / (4 * ((r : ℝ) + 1))) *
          Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β),
            ((wp.dBin β).1 : ℝ))) :=
        mul_le_mul hA_le hB_le hB_nn (mul_nonneg (le_of_lt (Real.exp_pos _)) (zpow_nonneg (le_of_lt hn_pos) _))
    _ = _ := by rw [Real.exp_add]; ring

/-- Labeled embeddings lemma (`lem:embed`) for stage `Δ_j` and a fixed permitted stage labeling `ℓ_j`. -/
lemma stage_embed_bound {D : TwoPartDesign} {r : ℕ} {C ε η : ℝ}
    (wp : WeightedPattern D K0 C_nat I L) (hv : wp.bp.IsValid C ε)
    (ht : 1 ≤ wp.bp.pieceLen) (j : ℕ)
    (hpresc : ∀ S : Finset (Prescription D r), (S.card : ℝ) ≤ C * (L : ℝ) →
      letI := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
      (((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card : ℝ) ≤
        ((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) *
          ∏ e ∈ S, ((e.partSize : ℝ)⁻¹))
    (ℓ_j : {e : BpEdge wp.bp // e ∈ wp.bp.stageEdges j} → SignedLetter D.S)
    (hperm_j : IsPermittedStageLabel D wp ht j ℓ_j)
    [∀ Φ, DecidablePred (fun ψ : {v : BpVertex wp.bp // v ∈ wp.bp.stageVerts j} → D.VA r ⊕ D.VB r =>
      IsStageEmbed D r Φ wp.bp j ψ ℓ_j)] :
    let bp := wp.bp
    ∑ Φ ∈ GirthConfigs D r L,
      ((Finset.univ.filter (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
        IsStageEmbed D r Φ bp j ψ ℓ_j)).card : ℝ) ≤
      ((GirthConfigs D r L).card : ℝ) *
      Real.exp (η * (L : ℝ) + C * (L : ℝ) / (4 * ((r : ℝ) + 1)) +
        (s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) *
      (D.n r : ℝ) ^ (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
        (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) *
      Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β),
        ((wp.dBin β).1 : ℝ)) := by
  dsimp only
  rcases hperm_j with ⟨ℓ, hperm, hℓ_eq⟩
  have h1 := stage_embed_double_sum_le wp.bp hv j hpresc ℓ ℓ_j hℓ_eq
  have h2 := stage_dom_prod_bound (r := r) wp hv ht j ℓ hperm ℓ_j hℓ_eq
  calc ∑ Φ ∈ GirthConfigs D r L,
        ((Finset.univ.filter (fun ψ : {v : BpVertex wp.bp // v ∈ wp.bp.stageVerts j} → D.VA r ⊕ D.VB r =>
          IsStageEmbed D r Φ wp.bp j ψ ℓ_j)).card : ℝ)
      ≤ (((Fintype.piFinset (stageVertDom D r wp.bp j ℓ)).card : ℝ) *
          ∏ e : {e : BpEdge wp.bp // e ∈ wp.bp.stageEdges j},
            ((partLinkCount D r (wp.bp.chainPart e.1.1) (ℓ_j e) : ℝ)⁻¹)) *
        (((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ))) := h1
    _ ≤ (Real.exp (C * (L : ℝ) / (4 * ((r : ℝ) + 1)) +
            (s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) *
          (D.n r : ℝ) ^ (((wp.bp.stageVerts j).card : ℤ) - ((wp.bp.stageEdges j).card : ℤ) -
            (if j = 1 ∧ wp.bp.hasRoot = true then (1 : ℤ) else 0)) *
          Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece wp.bp => j ≤ wp.bp.pieceMult β),
            ((wp.dBin β).1 : ℝ))) *
        (((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring

end EmbedBound

section StageAndSumBounds

variable {K0 C_nat I L : ℕ}

/-- Active loop-free components `𝒰_j`: components `U ∈ allComps bp` with no loop and `j ≤ j_U`. -/
noncomputable def activeLoopFreeComps (bp : PatternBlueprint K0 C_nat I L) (j : ℕ) :
    Finset (Finset (BpPiece bp)) :=
  letI := Classical.decPred (fun U : Finset (BpPiece bp) => ¬ compHasLoop bp U ∧ j ≤ compJ bp U)
  (allComps bp).filter (fun U => ¬ compHasLoop bp U ∧ j ≤ compJ bp U)

lemma mem_activeLoopFreeComps {bp : PatternBlueprint K0 C_nat I L} {j : ℕ}
    {U : Finset (BpPiece bp)} :
    U ∈ activeLoopFreeComps bp j ↔ U ∈ allComps bp ∧ ¬ compHasLoop bp U ∧ j ≤ compJ bp U := by
  unfold activeLoopFreeComps
  simp

/-- Minimum weight bin index `d_U = min_{β ∈ U} d_β` of a component `U`. -/
def compMinBin {D : TwoPartDesign} (wp : WeightedPattern D K0 C_nat I L)
    (U : Finset (BpPiece wp.bp)) : ℕ :=
  if h : U.Nonempty then
    (U.image (fun β => (wp.dBin β).1)).min' (Finset.Nonempty.image h _)
  else 0

lemma compMinBin_le {D : TwoPartDesign} (wp : WeightedPattern D K0 C_nat I L)
    {U : Finset (BpPiece wp.bp)} {β : BpPiece wp.bp} (hβ : β ∈ U) :
    compMinBin wp U ≤ (wp.dBin β).1 := by
  unfold compMinBin
  have hne : U.Nonempty := ⟨β, hβ⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨β, hβ, rfl⟩)

lemma exists_mem_compMinBin {D : TwoPartDesign} (wp : WeightedPattern D K0 C_nat I L)
    {U : Finset (BpPiece wp.bp)} (hne : U.Nonempty) :
    ∃ β₀ ∈ U, (wp.dBin β₀).1 = compMinBin wp U := by
  unfold compMinBin
  simp only [hne, ↓reduceDIte]
  have hmem := Finset.min'_mem (U.image (fun β => (wp.dBin β).1)) (Finset.Nonempty.image hne _)
  exact Finset.mem_image.mp hmem

/-- Main stage upper bound `N^+_j` from Lemma `lem:stage`. -/
noncomputable def stageNPlus (D : TwoPartDesign) (r : ℕ)
    (wp : WeightedPattern D K0 C_nat I L) (j : ℕ) : ℝ :=
  (D.n r : ℝ) ^ (((wp.bp.stageVerts j).card : ℤ) - ((wp.bp.stageEdges j).card : ℤ) -
      (if j = 1 ∧ wp.bp.hasRoot = true then (1 : ℤ) else 0)) *
    Real.exp (
      - (∑ β ∈ Finset.univ.filter (fun β : BpPiece wp.bp => j ≤ wp.bp.pieceMult β),
          ((wp.dBin β).1 : ℝ)) +
      ∑ U ∈ activeLoopFreeComps wp.bp j,
        (2 * (compMinBin wp U : ℝ) - D.δ * wp.bp.pieceLen))

lemma stageNPlus_pos (D : TwoPartDesign) (r : ℕ)
    (wp : WeightedPattern D K0 C_nat I L) (j : ℕ) :
    0 < stageNPlus D r wp j := by
  unfold stageNPlus
  have hn : (0 : ℝ) < (D.n r : ℝ) := by
    have : (2 : ℝ) ≤ (D.n r : ℝ) := by exact_mod_cast design_n_ge_two D r
    linarith
  exact mul_pos (zpow_pos hn _) (Real.exp_pos _)

/-- Explicit uniform subexponential error exponent `log E_stage` in Lemma `lem:stage`. -/
noncomputable def stageErrExp (D : TwoPartDesign) (r K0 C_nat L : ℕ) (C η t κ : ℝ) : ℝ :=
  η * (L : ℝ) +
  C * (L : ℝ) / (4 * ((r : ℝ) + 1)) +
  (s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin) +
  (s0Const K0 C_nat : ℝ) * (t + 1) * Real.log (Fintype.card (SignedLetter D.S) : ℝ) +
  (2 * C * (L : ℝ) / t) * (κ * t + 2) * Real.log (Fintype.card (SignedLetter D.S) : ℝ)

private lemma exists_piece_of_lt_pieceLo {t : ℝ} (ht : 0 ≤ t) :
    ∀ (n p : ℕ), p < pieceLo t n → ∃ k < n, pieceLo t k ≤ p ∧ p < pieceLo t (k + 1)
  | 0, p, h => by
    have h0 : pieceLo t 0 = 0 := by unfold pieceLo; simp
    omega
  | n + 1, p, h => by
    by_cases hlt : p < pieceLo t n
    · obtain ⟨k, hk, h1, h2⟩ := exists_piece_of_lt_pieceLo ht n p hlt
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, by omega, h⟩

/-- Counting permitted stage-`j` labelings (`lem:stage` labeling count). -/
private lemma card_permitted_stage_labels_le {D : TwoPartDesign} {C ε : ℝ}
    (wp : WeightedPattern D K0 C_nat I L) (hv : wp.bp.IsValid C ε)
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    (ht_h0 : (D.h0 : ℝ) + 1 ≤ wp.bp.pieceLen) (ht_δ : 2 + 2 / D.δ ≤ wp.bp.pieceLen)
    (j : ℕ)
    [DecidablePred (IsPermittedStageLabel D wp (by have := (wp.bp.pieceLen_large hK0 hQ4).2.1; linarith) j)] :
    let bp := wp.bp
    let ht : 1 ≤ bp.pieceLen := by have := (bp.pieceLen_large hK0 hQ4).2.1; linarith
    ((Finset.univ.filter (IsPermittedStageLabel D wp ht j)).card : ℝ) ≤
      Real.exp (
        (s0Const K0 C_nat : ℝ) * (bp.pieceLen + 1) * Real.log (Fintype.card (SignedLetter D.S) : ℝ) +
        (2 * C * (L : ℝ) / bp.pieceLen) * (bp.pieceKappa * bp.pieceLen + 2) *
          Real.log (Fintype.card (SignedLetter D.S) : ℝ)) *
      Real.exp (∑ U ∈ activeLoopFreeComps bp j,
        (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) := by
  let bp := wp.bp
  obtain ⟨ht16, ht8, hover, hkap_pos, _⟩ := bp.pieceLen_large hK0 hQ4
  have ht1 : 1 ≤ bp.pieceLen := by linarith
  have hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen := by linarith
  let EndFrag : Finset (BpEdge bp) :=
    (bp.stageEdges j).filter (fun e => pieceLo bp.pieceLen (bp.numPieces e.1) ≤ e.2.1)
  let ActC : Finset (Finset (BpPiece bp)) :=
    (allComps bp).filter (fun U => j ≤ compJ bp U)
  -- Use subtype-indexed compatible assignments on each `U ∈ ActC`
  let CB : ∀ U : ActC, Finset (∀ β : U.1, Fin (bp.pieceLenNat β.1) → SignedLetter D.S) :=
    fun U =>
      (compatSet (D := D) bp hv hK0 hQ4 U.1).filter (fun a =>
        ∀ β : U.1, weightBin D (a β) = (wp.dBin β.1).1)
  let PermL := Finset.univ.filter (IsPermittedStageLabel D wp ht1 j)
  -- Encoding map from `PermL` to `(EndFrag → SignedLetter D.S) × (∀ U : ActC, CB U)`
  let enc : ({e : BpEdge bp // e ∈ bp.stageEdges j} → SignedLetter D.S) →
      (({e : BpEdge bp // e ∈ EndFrag} → SignedLetter D.S) ×
       (∀ U : ActC, ∀ β : U.1, Fin (bp.pieceLenNat β.1) → SignedLetter D.S)) :=
    fun ℓ_j =>
      if h : IsPermittedStageLabel D wp ht1 j ℓ_j then
        let ℓ := Classical.choose h
        (fun e => ℓ_j ⟨e.1, (Finset.mem_filter.mp e.2).1⟩,
         fun U β => pieceWord bp ht1 ℓ β.1)
      else
        (fun e => ℓ_j ⟨e.1, (Finset.mem_filter.mp e.2).1⟩,
         fun U β i => (Classical.arbitrary D.S, true))
  let Cod := (Finset.univ : Finset ({e : BpEdge bp // e ∈ EndFrag} → SignedLetter D.S)) ×ˢ
      Fintype.piFinset CB
  have hmaps : ∀ ℓ_j ∈ PermL, enc ℓ_j ∈ Cod := by
    intro ℓ_j hmem
    have hp : IsPermittedStageLabel D wp ht1 j ℓ_j := (Finset.mem_filter.mp hmem).2
    dsimp only [enc, Cod]
    simp only [hp, ↓reduceDIte, Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    intro U
    have hℓ_spec := Classical.choose_spec hp
    let ℓ := Classical.choose hp
    dsimp only [CB]
    refine Finset.mem_filter.mpr ⟨mem_compatSet.mpr ⟨fun β => pieceWord_reduced bp ht1 hℓ_spec.1.1 β.1,
      fun β₁ β₂ he => pieceWord_satisfies_edge ht1 hℓ_spec.1.1 (chosenEdgeData bp hv hK0 hQ4 he)⟩,
      fun β => hℓ_spec.1.2 β.1⟩
  have hinj : Set.InjOn enc (PermL : Set _) := by
    intro ℓ1 h1 ℓ2 h2 heq
    rw [Finset.mem_coe] at h1 h2
    have hp1 : IsPermittedStageLabel D wp ht1 j ℓ1 := (Finset.mem_filter.mp h1).2
    have hp2 : IsPermittedStageLabel D wp ht1 j ℓ2 := (Finset.mem_filter.mp h2).2
    dsimp only [enc] at heq
    simp only [hp1, hp2, ↓reduceDIte, Prod.mk.injEq] at heq
    rcases heq with ⟨hend, hcomp_eq⟩
    let w1 := Classical.choose hp1
    have hw1 := Classical.choose_spec hp1
    let w2 := Classical.choose hp2
    have hw2 := Classical.choose_spec hp2
    funext ⟨⟨ci, ⟨p, hp_lt⟩⟩, he_st⟩
    by_cases hfrag : pieceLo bp.pieceLen (bp.numPieces ci) ≤ p
    · have hmemF : (⟨ci, ⟨p, hp_lt⟩⟩ : BpEdge bp) ∈ EndFrag := Finset.mem_filter.mpr ⟨he_st, hfrag⟩
      exact congrFun hend ⟨⟨ci, ⟨p, hp_lt⟩⟩, hmemF⟩
    · have hlt : p < pieceLo bp.pieceLen (bp.numPieces ci) := by omega
      obtain ⟨k, hk_lt, hlo, hhi⟩ := exists_piece_of_lt_pieceLo (by linarith) (bp.numPieces ci) p hlt
      let β : BpPiece bp := ⟨ci, ⟨k, hk_lt⟩⟩
      let U := compOf bp β
      have hU_all : U ∈ allComps bp := Finset.mem_image.mpr ⟨β, Finset.mem_univ _, rfl⟩
      have hβU : β ∈ U := mem_compOf_self bp β
      have hjci : j ≤ bp.chainMult ci := (Finset.mem_filter.mp he_st).2
      have hjU : j ≤ compJ bp U := le_trans hjci (Finset.le_sup (f := bp.pieceMult) hβU)
      have hU_act : U ∈ ActC := Finset.mem_filter.mpr ⟨hU_all, hjU⟩
      have hpw : pieceWord bp ht1 w1 β = pieceWord bp ht1 w2 β := by
        have hUeq := congrFun hcomp_eq ⟨U, hU_act⟩
        exact congrFun hUeq ⟨β, hβU⟩
      let idx : Fin (bp.pieceLenNat β) := ⟨p - pieceLo bp.pieceLen k, by
        unfold PatternBlueprint.pieceLenNat; dsimp only [β]; omega⟩
      have hval := congrFun hpw idx
      unfold pieceWord at hval
      have hadd : pieceLo bp.pieceLen k + (p - pieceLo bp.pieceLen k) = p := by omega
      have he1 : (⟨ci, ⟨pieceLo bp.pieceLen k + (p - pieceLo bp.pieceLen k),
          by have := bp.pieceLo_succ_le_chainLen (by linarith) ci k hk_lt; omega⟩⟩ : BpEdge bp) =
          ⟨ci, ⟨p, hp_lt⟩⟩ := bpEdge_ext rfl hadd
      rw [hw1.2 ⟨⟨ci, ⟨p, hp_lt⟩⟩, he_st⟩, hw2.2 ⟨⟨ci, ⟨p, hp_lt⟩⟩, he_st⟩]
      change w1 ⟨ci, ⟨p, hp_lt⟩⟩ = w2 ⟨ci, ⟨p, hp_lt⟩⟩
      rw [← he1]
      exact hval
  have hcard_le : (PermL.card : ℝ) ≤ (Cod.card : ℝ) := by
    have hnat : PermL.card ≤ Cod.card := by
      calc PermL.card
          = (PermL.image enc).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Cod.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    exact_mod_cast hnat
  have hCod_card : (Cod.card : ℝ) =
      ((Fintype.card (SignedLetter D.S) : ℝ) ^ EndFrag.card) *
      ∏ U : ActC, ((CB U).card : ℝ) := by
    have hnat : Cod.card =
        (Fintype.card (SignedLetter D.S)) ^ EndFrag.card * ∏ U : ActC, (CB U).card := by
      dsimp only [Cod]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_piFinset]
    rw [hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  -- Bound `EndFrag.card`
  have hEndFrag_le : (EndFrag.card : ℝ) ≤ (s0Const K0 C_nat : ℝ) * (bp.pieceLen + 1) := by
    have hsubF : EndFrag ⊆ (Finset.univ : Finset (Fin bp.numChains)).biUnion (fun ci =>
        (Finset.Ico (pieceLo bp.pieceLen (bp.numPieces ci)) (bp.chainLen ci)).attach.image
          (fun p => (⟨ci, ⟨p.1, (Finset.mem_Ico.mp p.2).2⟩⟩ : BpEdge bp))) := by
      intro e he
      have ⟨_, hge⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨⟨e.2.1, Finset.mem_Ico.mpr ⟨hge, e.2.2⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hnat_sum : EndFrag.card ≤
        ∑ ci : Fin bp.numChains, (bp.chainLen ci - pieceLo bp.pieceLen (bp.numPieces ci)) := by
      calc EndFrag.card
          ≤ ((Finset.univ : Finset (Fin bp.numChains)).biUnion (fun ci =>
              (Finset.Ico (pieceLo bp.pieceLen (bp.numPieces ci)) (bp.chainLen ci)).attach.image
                (fun p => (⟨ci, ⟨p.1, (Finset.mem_Ico.mp p.2).2⟩⟩ : BpEdge bp)))).card :=
            Finset.card_le_card hsubF
        _ ≤ ∑ ci : Fin bp.numChains,
              ((Finset.Ico (pieceLo bp.pieceLen (bp.numPieces ci)) (bp.chainLen ci)).attach.image
                (fun p => (⟨ci, ⟨p.1, (Finset.mem_Ico.mp p.2).2⟩⟩ : BpEdge bp))).card :=
            Finset.card_biUnion_le
        _ = ∑ ci : Fin bp.numChains, (bp.chainLen ci - pieceLo bp.pieceLen (bp.numPieces ci)) := by
            refine Finset.sum_congr rfl (fun ci _ => ?_)
            rw [Finset.card_image_of_injective]
            · rw [Finset.card_attach, Nat.card_Ico]
            · intro a b hab; exact Subtype.ext (congrArg (fun e : BpEdge bp => e.2.1) hab)
    have hreal_sum : (EndFrag.card : ℝ) ≤
        ∑ ci : Fin bp.numChains, ((bp.chainLen ci - pieceLo bp.pieceLen (bp.numPieces ci) : ℕ) : ℝ) := by
      have : ((EndFrag.card : ℕ) : ℝ) ≤
          ((∑ ci : Fin bp.numChains, (bp.chainLen ci - pieceLo bp.pieceLen (bp.numPieces ci)) : ℕ) : ℝ) := by
        exact_mod_cast hnat_sum
      simpa using this
    calc (EndFrag.card : ℝ)
        ≤ ∑ ci : Fin bp.numChains, ((bp.chainLen ci - pieceLo bp.pieceLen (bp.numPieces ci) : ℕ) : ℝ) := hreal_sum
      _ ≤ ∑ _ci : Fin bp.numChains, (bp.pieceLen + 1) :=
          Finset.sum_le_sum (fun ci _ => le_of_lt (bp.endFrag_lt (by linarith) ci))
      _ = (bp.numChains : ℝ) * (bp.pieceLen + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (s0Const K0 C_nat : ℝ) * (bp.pieceLen + 1) := by
          have : (bp.numChains : ℝ) ≤ (s0Const K0 C_nat : ℝ) := by exact_mod_cast bp.hChains_le
          exact mul_le_mul_of_nonneg_right this (by linarith)
  have hT_pos : (0 : ℝ) < (Fintype.card (SignedLetter D.S) : ℝ) := by
    have : (5 : ℝ) ≤ (Fintype.card (SignedLetter D.S) : ℝ) := by exact_mod_cast card_signedLetter_ge_five D
    linarith
  have hT_ge1 : (1 : ℝ) ≤ (Fintype.card (SignedLetter D.S) : ℝ) := by
    have : (5 : ℝ) ≤ (Fintype.card (SignedLetter D.S) : ℝ) := by exact_mod_cast card_signedLetter_ge_five D
    linarith
  have hEndPow : ((Fintype.card (SignedLetter D.S) : ℝ) ^ EndFrag.card) ≤
      Real.exp ((s0Const K0 C_nat : ℝ) * (bp.pieceLen + 1) * Real.log (Fintype.card (SignedLetter D.S) : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hT_pos, mul_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hEndFrag_le (Real.log_nonneg hT_ge1))
  -- Bound `((CB U).card : ℝ)` for each `U : ActC`
  let _ : DecidablePred (compHasLoop bp) := Classical.decPred _
  have hCB_bound : ∀ U : ActC, ((CB U).card : ℝ) ≤
      ((propBranch D bp : ℝ) ^ U.1.card) *
      (if compHasLoop bp U.1 then (1 : ℝ)
       else Real.exp (2 * (compMinBin wp U.1 : ℝ) - D.δ * bp.pieceLen)) := by
    intro ⟨U, hU_act⟩
    have hU_all : U ∈ allComps bp := (Finset.mem_filter.mp hU_act).1
    by_cases hloop : compHasLoop bp U
    · simp only [hloop, ite_true, mul_one]
      have h1 : (CB ⟨U, hU_act⟩).card ≤ (compatSet (D := D) bp hv hK0 hQ4 U).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 := propagation_loop (D := D) bp hv hK0 hQ4 hU_all hloop
      exact_mod_cast le_trans h1 h2
    · simp only [hloop, ite_false]
      obtain ⟨β₀, hβ₀U, hd₀⟩ := exists_mem_compMinBin wp (allComps_nonempty hU_all)
      let _ : DecidablePred (fun w : Fin (bp.pieceLenNat β₀) → SignedLetter D.S =>
        IsReducedWord w ∧ weightBin D w = compMinBin wp U) := Classical.decPred _
      let Bin0 := Finset.univ.filter (fun w : Fin (bp.pieceLenNat β₀) → SignedLetter D.S =>
        IsReducedWord w ∧ weightBin D w = compMinBin wp U)
      have hpart : (CB ⟨U, hU_act⟩).card ≤
          ∑ v ∈ Bin0,
            ((compatSet (D := D) bp hv hK0 hQ4 U).filter (fun a => a ⟨β₀, hβ₀U⟩ = v)).card := by
        have hsub : CB ⟨U, hU_act⟩ ⊆ Bin0.biUnion (fun v =>
            (compatSet (D := D) bp hv hK0 hQ4 U).filter (fun a => a ⟨β₀, hβ₀U⟩ = v)) := by
          intro a ha
          have ⟨ha_c, ha_b⟩ := Finset.mem_filter.mp ha
          have hred : IsReducedWord (a ⟨β₀, hβ₀U⟩) := (mem_compatSet.mp ha_c).1 ⟨β₀, hβ₀U⟩
          have hbin : weightBin D (a ⟨β₀, hβ₀U⟩) = compMinBin wp U := (ha_b ⟨β₀, hβ₀U⟩).trans hd₀
          exact Finset.mem_biUnion.mpr ⟨a ⟨β₀, hβ₀U⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hred, hbin⟩,
            Finset.mem_filter.mpr ⟨ha_c, rfl⟩⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hext : ∑ v ∈ Bin0,
            ((compatSet (D := D) bp hv hK0 hQ4 U).filter (fun a => a ⟨β₀, hβ₀U⟩ = v)).card ≤
          Bin0.card * (propBranch D bp) ^ U.card := by
        have hpb_pos : 1 ≤ propBranch D bp :=
          Nat.one_le_pow _ _ (by have := card_signedLetter_ge_five D; omega)
        have hpow_le : (propBranch D bp) ^ (U.card - 1) ≤ (propBranch D bp) ^ U.card :=
          Nat.pow_le_pow_right hpb_pos (Nat.sub_le _ _)
        calc ∑ v ∈ Bin0,
              ((compatSet (D := D) bp hv hK0 hQ4 U).filter (fun a => a ⟨β₀, hβ₀U⟩ = v)).card
            ≤ ∑ _v ∈ Bin0, (propBranch D bp) ^ U.card :=
              Finset.sum_le_sum (fun v _ => le_trans (propagation_extend (D := D) bp hv hK0 hQ4 hU_all hβ₀U v) hpow_le)
          _ = Bin0.card * (propBranch D bp) ^ U.card := by rw [Finset.sum_const, smul_eq_mul]
      have hBin0_le : (Bin0.card : ℝ) ≤ Real.exp (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen) := by
        have hhb := bp.pieceLenNat_bounds (by linarith) β₀
        exact (weight_bins_bound D ht_h0 ht_δ ht8 hhb.1 hhb.2).2 (compMinBin wp U)
      have hnat_r : ((CB ⟨U, hU_act⟩).card : ℝ) ≤ (Bin0.card : ℝ) * ((propBranch D bp : ℝ) ^ U.card) := by
        exact_mod_cast le_trans hpart hext
      calc ((CB ⟨U, hU_act⟩).card : ℝ)
          ≤ (Bin0.card : ℝ) * ((propBranch D bp : ℝ) ^ U.card) := hnat_r
        _ ≤ Real.exp (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen) * ((propBranch D bp : ℝ) ^ U.card) :=
            mul_le_mul_of_nonneg_right hBin0_le (pow_nonneg (Nat.cast_nonneg _) _)
        _ = ((propBranch D bp : ℝ) ^ U.card) * Real.exp (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen) := mul_comm _ _
  -- Product of `hCB_bound` over `U : ActC`
  have hprod_CB : ∏ U : ActC, ((CB U).card : ℝ) ≤
      ((propBranch D bp : ℝ) ^ (Fintype.card (BpPiece bp))) *
      Real.exp (∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) := by
    have hstep : ∏ U : ActC, ((CB U).card : ℝ) ≤
        (∏ U ∈ ActC, ((propBranch D bp : ℝ) ^ U.card)) *
        (∏ U ∈ ActC, if compHasLoop bp U then (1 : ℝ)
          else Real.exp (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) := by
      calc ∏ U : ActC, ((CB U).card : ℝ)
          ≤ ∏ U : ActC, (((propBranch D bp : ℝ) ^ U.1.card) *
              (if compHasLoop bp U.1 then (1 : ℝ)
               else Real.exp (2 * (compMinBin wp U.1 : ℝ) - D.δ * bp.pieceLen))) :=
            finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => Nat.cast_nonneg _) (fun U _ => hCB_bound U)
        _ = (∏ U : ActC, ((propBranch D bp : ℝ) ^ U.1.card)) *
            (∏ U : ActC, if compHasLoop bp U.1 then (1 : ℝ)
              else Real.exp (2 * (compMinBin wp U.1 : ℝ) - D.δ * bp.pieceLen)) :=
            Finset.prod_mul_distrib
        _ = _ := by
            rw [Finset.prod_coe_sort ActC (fun U => (propBranch D bp : ℝ) ^ U.card),
                Finset.prod_coe_sort ActC (fun U => if compHasLoop bp U then (1 : ℝ)
                  else Real.exp (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen))]
    have hpb_ge1 : (1 : ℝ) ≤ (propBranch D bp : ℝ) := by
      have : 1 ≤ propBranch D bp := Nat.one_le_pow _ _ (by have := card_signedLetter_ge_five D; omega)
      exact_mod_cast this
    have hsum_U_le : ∑ U ∈ ActC, U.card ≤ Fintype.card (BpPiece bp) := by
      calc ∑ U ∈ ActC, U.card
          ≤ ∑ U ∈ allComps bp, U.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = Fintype.card (BpPiece bp) := sum_allComps_card bp hpos
    have hpow_pb : ∏ U ∈ ActC, ((propBranch D bp : ℝ) ^ U.card) ≤
        (propBranch D bp : ℝ) ^ (Fintype.card (BpPiece bp)) := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hpb_ge1 hsum_U_le
    have hexp_lf : (∏ U ∈ ActC, if compHasLoop bp U then (1 : ℝ)
          else Real.exp (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) =
        Real.exp (∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) := by
      rw [← Finset.prod_filter_not_mul_prod_filter ActC (compHasLoop bp)]
      have h1 : ∏ U ∈ ActC.filter (compHasLoop bp), (if compHasLoop bp U then (1 : ℝ)
          else Real.exp (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) = 1 :=
        Finset.prod_eq_one (fun U hU => by simp [(Finset.mem_filter.mp hU).2])
      have h2 : ActC.filter (fun U => ¬ compHasLoop bp U) = activeLoopFreeComps bp j := by
        ext U
        simp only [ActC, Finset.mem_filter, mem_activeLoopFreeComps]
        tauto
      rw [h1, mul_one, h2]
      have h3 : ∏ U ∈ activeLoopFreeComps bp j, (if compHasLoop bp U then (1 : ℝ)
          else Real.exp (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) =
          ∏ U ∈ activeLoopFreeComps bp j, Real.exp (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen) :=
        Finset.prod_congr rfl (fun U hU => by simp [(mem_activeLoopFreeComps.mp hU).2.1])
      rw [h3, Real.exp_sum]
    calc ∏ U : ActC, ((CB U).card : ℝ)
        ≤ (∏ U ∈ ActC, ((propBranch D bp : ℝ) ^ U.card)) *
          (∏ U ∈ ActC, if compHasLoop bp U then (1 : ℝ)
            else Real.exp (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) := hstep
      _ = (∏ U ∈ ActC, ((propBranch D bp : ℝ) ^ U.card)) *
          Real.exp (∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) := by
          rw [hexp_lf]
      _ ≤ ((propBranch D bp : ℝ) ^ (Fintype.card (BpPiece bp))) *
          Real.exp (∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) :=
          mul_le_mul_of_nonneg_right hpow_pb (le_of_lt (Real.exp_pos _))
  -- Bound `(propBranch D bp : ℝ) ^ Fintype.card (BpPiece bp)`
  have hpb_exp : ((propBranch D bp : ℝ) ^ (Fintype.card (BpPiece bp))) ≤
      Real.exp ((2 * C * (L : ℝ) / bp.pieceLen) * (bp.pieceKappa * bp.pieceLen + 2) *
        Real.log (Fintype.card (SignedLetter D.S) : ℝ)) := by
    unfold propBranch
    rw [Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hT_pos, mul_comm]
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hT_ge1)
    rw [Nat.cast_mul]
    have hceil : (Nat.ceil (bp.pieceKappa * bp.pieceLen + 1) : ℝ) ≤ bp.pieceKappa * bp.pieceLen + 2 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ bp.pieceKappa * bp.pieceLen + 1)
      linarith
    have hpc : (Fintype.card (BpPiece bp) : ℝ) ≤ 2 * C * (L : ℝ) / bp.pieceLen :=
      le_trans (by exact_mod_cast bp.card_piece_le_card_occ hv) (bp.card_occ_le hv ht8)
    calc (Nat.ceil (bp.pieceKappa * bp.pieceLen + 1) : ℝ) * (Fintype.card (BpPiece bp) : ℝ)
        ≤ (bp.pieceKappa * bp.pieceLen + 2) * (2 * C * (L : ℝ) / bp.pieceLen) :=
          mul_le_mul hceil hpc (Nat.cast_nonneg _) (by positivity)
      _ = (2 * C * (L : ℝ) / bp.pieceLen) * (bp.pieceKappa * bp.pieceLen + 2) := mul_comm _ _
  -- Combine everything!
  calc (PermL.card : ℝ)
      ≤ ((Fintype.card (SignedLetter D.S) : ℝ) ^ EndFrag.card) * ∏ U : ActC, ((CB U).card : ℝ) := by
        rw [← hCod_card]; exact hcard_le
    _ ≤ Real.exp ((s0Const K0 C_nat : ℝ) * (bp.pieceLen + 1) * Real.log (Fintype.card (SignedLetter D.S) : ℝ)) *
        (Real.exp ((2 * C * (L : ℝ) / bp.pieceLen) * (bp.pieceKappa * bp.pieceLen + 2) *
          Real.log (Fintype.card (SignedLetter D.S) : ℝ)) *
         Real.exp (∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen))) := by
        refine mul_le_mul hEndPow ?_ (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (le_of_lt (Real.exp_pos _))
        exact le_trans hprod_CB (mul_le_mul_of_nonneg_right hpb_exp (le_of_lt (Real.exp_pos _)))
    _ = _ := by rw [Real.exp_add]; ring

/-- Stage expectation bound (`lem:stage`): sum of `(StagePairs Φ wp ht j).card` over `GirthConfigs`. -/
lemma stage_expectation_bound {D : TwoPartDesign} {r : ℕ} {C ε η : ℝ}
    (wp : WeightedPattern D K0 C_nat I L) (hv : wp.bp.IsValid C ε)
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    (ht_h0 : (D.h0 : ℝ) + 1 ≤ wp.bp.pieceLen) (ht_δ : 2 + 2 / D.δ ≤ wp.bp.pieceLen)
    (j : ℕ)
    (hpresc : ∀ S : Finset (Prescription D r), (S.card : ℝ) ≤ C * (L : ℝ) →
      letI := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
      (((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card : ℝ) ≤
        ((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) *
          ∏ e ∈ S, ((e.partSize : ℝ)⁻¹)) :
    let ht : 1 ≤ wp.bp.pieceLen := by have := (wp.bp.pieceLen_large hK0 hQ4).2.1; linarith
    ∑ Φ ∈ GirthConfigs D r L, ((StagePairs D r Φ wp ht j).card : ℝ) ≤
      ((GirthConfigs D r L).card : ℝ) *
      Real.exp (stageErrExp D r K0 C_nat L C η wp.bp.pieceLen wp.bp.pieceKappa) *
      stageNPlus D r wp j := by
  dsimp only
  let bp := wp.bp
  have ht : 1 ≤ bp.pieceLen := by have := (bp.pieceLen_large hK0 hQ4).2.1; linarith
  let _ : DecidablePred (IsPermittedStageLabel D wp ht j) := Classical.decPred _
  let _ : ∀ Φ ℓ_j, DecidablePred (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
    IsStageEmbed D r Φ bp j ψ ℓ_j) := fun _ _ => Classical.decPred _
  let PermL := Finset.univ.filter (IsPermittedStageLabel D wp ht j)
  -- Partition `StagePairs` by `ℓ_j ∈ PermL`
  have hpart : ∀ Φ : ConfigSpace D r,
      (StagePairs D r Φ wp ht j).card =
      ∑ ℓ_j ∈ PermL,
        (Finset.univ.filter (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
          IsStageEmbed D r Φ bp j ψ ℓ_j)).card := by
    intro Φ
    have hbi : StagePairs D r Φ wp ht j =
        PermL.biUnion (fun ℓ_j =>
          (Finset.univ.filter (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
            IsStageEmbed D r Φ bp j ψ ℓ_j)).image (fun ψ => (ψ, ℓ_j))) := by
      ext ⟨ψ, ℓ_j⟩
      simp only [mem_stagePairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, PermL, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, he⟩; exact ⟨ℓ_j, hp, ψ, he, rfl, rfl⟩
      · rintro ⟨ℓ', hp', ψ', he', rfl, rfl⟩; exact ⟨hp', he'⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun ℓ_j _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1))
    · intro l1 _ l2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj hEq).2.symm
  have hswap :
      ∑ Φ ∈ GirthConfigs D r L, ((StagePairs D r Φ wp ht j).card : ℝ) =
      ∑ ℓ_j ∈ PermL, ∑ Φ ∈ GirthConfigs D r L,
        ((Finset.univ.filter (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
          IsStageEmbed D r Φ bp j ψ ℓ_j)).card : ℝ) := by
    have hnat :
        ∑ Φ ∈ GirthConfigs D r L, (StagePairs D r Φ wp ht j).card =
        ∑ ℓ_j ∈ PermL, ∑ Φ ∈ GirthConfigs D r L,
          (Finset.univ.filter (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
            IsStageEmbed D r Φ bp j ψ ℓ_j)).card := by
      simp_rw [hpart]; exact Finset.sum_comm
    exact_mod_cast hnat
  dsimp only [bp] at hswap
  rw [hswap]
  have hper_label : ∀ ℓ_j ∈ PermL,
      ∑ Φ ∈ GirthConfigs D r L,
        ((Finset.univ.filter (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
          IsStageEmbed D r Φ bp j ψ ℓ_j)).card : ℝ) ≤
      ((GirthConfigs D r L).card : ℝ) *
      Real.exp (η * (L : ℝ) + C * (L : ℝ) / (4 * ((r : ℝ) + 1)) +
        (s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) *
      (D.n r : ℝ) ^ (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
        (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) *
      Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β),
        ((wp.dBin β).1 : ℝ)) :=
    fun ℓ_j hℓ => stage_embed_bound wp hv ht j hpresc ℓ_j (Finset.mem_filter.mp hℓ).2
  have hL_bd := card_permitted_stage_labels_le wp hv hK0 hQ4 ht_h0 ht_δ j
  have hn_pos : (0 : ℝ) < (D.n r : ℝ) := by
    have : (2 : ℝ) ≤ (D.n r : ℝ) := by exact_mod_cast design_n_ge_two D r
    linarith
  calc ∑ ℓ_j ∈ PermL, ∑ Φ ∈ GirthConfigs D r L,
        ((Finset.univ.filter (fun ψ : {v : BpVertex bp // v ∈ bp.stageVerts j} → D.VA r ⊕ D.VB r =>
          IsStageEmbed D r Φ bp j ψ ℓ_j)).card : ℝ)
      ≤ (PermL.card : ℝ) *
        (((GirthConfigs D r L).card : ℝ) *
         Real.exp (η * (L : ℝ) + C * (L : ℝ) / (4 * ((r : ℝ) + 1)) +
           (s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) *
         (D.n r : ℝ) ^ (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
           (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) *
         Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β),
           ((wp.dBin β).1 : ℝ))) := by
        calc _ ≤ ∑ _ℓ_j ∈ PermL, _ := Finset.sum_le_sum hper_label
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.exp (
          (s0Const K0 C_nat : ℝ) * (bp.pieceLen + 1) * Real.log (Fintype.card (SignedLetter D.S) : ℝ) +
          (2 * C * (L : ℝ) / bp.pieceLen) * (bp.pieceKappa * bp.pieceLen + 2) *
            Real.log (Fintype.card (SignedLetter D.S) : ℝ)) *
         Real.exp (∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen))) *
        (((GirthConfigs D r L).card : ℝ) *
         Real.exp (η * (L : ℝ) + C * (L : ℝ) / (4 * ((r : ℝ) + 1)) +
           (s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) *
         (D.n r : ℝ) ^ (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
           (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) *
         Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β),
           ((wp.dBin β).1 : ℝ))) := by
        refine mul_le_mul_of_nonneg_right hL_bd ?_
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
          (zpow_nonneg (le_of_lt hn_pos) _)) (le_of_lt (Real.exp_pos _))
    _ = ((GirthConfigs D r L).card : ℝ) *
        Real.exp (stageErrExp D r K0 C_nat L C η bp.pieceLen bp.pieceKappa) *
        stageNPlus D r wp j := by
        unfold stageErrExp stageNPlus
        have h1 :
            Real.exp (
              (s0Const K0 C_nat : ℝ) * (bp.pieceLen + 1) * Real.log (Fintype.card (SignedLetter D.S) : ℝ) +
              (2 * C * (L : ℝ) / bp.pieceLen) * (bp.pieceKappa * bp.pieceLen + 2) *
                Real.log (Fintype.card (SignedLetter D.S) : ℝ)) *
            Real.exp (∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) *
            Real.exp (η * (L : ℝ) + C * (L : ℝ) / (4 * ((r : ℝ) + 1)) +
              (s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) *
            Real.exp (- ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β),
              ((wp.dBin β).1 : ℝ)) =
            Real.exp (
              η * (L : ℝ) + C * (L : ℝ) / (4 * ((r : ℝ) + 1)) +
              (s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin) +
              (s0Const K0 C_nat : ℝ) * (bp.pieceLen + 1) * Real.log (Fintype.card (SignedLetter D.S) : ℝ) +
              (2 * C * (L : ℝ) / bp.pieceLen) * (bp.pieceKappa * bp.pieceLen + 2) *
                Real.log (Fintype.card (SignedLetter D.S) : ℝ)) *
            Real.exp (
              - ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β),
                  ((wp.dBin β).1 : ℝ) +
              ∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) := by
          simp only [← Real.exp_add]
          congr 1; ring
        linear_combination ((GirthConfigs D r L).card : ℝ) *
          (D.n r : ℝ) ^ (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
            (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) * h1

/-- Explicit uniform sublinear error term in Lemma `lem:sum`. -/
noncomputable def sumErrTerm (D : TwoPartDesign) (K0 C_nat I L : ℕ) (C t : ℝ) : ℝ :=
  (D.δ / 2) * (2 * C * (L : ℝ) / t + (T0Const K0 C_nat : ℝ) * (t + 1)) +
  Real.log (1 / D.wMin) * (64 * (k0Const K0 C_nat I : ℝ) * t + C * (L : ℝ) / (t - 1))

/-- Summation lemma (`lem:sum`): sum of `log (stageNPlus)` across stages `1 ≤ j ≤ j_*`. -/
lemma sum_log_stageNPlus_le {D : TwoPartDesign} {r : ℕ} {C ε : ℝ}
    (wp : WeightedPattern D K0 C_nat I L) (hwp : wp.IsValid C ε)
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L) :
    let bp := wp.bp
    ∑ j ∈ Finset.Icc 1 bp.jStar, Real.log (stageNPlus D r wp j) ≤
      -(D.δ / 2) * (bp.totalLen : ℝ) +
      Real.log (1 / D.wMin) * ((bp.totalLen : ℝ) - (bp.pairedLen : ℝ)) +
      sumErrTerm D K0 C_nat I L C bp.pieceLen := by
  let bp := wp.bp
  have hv := hwp.1
  have hbin := hwp.2
  obtain ⟨ht16, ht8, hover, _, _⟩ := bp.pieceLen_large hK0 hQ4
  have hpos : 0 < (1 - bp.pieceKappa) * bp.pieceLen := by linarith
  have hL_pos : 1 ≤ L := by
    have hQ1 : 1 ≤ dirichletQ (k0Const K0 C_nat I) L := by omega
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0; unfold dirichletQ at hQ1
    have hk0 : 0 < 2 * (k0Const K0 C_nat I : ℝ) + 2 := by positivity
    rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt (one_div_pos.mpr hk0)), Nat.floor_zero] at hQ1
    omega
  have hjStar_pos : 1 ≤ bp.jStar := jStar_pos_of_valid hv hL_pos
  have hn_ge2 : (2 : ℝ) ≤ (D.n r : ℝ) := by exact_mod_cast design_n_ge_two D r
  have hn_pos : (0 : ℝ) < (D.n r : ℝ) := by linarith
  have hlogn_nn : 0 ≤ Real.log (D.n r : ℝ) := Real.log_nonneg (by linarith)
  -- Step 1: Expand `log (stageNPlus D r wp j)`
  have hlog_eq : ∀ j : ℕ, Real.log (stageNPlus D r wp j) =
      ((((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
          (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0) : ℤ) : ℝ) * Real.log (D.n r : ℝ) -
      (∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β), ((wp.dBin β).1 : ℝ)) +
      (∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) := by
    intro j
    unfold stageNPlus
    rw [Real.log_mul (ne_of_gt (zpow_pos hn_pos _)) (ne_of_gt (Real.exp_pos _)),
      Real.log_zpow, Real.log_exp]
    ring
  simp_rw [hlog_eq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  -- Coefficient of `log (D.n r)` is ≤ 0 by `vertex_budget_int`
  have hcoeff_le :
      (∑ j ∈ Finset.Icc 1 bp.jStar,
        ((((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
          (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0) : ℤ) : ℝ)) ≤ 0 := by
    have hint : ∑ j ∈ Finset.Icc 1 bp.jStar,
        (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
          (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      have hvb := bp.vertex_budget_int hv
      have hroot_sum : ∑ j ∈ Finset.Icc 1 bp.jStar,
          (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0) =
          if bp.hasRoot = true then (1 : ℤ) else 0 := by
        have h1mem : 1 ∈ Finset.Icc 1 bp.jStar := Finset.mem_Icc.mpr ⟨le_rfl, hjStar_pos⟩
        rw [Finset.sum_eq_single 1]
        · simp
        · intro j _ hne; simp [hne]
        · intro hnot; exact absurd h1mem hnot
      rw [hroot_sum]
      omega
    have hcast :
        (∑ j ∈ Finset.Icc 1 bp.jStar,
          ((((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
            (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0) : ℤ) : ℝ)) =
        ((∑ j ∈ Finset.Icc 1 bp.jStar,
          (((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
            (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0)) : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    exact_mod_cast hint
  have hlogn_term :
      (∑ j ∈ Finset.Icc 1 bp.jStar,
        ((((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
          (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0) : ℤ) : ℝ)) * Real.log (D.n r : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_le hlogn_nn
  -- Swap sums for pieces
  have hpiece_sum :
      ∑ j ∈ Finset.Icc 1 bp.jStar,
        ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β), ((wp.dBin β).1 : ℝ) =
      ∑ β : BpPiece bp, (bp.pieceMult β : ℝ) * ((wp.dBin β).1 : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    have hle : bp.pieceMult β ≤ bp.jStar :=
      Finset.le_sup (f := bp.chainMult) (Finset.mem_univ β.1)
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 bp.jStar).filter (fun j => j ≤ bp.pieceMult β) =
        Finset.Icc 1 (bp.pieceMult β) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    congr 1
  -- Swap sums for loop-free components
  let _ : DecidablePred (compHasLoop bp) := Classical.decPred _
  have hcomp_sum :
      ∑ j ∈ Finset.Icc 1 bp.jStar,
        ∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen) =
      ∑ U ∈ allComps bp,
        if compHasLoop bp U then (0 : ℝ)
        else (compJ bp U : ℝ) * (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen) := by
    have hrew : ∀ j : ℕ,
        ∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen) =
        ∑ U ∈ allComps bp,
          if ¬ compHasLoop bp U ∧ j ≤ compJ bp U then
            (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)
          else 0 := by
      intro j
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext U; simp only [mem_activeLoopFreeComps, Finset.mem_filter]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    by_cases hloop : compHasLoop bp U
    · simp [hloop]
    · simp only [hloop, not_false_eq_true, true_and, ite_false]
      rw [← Finset.sum_filter]
      have hle : compJ bp U ≤ bp.jStar := by
        unfold compJ
        exact Finset.sup_le (fun β _ => Finset.le_sup (f := bp.chainMult) (Finset.mem_univ β.1))
      have hfilt : (Finset.Icc 1 bp.jStar).filter (fun j => j ≤ compJ bp U) =
          Finset.Icc 1 (compJ bp U) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      congr 1
  -- Group piece sum by components
  have hpiece_by_comp :
      ∑ β : BpPiece bp, (bp.pieceMult β : ℝ) * ((wp.dBin β).1 : ℝ) =
      ∑ U ∈ allComps bp, ∑ β ∈ U, (bp.pieceMult β : ℝ) * ((wp.dBin β).1 : ℝ) := by
    symm
    change ∑ U ∈ allComps bp, ∑ β ∈ id U, (bp.pieceMult β : ℝ) * ((wp.dBin β).1 : ℝ) = _
    rw [← Finset.sum_biUnion (allComps_disjoint hpos), allComps_biUnion]
  -- Define `A_U` and bound each component
  let AU : Finset (BpPiece bp) → ℝ := fun U =>
    -(∑ β ∈ U, (bp.pieceMult β : ℝ) * ((wp.dBin β).1 : ℝ)) +
    if compHasLoop bp U then (0 : ℝ)
    else (compJ bp U : ℝ) * (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)
  have hAU_bound : ∀ U ∈ allComps bp,
      AU U ≤ -(D.δ / 2) * bp.pieceLen * (compN bp U : ℝ) +
        Real.log (1 / D.wMin) * bp.pieceLen * (compK bp U : ℝ) := by
    intro U hU
    have hlogw_nn : 0 ≤ Real.log (1 / D.wMin) := log_inv_wMin_nonneg D
    have hterm2_nn : 0 ≤ Real.log (1 / D.wMin) * bp.pieceLen * (compK bp U : ℝ) := by
      have : (0 : ℝ) ≤ (compK bp U : ℝ) := Nat.cast_nonneg _
      have : 0 ≤ bp.pieceLen := by linarith
      positivity
    obtain ⟨β₀, hβ₀U, hd₀⟩ := exists_mem_compMinBin wp (allComps_nonempty hU)
    have hdU_lo : D.δ * bp.pieceLen / 2 ≤ (compMinBin wp U : ℝ) := by
      rw [← hd₀]; exact (hbin β₀).1
    have hdU_hi : (compMinBin wp U : ℝ) ≤ bp.pieceLen * Real.log (1 / D.wMin) := by
      rw [← hd₀]; exact (hbin β₀).2
    have hNU_eq : (compN bp U : ℝ) = ∑ β ∈ U, (bp.pieceMult β : ℝ) := by
      unfold compN; push_cast; rfl
    by_cases hloop : compHasLoop bp U
    · dsimp only [AU]
      simp only [hloop, ite_true, add_zero]
      have hsum_ge : (D.δ / 2) * bp.pieceLen * (compN bp U : ℝ) ≤
          ∑ β ∈ U, (bp.pieceMult β : ℝ) * ((wp.dBin β).1 : ℝ) := by
        rw [hNU_eq, Finset.mul_sum]
        refine Finset.sum_le_sum (fun β _ => ?_)
        have := (hbin β).1
        have hmn : (0 : ℝ) ≤ (bp.pieceMult β : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    · dsimp only [AU]
      simp only [hloop, ite_false]
      have hsum_ge_dU : (compN bp U : ℝ) * (compMinBin wp U : ℝ) ≤
          ∑ β ∈ U, (bp.pieceMult β : ℝ) * ((wp.dBin β).1 : ℝ) := by
        rw [hNU_eq, Finset.sum_mul]
        refine Finset.sum_le_sum (fun β hβ => ?_)
        have hle : (compMinBin wp U : ℝ) ≤ ((wp.dBin β).1 : ℝ) := by
          exact_mod_cast compMinBin_le wp hβ
        exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      have hAU_lf :
          -(∑ β ∈ U, (bp.pieceMult β : ℝ) * ((wp.dBin β).1 : ℝ)) +
            (compJ bp U : ℝ) * (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen) ≤
          (2 * (compJ bp U : ℝ) - (compN bp U : ℝ)) * (compMinBin wp U : ℝ) -
            D.δ * bp.pieceLen * (compJ bp U : ℝ) := by
        linarith
      by_cases h2j : 2 * compJ bp U ≤ compN bp U
      · have h2j_r : 2 * (compJ bp U : ℝ) - (compN bp U : ℝ) ≤ 0 := by
          have : 2 * (compJ bp U : ℝ) ≤ (compN bp U : ℝ) := by exact_mod_cast h2j
          linarith
        have h1 : (2 * (compJ bp U : ℝ) - (compN bp U : ℝ)) * (compMinBin wp U : ℝ) ≤
            (2 * (compJ bp U : ℝ) - (compN bp U : ℝ)) * (D.δ * bp.pieceLen / 2) :=
          mul_le_mul_of_nonpos_left hdU_lo h2j_r
        linarith
      · have h2j_gt : (compN bp U : ℝ) < 2 * (compJ bp U : ℝ) := by
          have : compN bp U < 2 * compJ bp U := by omega
          exact_mod_cast this
        have hmult := comp_mult_bound bp hv hK0 hQ4 hU hloop
        have hdiff_le : 2 * (compJ bp U : ℝ) - (compN bp U : ℝ) ≤ (compK bp U : ℝ) := by
          have : 2 * (compJ bp U : ℝ) ≤ (compN bp U : ℝ) + (compK bp U : ℝ) := by exact_mod_cast hmult
          linarith
        have h1 : (2 * (compJ bp U : ℝ) - (compN bp U : ℝ)) * (compMinBin wp U : ℝ) ≤
            (compK bp U : ℝ) * (bp.pieceLen * Real.log (1 / D.wMin)) :=
          mul_le_mul hdiff_le hdU_hi (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h2 : (D.δ / 2) * bp.pieceLen * (compN bp U : ℝ) ≤ D.δ * bp.pieceLen * (compJ bp U : ℝ) := by
          have hδt : 0 < D.δ * bp.pieceLen := mul_pos D.hδ_pos (by linarith)
          nlinarith
        linarith
  -- Step 3: Sum `hAU_bound` over `U ∈ allComps bp` and substitute `totalLen_le_occ_sum` + `unjoined_occ_bound`
  have hsum_AU : ∑ U ∈ allComps bp, AU U ≤
      -(D.δ / 2) * (bp.pieceLen * (Fintype.card (BpOcc bp) : ℝ)) +
      Real.log (1 / D.wMin) * (bp.pieceLen * ((unjoinedOccs bp).card : ℝ)) := by
    calc ∑ U ∈ allComps bp, AU U
        ≤ ∑ U ∈ allComps bp, (-(D.δ / 2) * bp.pieceLen * (compN bp U : ℝ) +
            Real.log (1 / D.wMin) * bp.pieceLen * (compK bp U : ℝ)) :=
          Finset.sum_le_sum hAU_bound
      _ = -(D.δ / 2) * bp.pieceLen * (∑ U ∈ allComps bp, (compN bp U : ℝ)) +
          Real.log (1 / D.wMin) * bp.pieceLen * (∑ U ∈ allComps bp, (compK bp U : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = -(D.δ / 2) * (bp.pieceLen * (Fintype.card (BpOcc bp) : ℝ)) +
          Real.log (1 / D.wMin) * (bp.pieceLen * ((unjoinedOccs bp).card : ℝ)) := by
          have hN : (∑ U ∈ allComps bp, (compN bp U : ℝ)) = (Fintype.card (BpOcc bp) : ℝ) := by
            have := sum_allComps_compN bp hpos; exact_mod_cast this
          have hK : (∑ U ∈ allComps bp, (compK bp U : ℝ)) = ((unjoinedOccs bp).card : ℝ) := by
            have := sum_allComps_compK bp hpos; exact_mod_cast this
          rw [hN, hK]; ring
  have hocc_lower :
      (bp.totalLen : ℝ) - (2 * C * (L : ℝ) / bp.pieceLen + (T0Const K0 C_nat : ℝ) * (bp.pieceLen + 1)) ≤
      bp.pieceLen * (Fintype.card (BpOcc bp) : ℝ) := by
    have h1 := bp.totalLen_le_occ_sum (by linarith)
    have h2 := bp.card_occ_le hv ht8
    linarith
  have hunj_upper := unjoined_occ_bound bp hv hK0 hQ4
  have hterm1 : -(D.δ / 2) * (bp.pieceLen * (Fintype.card (BpOcc bp) : ℝ)) ≤
      -(D.δ / 2) * (bp.totalLen : ℝ) +
      (D.δ / 2) * (2 * C * (L : ℝ) / bp.pieceLen + (T0Const K0 C_nat : ℝ) * (bp.pieceLen + 1)) := by
    have hδ : 0 ≤ D.δ / 2 := by linarith [D.hδ_pos]
    nlinarith
  have hterm2 : Real.log (1 / D.wMin) * (bp.pieceLen * ((unjoinedOccs bp).card : ℝ)) ≤
      Real.log (1 / D.wMin) * ((bp.totalLen : ℝ) - (bp.pairedLen : ℝ)) +
      Real.log (1 / D.wMin) * (64 * (k0Const K0 C_nat I : ℝ) * bp.pieceLen + C * (L : ℝ) / (bp.pieceLen - 1)) := by
    have hlw := log_inv_wMin_nonneg D
    nlinarith
  have hstep_comb :
      (∑ j ∈ Finset.Icc 1 bp.jStar,
        ((((bp.stageVerts j).card : ℤ) - ((bp.stageEdges j).card : ℤ) -
          (if j = 1 ∧ bp.hasRoot = true then (1 : ℤ) else 0) : ℤ) : ℝ)) * Real.log (D.n r : ℝ) -
      (∑ j ∈ Finset.Icc 1 bp.jStar,
        ∑ β ∈ Finset.univ.filter (fun β : BpPiece bp => j ≤ bp.pieceMult β), ((wp.dBin β).1 : ℝ)) +
      (∑ j ∈ Finset.Icc 1 bp.jStar,
        ∑ U ∈ activeLoopFreeComps bp j, (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) ≤
      ∑ U ∈ allComps bp, AU U := by
    rw [hpiece_sum, hpiece_by_comp, hcomp_sum]
    have hAU_sum : ∑ U ∈ allComps bp, AU U =
        -(∑ U ∈ allComps bp, ∑ β ∈ U, (bp.pieceMult β : ℝ) * ((wp.dBin β).1 : ℝ)) +
        ∑ U ∈ allComps bp, (if compHasLoop bp U then (0 : ℝ)
          else (compJ bp U : ℝ) * (2 * (compMinBin wp U : ℝ) - D.δ * bp.pieceLen)) := by
      dsimp only [AU]; rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linarith
  unfold sumErrTerm
  linarith

end StageAndSumBounds

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound
