import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound.Moore

/-!
# M6 Submodule 2c: Thin Trace Graphs, Blueprint Extraction, and Realizations

Defines:
- `PatternBlueprint.IsAdmissible` and `BpRealization`
- Modular trace-graph extraction (`ThinTrace`) from any `PairedPathSystem` under `GirthGe Γ L` (`3 ≤ L`)
- `extract_blueprint`: produces a valid `PatternBlueprint K0 (Nat.ceil C) I L` and a `BpRealization`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section RealizationDef

variable {K0 C_nat I L : ℕ}

/-- Label read at facet `ξ` under edge labeling `ℓ` of `bp`. -/
def PatternBlueprint.facetLabel {S : Type} (bp : PatternBlueprint K0 C_nat I L)
    (ℓ : BpEdge bp → SignedLetter S) (ξ : BpFacet bp) : SignedLetter S :=
  if bp.facetDir ξ then ℓ (bp.facetEdge ξ) else invLetter (ℓ (bp.facetEdge ξ))

/-- Admissible edge labeling of a `PatternBlueprint` (non-backtracking along chains and
    inverse-matching on all paired facets). -/
structure PatternBlueprint.IsAdmissible {S : Type} (bp : PatternBlueprint K0 C_nat I L)
    (ℓ : BpEdge bp → SignedLetter S) : Prop where
  nonbacktrack : ∀ (ci : Fin bp.numChains) (pos : ℕ) (h : pos + 1 < bp.chainLen ci),
    ℓ ⟨ci, ⟨pos + 1, h⟩⟩ ≠ invLetter (ℓ ⟨ci, ⟨pos, Nat.lt_of_succ_lt h⟩⟩)
  pair_match : ∀ (j : Fin bp.m) (t : ℕ) (_ht : t < (bp.pairs j).len)
      (h1 : (bp.pairs j).a1 + t < bp.pathLen (bp.pairs j).p1)
      (h2 : (bp.pairs j).a2 + ((bp.pairs j).len - 1 - t) < bp.pathLen (bp.pairs j).p2),
    bp.facetLabel ℓ ⟨(bp.pairs j).p2, ⟨(bp.pairs j).a2 + ((bp.pairs j).len - 1 - t), h2⟩⟩ =
      invLetter (bp.facetLabel ℓ ⟨(bp.pairs j).p1, ⟨(bp.pairs j).a1 + t, h1⟩⟩)

/-- A realization of `bp` in `configGraph D r Φ`: vertex-injective map with admissible
    induced edge labeling respecting parts and root. -/
structure BpRealization (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (bp : PatternBlueprint K0 C_nat I L) where
  ψ : BpVertex bp → D.VA r ⊕ D.VB r
  ψ_inj : Function.Injective ψ
  ℓ : BpEdge bp → SignedLetter D.S
  ℓ_adm : bp.IsAdmissible ℓ
  part_ok : ∀ v : BpVertex bp, (ψ v).isRight = bp.vertexPart v
  root_ok : bp.hasRoot = true → ψ (Sum.inl bp.rootEnd) = Sum.inr (D.xB r)
  edge_ok : ∀ e : BpEdge bp,
    (configGraph D r Φ).step (ψ (bp.edgeSrc e)) (ℓ e) = some (ψ (bp.edgeDst e))

end RealizationDef

section Helpers

lemma configGraph_edge_isRight (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (e : OrientedEdge (configGraph D r Φ)) :
    e.src.isRight = e.dst.isRight := by
  have hstep : (configGraph D r Φ).follow e.src [e.letter] = some e.dst := by
    simp [LabeledGraph.follow, e.hstep]
  cases hs : e.src with
  | inl x =>
    rw [hs] at hstep
    obtain ⟨x', hx'⟩ := configGraph_follow_inl D r Φ x [e.letter] e.dst hstep
    rw [hx']; rfl
  | inr y =>
    rw [hs] at hstep
    obtain ⟨y', hy'⟩ := configGraph_follow_inr D r Φ y [e.letter] e.dst hstep
    rw [hy']; rfl

lemma getElem_eq_of_take_eq {α : Type} {p tr : List α} (htake : p.take tr.length = tr)
    {i : ℕ} (hi : i < tr.length) (hip : i < p.length) :
    p[i]'hip = tr[i]'hi := by
  have h := congrArg (fun l => l[i]?) htake
  rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hi,
    Option.some.injEq] at h
  exact h

/-- Spaced subset bound: a set of indices in `[0, n)` pairwise at distance `≥ L`
    has cardinality at most `n / L + 1`. -/
lemma card_spaced_le (n L : ℕ) (hL : 0 < L) (S : Finset ℕ)
    (hbound : ∀ x ∈ S, x < n)
    (hspaced : ∀ x ∈ S, ∀ y ∈ S, x < y → L ≤ y - x) :
    S.card ≤ n / L + 1 := by
  have hinj : Set.InjOn (fun x => x / L) (S : Set ℕ) := by
    intro x hx y hy hdiv
    dsimp only at hdiv
    rw [Finset.mem_coe] at hx hy
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hgap := hspaced x hx y hy hlt
      have h1 : x / L * L + L ≤ y := by have := Nat.div_mul_le_self x L; omega
      have h2 : (x / L + 1) * L ≤ y := by linarith
      have h3 : x / L + 1 ≤ y / L := (Nat.le_div_iff_mul_le hL).mpr h2
      omega
    · have hgap := hspaced y hy x hx hgt
      have h1 : y / L * L + L ≤ x := by have := Nat.div_mul_le_self y L; omega
      have h2 : (y / L + 1) * L ≤ x := by linarith
      have h3 : y / L + 1 ≤ x / L := (Nat.le_div_iff_mul_le hL).mpr h2
      omega
  have hmaps : S.image (fun x => x / L) ⊆ Finset.range (n / L + 1) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    have hxlt := hbound x hx
    have hdiv := Nat.div_le_div_right (c := L) (Nat.le_of_lt hxlt)
    exact Finset.mem_range.mpr (by omega)
  calc S.card
      = (S.image (fun x => x / L)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (n / L + 1)).card := Finset.card_le_card hmaps
    _ = n / L + 1 := Finset.card_range _

/-- Recursive decomposition of an immersed path between vertices of `Vcut` into `trailTo` segments. -/
noncomputable def splitIntoTrails {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {Γ : LabeledGraph S V} (E : Finset (OrientedEdge Γ)) (Vcut : Finset V) :
    ℕ → List (OrientedEdge Γ) → List (OrientedEdge Γ)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, e :: tl =>
    let tr := trailTo E Vcut e
    e :: splitIntoTrails E Vcut fuel ((e :: tl).drop tr.length)

lemma splitIntoTrails_spec {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {Γ : LabeledGraph S V} (E : Finset (OrientedEdge Γ)) (Vcut : Finset V)
    (hrev : ∀ f ∈ E, f.rev ∈ E)
    (hdeg2 : ∀ u ∈ subVerts E, u ∉ Vcut → subDeg E u = 2) :
    ∀ (fuel : ℕ) (p : List (OrientedEdge Γ)),
      p.length ≤ fuel →
      (p = [] ∨
        (IsImmersedPath Γ p ∧
         (∀ f ∈ p, f ∈ E) ∧
         (∀ h : 0 < p.length, (p[0]'h).src ∈ Vcut) ∧
         (∀ h : 0 < p.length, (p[p.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).dst ∈ Vcut))) →
      let ds := splitIntoTrails E Vcut fuel p
      ds.flatMap (trailTo E Vcut) = p ∧
      (∀ d ∈ ds, d ∈ E ∧ d.src ∈ Vcut) ∧
      (∀ (i : ℕ) (hi : i + 1 < ds.length),
        (ds[i + 1]'hi).src = (trailEndRev E Vcut (ds[i]'(Nat.lt_of_succ_lt hi))).src ∧
        ds[i + 1]'hi ≠ trailEndRev E Vcut (ds[i]'(Nat.lt_of_succ_lt hi))) ∧
      (∀ (h1 : 0 < ds.length) (h2 : 0 < p.length),
        ds[0]'h1 = p[0]'h2 ∧
        trailEndRev E Vcut (ds[ds.length - 1]'(Nat.sub_lt h1 Nat.zero_lt_one)) =
          (p[p.length - 1]'(Nat.sub_lt h2 Nat.zero_lt_one)).rev)
  | 0, p, hlen, _ => by
      have hp : p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hp
      refine ⟨rfl, fun _ h => by simp [splitIntoTrails] at h,
        fun i hi => by simp [splitIntoTrails] at hi, fun h1 _ => by simp [splitIntoTrails] at h1⟩
  | fuel + 1, [], _, _ =>
      ⟨rfl, fun _ h => by simp [splitIntoTrails] at h,
       fun i hi => by simp [splitIntoTrails] at hi, fun h1 _ => by simp [splitIntoTrails] at h1⟩
  | fuel + 1, e :: tl, hlen, hcase => by
      have hp_ok := hcase.resolve_left (List.cons_ne_nil e tl)
      rcases hp_ok with ⟨hp_imm, hp_mem, hp_start, hp_end⟩
      have hsplit := trailTo_split_path E Vcut hrev hdeg2 hp_imm hp_mem hp_start hp_end
      have htr_pos : 0 < (trailTo E Vcut e).length := trailTo_length_pos E Vcut e
      have htr_le : (trailTo E Vcut e).length ≤ (e :: tl).length := hsplit.1
      have htake : (e :: tl).take (trailTo E Vcut e).length = trailTo E Vcut e := hsplit.2
      let rest := (e :: tl).drop (trailTo E Vcut e).length
      have hrest_len : rest.length = (e :: tl).length - (trailTo E Vcut e).length := List.length_drop
      have heE : e ∈ E := hp_mem e List.mem_cons_self
      have hes : e.src ∈ Vcut := hp_start (Nat.zero_lt_succ _)
      have htr_spec := trailTo_spec E Vcut hrev hdeg2 heE hes
      have hrest_case : rest = [] ∨
          (IsImmersedPath Γ rest ∧
           (∀ f ∈ rest, f ∈ E) ∧
           (∀ h : 0 < rest.length, (rest[0]'h).src ∈ Vcut) ∧
           (∀ h : 0 < rest.length, (rest[rest.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).dst ∈ Vcut)) := by
        by_cases hr : rest = []
        · exact Or.inl hr
        · right
          have hr_pos : 0 < rest.length := List.length_pos_iff.mpr hr
          have hr_get : ∀ (i : ℕ) (hi : i < rest.length),
              rest[i]'hi = (e :: tl)[(trailTo E Vcut e).length + i]'(by omega) := by
            intro i hi; simp [rest]
          refine ⟨⟨⟨hr, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
          · intro i hi
            rw [hr_get (i + 1) hi, hr_get i (Nat.lt_of_succ_lt hi),
              getElem_congr_idx (show (trailTo E Vcut e).length + (i + 1) =
                ((trailTo E Vcut e).length + i) + 1 by omega) (by omega)]
            exact hp_imm.1.2 ((trailTo E Vcut e).length + i) (by omega)
          · intro i hi
            rw [hr_get (i + 1) hi, hr_get i (Nat.lt_of_succ_lt hi),
              getElem_congr_idx (show (trailTo E Vcut e).length + (i + 1) =
                ((trailTo E Vcut e).length + i) + 1 by omega) (by omega)]
            exact hp_imm.2 ((trailTo E Vcut e).length + i) (by omega)
          · intro f hf; exact hp_mem f (List.mem_of_mem_drop hf)
          · intro h0
            rw [hr_get 0 h0]
            have hst := hp_imm.1.2 ((trailTo E Vcut e).length - 1) (by omega)
            rw [getElem_congr_idx (show (trailTo E Vcut e).length + 0 = (trailTo E Vcut e).length - 1 + 1
              by omega) (by omega), hst]
            rw [getElem_eq_of_take_eq htake (Nat.sub_lt htr_pos Nat.zero_lt_one) (by omega)]
            exact htr_spec.2.2.2.2 htr_pos
          · intro h0
            rw [hr_get (rest.length - 1) (Nat.sub_lt h0 Nat.zero_lt_one),
              getElem_congr_idx (show (trailTo E Vcut e).length + (rest.length - 1) = (e :: tl).length - 1
                by omega) (by omega)]
            exact hp_end (Nat.zero_lt_succ _)
      have ih := splitIntoTrails_spec E Vcut hrev hdeg2 fuel rest (by omega) hrest_case
      rcases ih with ⟨ih_flat, ih_mem, ih_step, ih_ends⟩
      have hds_eq : splitIntoTrails E Vcut (fuel + 1) (e :: tl) = e :: splitIntoTrails E Vcut fuel rest := rfl
      rw [hds_eq]
      have hrest_pos_of_ds : 0 < (splitIntoTrails E Vcut fuel rest).length → 0 < rest.length := by
        intro hdsr_pos
        by_contra h0
        have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hlen0 : ((splitIntoTrails E Vcut fuel rest).flatMap (trailTo E Vcut)).length = 0 := by
          rw [ih_flat, hnil]; rfl
        rw [List.length_flatMap] at hlen0
        let hd0 := (splitIntoTrails E Vcut fuel rest)[0]'hdsr_pos
        have hpos0 := trailTo_length_pos E Vcut hd0
        have hle_sum : (trailTo E Vcut hd0).length ≤
            ((splitIntoTrails E Vcut fuel rest).map (fun x => (trailTo E Vcut x).length)).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hdsr_pos))
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.flatMap_cons, ih_flat, ← htake, List.take_append_drop]
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hdtl
        · exact ⟨heE, hes⟩
        · exact ih_mem d hdtl
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hdsr_pos : 0 < (splitIntoTrails E Vcut fuel rest).length := by
            simp only [List.length_cons] at hi; omega
          have hr_pos := hrest_pos_of_ds hdsr_pos
          have hfirst := (ih_ends hdsr_pos hr_pos).1
          rw [hfirst]
          have hr0 : rest[0]'hr_pos = (e :: tl)[(trailTo E Vcut e).length]'(by omega) := by simp [rest]
          rw [hr0]
          have hst := hp_imm.1.2 ((trailTo E Vcut e).length - 1) (by omega)
          have himm := hp_imm.2 ((trailTo E Vcut e).length - 1) (by omega)
          rw [getElem_congr_idx (show (trailTo E Vcut e).length - 1 + 1 = (trailTo E Vcut e).length
            by omega) (by omega)] at hst himm
          rw [getElem_eq_of_take_eq htake (Nat.sub_lt htr_pos Nat.zero_lt_one) (by omega)] at hst himm
          refine ⟨hst, ?_⟩
          intro heq
          apply himm
          exact congrArg OrientedEdge.letter heq
        | succ j =>
          exact ih_step j (by simp only [List.length_cons] at hi; omega)
      · intro h1 h2
        refine ⟨rfl, ?_⟩
        by_cases hnil : splitIntoTrails E Vcut fuel rest = []
        · have hrest_nil : rest = [] := by rw [← ih_flat, hnil]; rfl
          have hlen_eq : (trailTo E Vcut e).length = (e :: tl).length := by
            have : rest.length = 0 := by rw [hrest_nil]; rfl
            omega
          simp only [hnil, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self,
            List.getElem_cons_zero]
          unfold trailEndRev
          have hpeq : (e :: tl)[(e :: tl).length - 1]'(Nat.sub_lt h2 Nat.zero_lt_one) =
              (trailTo E Vcut e)[(trailTo E Vcut e).length - 1]'(Nat.sub_lt htr_pos Nat.zero_lt_one) := by
            rw [getElem_congr_idx (show (e :: tl).length - 1 = (trailTo E Vcut e).length - 1 by omega)
              (Nat.sub_lt h2 Nat.zero_lt_one)]
            exact getElem_eq_of_take_eq htake (Nat.sub_lt htr_pos Nat.zero_lt_one) (by omega)
          exact (congrArg OrientedEdge.rev hpeq).symm
        · have hdsr_pos : 0 < (splitIntoTrails E Vcut fuel rest).length := List.length_pos_iff.mpr hnil
          have hr_pos := hrest_pos_of_ds hdsr_pos
          have hlast_ds :
              (e :: splitIntoTrails E Vcut fuel rest)[(e :: splitIntoTrails E Vcut fuel rest).length - 1]'
                (Nat.sub_lt h1 Nat.zero_lt_one) =
              (splitIntoTrails E Vcut fuel rest)[(splitIntoTrails E Vcut fuel rest).length - 1]'
                (Nat.sub_lt hdsr_pos Nat.zero_lt_one) := by
            rw [getElem_congr_idx (show (e :: splitIntoTrails E Vcut fuel rest).length - 1 =
                ((splitIntoTrails E Vcut fuel rest).length - 1) + 1 by simp only [List.length_cons]; omega)
              (Nat.sub_lt h1 Nat.zero_lt_one)]
            rfl
          rw [hlast_ds, (ih_ends hdsr_pos hr_pos).2]
          have hrl : rest[rest.length - 1]'(Nat.sub_lt hr_pos Nat.zero_lt_one) =
              (e :: tl)[(e :: tl).length - 1]'(Nat.sub_lt h2 Nat.zero_lt_one) := by
            have hdlen : ((e :: tl).drop (trailTo E Vcut e).length).length =
                (e :: tl).length - (trailTo E Vcut e).length := List.length_drop
            simp only [rest, List.getElem_drop]
            exact getElem_congr_idx (by omega) (by omega)
          rw [hrl]

lemma count_filter_eq_card_fin {α : Type} [DecidableEq α] (l : List α) (a0 : α) :
    (Finset.univ.filter (fun j : Fin l.length => l[j.1]'j.2 = a0)).card =
      (l.filter (fun t => decide (t = a0))).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.filter_cons]
    by_cases ha : a = a0
    · subst ha
      simp only [decide_true, ↓reduceIte, List.length_cons, ← ih]
      let eE : { j : Fin (a :: tl).length // (a :: tl)[j.1]'j.2 = a } ≃
          Option { j : Fin tl.length // tl[j.1]'j.2 = a } :=
        { toFun := fun ⟨⟨i, hi⟩, h⟩ => match i, hi, h with
            | 0, _, _ => none
            | i + 1, hi, h => some ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, h⟩
          invFun := fun
            | none => ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
            | some ⟨⟨i, hi⟩, h⟩ => ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, h⟩
          left_inv := by rintro ⟨⟨i, hi⟩, h⟩; cases i <;> rfl
          right_inv := by rintro (rfl | ⟨⟨i, hi⟩, h⟩) <;> rfl }
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact (Fintype.card_congr eE).trans Fintype.card_option
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, ← ih]
      let eE : { j : Fin (a :: tl).length // (a :: tl)[j.1]'j.2 = a0 } ≃
          { j : Fin tl.length // tl[j.1]'j.2 = a0 } :=
        { toFun := fun ⟨⟨i, hi⟩, h⟩ => match i, hi, h with
            | 0, _, h => absurd h ha
            | i + 1, hi, h => ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, h⟩
          invFun := fun ⟨⟨i, hi⟩, h⟩ => ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, h⟩
          left_inv := by rintro ⟨⟨i, hi⟩, h⟩; cases i; exact absurd h ha; rfl
          right_inv := by rintro ⟨⟨i, hi⟩, h⟩; rfl }
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr eE

lemma sum_filter_fst_length {m : ℕ} (l : List (Fin m × Bool)) :
    ∑ ci : Fin m, (l.filter (fun t => decide (t.1 = ci))).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.filter_cons]
    have h1 : ∑ ci : Fin m,
        (if decide (a.1 = ci) = true then a :: tl.filter (fun t => decide (t.1 = ci))
         else tl.filter (fun t => decide (t.1 = ci))).length =
        ∑ ci : Fin m, ((tl.filter (fun t => decide (t.1 = ci))).length + if a.1 = ci then 1 else 0) := by
      refine Finset.sum_congr rfl (fun ci _ => ?_)
      by_cases h : a.1 = ci <;> simp [h]
    rw [h1, Finset.sum_add_distrib, ih]
    simp

end Helpers

section ThinContext

/-- Bundled trace-graph data extracted from a `PairedPathSystem`, keeping every downstream
    lemma small, fast, and within default heartbeats. -/
structure ThinCtx (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (K0 I L : ℕ) (C ε : ℝ) where
  hK0 : 1 ≤ K0
  hC : 1 ≤ C
  hL : 3 ≤ L
  hG : GirthGe (configGraph D r Φ) L
  P : PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I ε L
  hk_pos : 0 < P.k
  hpath_imm : ∀ f : Fin P.k, IsImmersedPath (configGraph D r Φ) (P.paths f)
  E : Finset (OrientedEdge (configGraph D r Φ))
  hE_def : E = Finset.univ.biUnion
    (fun f : Fin P.k => (P.paths f).toFinset ∪ (revPath (P.paths f)).toFinset)
  hE_rev : ∀ e ∈ E, e.rev ∈ E
  hE_card : E.card ≤ 2 * Nat.ceil C * L
  V_end : Finset (D.VA r ⊕ D.VB r)
  hV_end_sub : V_end ⊆ subVerts E
  hdeg2_out : ∀ u ∈ subVerts E, u ∉ V_end → subDeg E u = 2
  hstart_mem : ∀ f : Fin P.k, ((P.paths f)[0]'(List.length_pos_iff.mpr (hpath_imm f).1.1)).src ∈ V_end
  hend_mem : ∀ f : Fin P.k,
    ((P.paths f)[(P.paths f).length - 1]'
      (Nat.sub_lt (List.length_pos_iff.mpr (hpath_imm f).1.1) Nat.zero_lt_one)).dst ∈ V_end
  hdeg_sum_le : ∑ u ∈ V_end, subDeg E u ≤ s0Const K0 (Nat.ceil C)

variable {D : TwoPartDesign} {r K0 I L : ℕ} {Φ : ConfigSpace D r} {C ε : ℝ}

lemma ThinCtx.pathPos (T : ThinCtx D r Φ K0 I L C ε) (f : Fin T.P.k) :
    0 < (T.P.paths f).length :=
  List.length_pos_iff.mpr (T.hpath_imm f).1.1

lemma ThinCtx.path_mem_E (T : ThinCtx D r Φ K0 I L C ε) (f : Fin T.P.k)
    (e : OrientedEdge (configGraph D r Φ)) (he : e ∈ T.P.paths f) : e ∈ T.E := by
  rw [T.hE_def]
  exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Finset.mem_union_left _ (List.mem_toFinset.mpr he)⟩

/-- Stage 1: Construct `ThinCtx` from a `PairedPathSystem`. -/
noncomputable def buildThinCtx (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    {K0 I L : ℕ} {C ε : ℝ}
    (hK0 : 1 ≤ K0) (hC : 1 ≤ C) (hL : 3 ≤ L)
    (hG : GirthGe (configGraph D r Φ) L)
    (P : PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I ε L) :
    ThinCtx D r Φ K0 I L C ε := by
  let Γ := configGraph D r Φ
  let C_nat : ℕ := Nat.ceil C
  have hC_le_nat : C ≤ (C_nat : ℝ) := Nat.le_ceil C
  have hC_nat_pos : 1 ≤ C_nat := by
    have : (1 : ℝ) ≤ (C_nat : ℝ) := le_trans hC hC_le_nat
    exact_mod_cast this
  have hpath_imm : ∀ f : Fin P.k, IsImmersedPath Γ (P.paths f) := by
    intro f
    by_cases hr : P.hasRoot = true ∧ f.1 = 0
    · obtain ⟨hk0, himm, _⟩ := P.root_spec hr.1
      have hfeq : f = ⟨0, hk0⟩ := Fin.ext hr.2
      exact hfeq ▸ himm
    · exact (P.closed_spec f (fun h => fun h0 => hr ⟨h, h0⟩)).1
  have hpath_pos : ∀ f : Fin P.k, 0 < (P.paths f).length :=
    fun f => List.length_pos_iff.mpr (hpath_imm f).1.1
  have hk_pos : 0 < P.k := by
    by_contra h0
    have hk0 : P.k = 0 := Nat.le_zero.mp (Nat.le_of_not_lt h0)
    have hsum0 : ∑ f : Fin P.k, (P.paths f).length = 0 := by
      have hempty : IsEmpty (Fin P.k) := ⟨fun f => by have := f.2; omega⟩
      exact Finset.sum_eq_zero (fun f _ => (hempty.false f).elim)
    have hL0 := P.total_len_ge
    omega
  let E : Finset (OrientedEdge Γ) :=
    Finset.univ.biUnion (fun f : Fin P.k => (P.paths f).toFinset ∪ (revPath (P.paths f)).toFinset)
  have hE_rev : ∀ e ∈ E, e.rev ∈ E := by
    intro e he
    simp only [E, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      List.mem_toFinset] at he ⊢
    rcases he with ⟨f, h1 | h2⟩
    · exact ⟨f, Or.inr (by simp only [revPath, List.mem_reverse, List.mem_map]; exact ⟨e, h1, rfl⟩)⟩
    · simp only [revPath, List.mem_reverse, List.mem_map] at h2
      rcases h2 with ⟨e', he', heq⟩
      have : e.rev = e' := by rw [← heq, OrientedEdge.rev_rev]
      exact ⟨f, Or.inl (this ▸ he')⟩
  have hpath_mem_E : ∀ (f : Fin P.k) (e : OrientedEdge Γ), e ∈ P.paths f → e ∈ E := fun f e he =>
    Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Finset.mem_union_left _ (List.mem_toFinset.mpr he)⟩
  have hE_card : E.card ≤ 2 * C_nat * L := by
    have h1 : E.card ≤ ∑ f : Fin P.k, ((P.paths f).toFinset ∪ (revPath (P.paths f)).toFinset).card :=
      Finset.card_biUnion_le
    have h2 : ∑ f : Fin P.k, ((P.paths f).toFinset ∪ (revPath (P.paths f)).toFinset).card ≤
        2 * ∑ f : Fin P.k, (P.paths f).length := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun f _ => ?_)
      have hu := Finset.card_union_le (P.paths f).toFinset (revPath (P.paths f)).toFinset
      have hc1 : (P.paths f).toFinset.card ≤ (P.paths f).length := List.toFinset_card_le _
      have hc2 : (revPath (P.paths f)).toFinset.card ≤ (P.paths f).length := by
        rw [← revPath_length (P.paths f)]; exact List.toFinset_card_le _
      omega
    have htot_le : ∑ f : Fin P.k, (P.paths f).length ≤ C_nat * L := by
      have hreal : ((∑ f : Fin P.k, (P.paths f).length : ℕ) : ℝ) ≤ (C_nat : ℝ) * (L : ℝ) :=
        le_trans P.total_len_le (mul_le_mul_of_nonneg_right hC_le_nat (Nat.cast_nonneg _))
      exact_mod_cast hreal
    calc E.card
        ≤ ∑ f : Fin P.k, ((P.paths f).toFinset ∪ (revPath (P.paths f)).toFinset).card := h1
      _ ≤ 2 * ∑ f : Fin P.k, (P.paths f).length := h2
      _ ≤ 2 * (C_nat * L) := Nat.mul_le_mul_left 2 htot_le
      _ = 2 * C_nat * L := (Nat.mul_assoc 2 C_nat L).symm
  have hmoore := moore_excess_bound hL hC_nat_pos hG E hE_rev hE_card
  let starts : Finset (D.VA r ⊕ D.VB r) :=
    Finset.univ.image (fun f : Fin P.k => ((P.paths f)[0]'(hpath_pos f)).src)
  let rootEndVerts : Finset (D.VA r ⊕ D.VB r) :=
    if P.hasRoot = true then
      { ((P.paths ⟨0, hk_pos⟩)[(P.paths ⟨0, hk_pos⟩).length - 1]'
          (Nat.sub_lt (hpath_pos ⟨0, hk_pos⟩) Nat.zero_lt_one)).dst }
    else ∅
  let rootBothEnds : Finset (D.VA r ⊕ D.VB r) :=
    if P.hasRoot = true then
      { ((P.paths ⟨0, hk_pos⟩)[0]'(hpath_pos ⟨0, hk_pos⟩)).src,
        ((P.paths ⟨0, hk_pos⟩)[(P.paths ⟨0, hk_pos⟩).length - 1]'
          (Nat.sub_lt (hpath_pos ⟨0, hk_pos⟩) Nat.zero_lt_one)).dst }
    else ∅
  let V_end : Finset (D.VA r ⊕ D.VB r) :=
    ((subVerts E).filter (fun u => subDeg E u ≠ 2)) ∪ starts ∪ rootEndVerts
  have hV_end_sub : V_end ⊆ subVerts E := by
    intro u hu
    simp only [V_end, Finset.mem_union, Finset.mem_filter, starts, Finset.mem_image,
      Finset.mem_univ, true_and] at hu
    rcases hu with (⟨huE, _⟩ | ⟨f, rfl⟩) | hre
    · exact huE
    · exact Finset.mem_image.mpr ⟨_, hpath_mem_E f _ (List.getElem_mem (hpath_pos f)), rfl⟩
    · dsimp only [rootEndVerts] at hre
      split_ifs at hre with hr
      · rw [Finset.mem_singleton] at hre; subst hre
        let eL := (P.paths ⟨0, hk_pos⟩)[(P.paths ⟨0, hk_pos⟩).length - 1]'
          (Nat.sub_lt (hpath_pos ⟨0, hk_pos⟩) Nat.zero_lt_one)
        exact Finset.mem_image.mpr ⟨eL.rev, hE_rev eL (hpath_mem_E ⟨0, hk_pos⟩ eL (List.getElem_mem _)), rfl⟩
      · simp at hre
  have hdeg2_out : ∀ u ∈ subVerts E, u ∉ V_end → subDeg E u = 2 := by
    intro u hu hnot
    by_contra hne
    exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hne⟩)))
  have hdeg1_sub : (subVerts E).filter (fun u => subDeg E u = 1) ⊆ rootBothEnds := by
    intro u hu
    have huE := (Finset.mem_filter.mp hu).1
    have hdeg1 := (Finset.mem_filter.mp hu).2
    by_contra hnot
    obtain ⟨e, heE, hesrc⟩ := Finset.mem_image.mp huE
    simp only [E, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      List.mem_toFinset] at heE
    have htwo : 2 ≤ subDeg E u := by
      rcases heE with ⟨f, h1 | h2⟩
      · obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem h1
        have hsrc_i : ((P.paths f)[i]'hi).src = u := hfi.symm ▸ hesrc
        by_cases hi0 : 0 < i
        · have hst := (hpath_imm f).1.2 (i - 1) (by omega)
          have himm := (hpath_imm f).2 (i - 1) (by omega)
          rw [getElem_congr_idx (show i - 1 + 1 = i by omega) (by omega)] at hst himm
          let e_prev := (P.paths f)[i - 1]'(by omega)
          have hne : e ≠ e_prev.rev := fun h => himm (by rw [hfi]; exact congrArg OrientedEdge.letter h)
          have hm1 : e ∈ subOut E u := Finset.mem_filter.mpr ⟨hpath_mem_E f e h1, hesrc⟩
          have hm2 : e_prev.rev ∈ subOut E u :=
            Finset.mem_filter.mpr ⟨hE_rev _ (hpath_mem_E f _ (List.getElem_mem _)),
              by change e_prev.dst = u; exact hst.symm.trans hsrc_i⟩
          have hpair : ({e, e_prev.rev} : Finset _) ⊆ subOut E u := by
            intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          exact le_trans (Finset.card_pair hne).symm.le (Finset.card_le_card hpair)
        · have hi_eq : i = 0 := by omega
          subst hi_eq
          have hnot_root0 : P.hasRoot = true → f.1 ≠ 0 := by
            intro hr hf0; apply hnot
            simp only [rootBothEnds, hr, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            left; have hfeq : f = ⟨0, hk_pos⟩ := Fin.ext hf0; subst hfeq; exact hsrc_i.symm
          have hcl := (P.closed_spec f hnot_root0).2 (hpath_pos f)
          let e_last := (P.paths f)[(P.paths f).length - 1]'(Nat.sub_lt (hpath_pos f) Nat.zero_lt_one)
          have hne : e ≠ e_last.rev := fun h => hcl.2 (by rw [hfi]; exact congrArg OrientedEdge.letter h)
          have hm1 : e ∈ subOut E u := Finset.mem_filter.mpr ⟨hpath_mem_E f e h1, hesrc⟩
          have hm2 : e_last.rev ∈ subOut E u :=
            Finset.mem_filter.mpr ⟨hE_rev _ (hpath_mem_E f _ (List.getElem_mem _)),
              by change e_last.dst = u; exact hcl.1.symm.trans hsrc_i⟩
          have hpair : ({e, e_last.rev} : Finset _) ⊆ subOut E u := by
            intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          exact le_trans (Finset.card_pair hne).symm.le (Finset.card_le_card hpair)
      · simp only [revPath, List.mem_reverse, List.mem_map] at h2
        rcases h2 with ⟨e0, he0, he0rev⟩
        obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem he0
        have hdst_i : ((P.paths f)[i]'hi).dst = u := by
          have : e0.dst = e.src := by rw [← he0rev]; rfl
          rw [hfi, this, hesrc]
        by_cases hilast : i + 1 < (P.paths f).length
        · have hst := (hpath_imm f).1.2 i hilast
          have himm := (hpath_imm f).2 i hilast
          let e_nxt := (P.paths f)[i + 1]'hilast
          have hne : e ≠ e_nxt := fun h => himm (by change e_nxt.letter = _; rw [← h, ← he0rev, ← hfi]; rfl)
          have hm1 : e ∈ subOut E u := Finset.mem_filter.mpr
            ⟨by rw [← he0rev]; exact hE_rev _ (hpath_mem_E f e0 he0), hesrc⟩
          have hm2 : e_nxt ∈ subOut E u :=
            Finset.mem_filter.mpr ⟨hpath_mem_E f _ (List.getElem_mem _), hst.trans hdst_i⟩
          have hpair : ({e, e_nxt} : Finset _) ⊆ subOut E u := by
            intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          exact le_trans (Finset.card_pair hne).symm.le (Finset.card_le_card hpair)
        · have hieq : i = (P.paths f).length - 1 := by omega
          have hnot_root0 : P.hasRoot = true → f.1 ≠ 0 := by
            intro hr hf0; apply hnot
            simp only [rootBothEnds, hr, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            right; have hfeq : f = ⟨0, hk_pos⟩ := Fin.ext hf0; subst hfeq
            rw [← hdst_i]
            exact congrArg OrientedEdge.dst (getElem_congr_idx hieq hi)
          have hcl := (P.closed_spec f hnot_root0).2 (hpath_pos f)
          let e_first := (P.paths f)[0]'(hpath_pos f)
          have hfi_last : (P.paths f)[(P.paths f).length - 1]'(Nat.sub_lt (hpath_pos f) Nat.zero_lt_one) = e0 := by
            rw [← hfi]; exact getElem_congr_idx hieq.symm (Nat.sub_lt (hpath_pos f) Nat.zero_lt_one)
          have hne : e ≠ e_first := fun h => hcl.2 (by change e_first.letter = _; rw [← h, ← he0rev, hfi_last]; rfl)
          have hm1 : e ∈ subOut E u := Finset.mem_filter.mpr
            ⟨by rw [← he0rev]; exact hE_rev _ (hpath_mem_E f e0 he0), hesrc⟩
          have hm2 : e_first ∈ subOut E u :=
            Finset.mem_filter.mpr ⟨hpath_mem_E f _ (List.getElem_mem _),
              by rw [hcl.1, hfi_last, ← hfi, hdst_i]⟩
          have hpair : ({e, e_first} : Finset _) ⊆ subOut E u := by
            intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          exact le_trans (Finset.card_pair hne).symm.le (Finset.card_le_card hpair)
    omega
  have hdeg_sum_le : ∑ u ∈ V_end, subDeg E u ≤ s0Const K0 C_nat := by
    let V1 := (subVerts E).filter (fun u => subDeg E u = 1)
    let V3 := (subVerts E).filter (fun u => 3 ≤ subDeg E u)
    let V2end := V_end.filter (fun u => subDeg E u = 2)
    have hV1_card : V1.card ≤ 2 := by
      refine le_trans (Finset.card_le_card hdeg1_sub) ?_
      dsimp only [rootBothEnds]; split_ifs
      · exact Finset.card_le_two
      · simp
    have hV2_card : V2end.card ≤ K0 + 1 := by
      have hsub : V2end ⊆ starts ∪ rootEndVerts := by
        intro u hu
        have huV := (Finset.mem_filter.mp hu).1
        have hd2 := (Finset.mem_filter.mp hu).2
        simp only [V_end, Finset.mem_union, Finset.mem_filter] at huV
        rcases huV with (⟨_, hne⟩ | hst) | hre
        · exact absurd hd2 hne
        · exact Finset.mem_union_left _ hst
        · exact Finset.mem_union_right _ hre
      have hu := Finset.card_union_le starts rootEndVerts
      have hst_le : starts.card ≤ P.k :=
        le_trans Finset.card_image_le (by simp)
      have hre_le : rootEndVerts.card ≤ 1 := by dsimp only [rootEndVerts]; split_ifs <;> simp
      have hk_le := P.hk_le
      have hle := Finset.card_le_card hsub
      omega
    have hV3_excess : ∑ u ∈ V3, ((subDeg E u : ℤ) - 2) ≤ 2 * (qBound C_nat : ℤ) + 2 := by
      have hall : ∑ u ∈ subVerts E, ((subDeg E u : ℤ) - 2) =
          (E.card : ℤ) - 2 * ((subVerts E).card : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have : (∑ u ∈ subVerts E, (subDeg E u : ℤ)) = (E.card : ℤ) := by exact_mod_cast sum_subDeg E
        omega
      have hpart : ∑ u ∈ subVerts E, ((subDeg E u : ℤ) - 2) =
          ∑ u ∈ V1, ((subDeg E u : ℤ) - 2) + ∑ u ∈ V3, ((subDeg E u : ℤ) - 2) := by
        rw [← Finset.sum_union]
        · symm
          refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
          intro u hu hnot
          have hpos := subDeg_pos_of_mem_subVerts E hu
          have hne1 : subDeg E u ≠ 1 := fun h1 => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h1⟩))
          have hlt3 : ¬ (3 ≤ subDeg E u) := fun h3 => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h3⟩))
          omega
        · rw [Finset.disjoint_left]; intro u h1 h3
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
      have hV1_sum : ∑ u ∈ V1, ((subDeg E u : ℤ) - 2) = -(V1.card : ℤ) := by
        have h1 : ∀ u ∈ V1, ((subDeg E u : ℤ) - 2) = -1 := fun u hu => by
          have := (Finset.mem_filter.mp hu).2; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
      omega
    have hV3_sum : ∑ u ∈ V3, subDeg E u ≤ 6 * qBound C_nat + 6 := by
      have h3 : (∑ u ∈ V3, (subDeg E u : ℤ)) ≤ 3 * ∑ u ∈ V3, ((subDeg E u : ℤ) - 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun u hu => ?_)
        have := (Finset.mem_filter.mp hu).2; omega
      have : (∑ u ∈ V3, (subDeg E u : ℤ)) = ((∑ u ∈ V3, subDeg E u : ℕ) : ℤ) := by push_cast; rfl
      omega
    have hVend_sub : V_end ⊆ V1 ∪ V2end ∪ V3 := by
      intro u hu
      have huE := hV_end_sub hu
      have hpos := subDeg_pos_of_mem_subVerts E huE
      by_cases h1 : subDeg E u = 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huE, h1⟩))
      · by_cases h2 : subDeg E u = 2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huE, by omega⟩)
    have hdisj12 : Disjoint V1 V2end := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj123 : Disjoint (V1 ∪ V2end) V3 := by
      rw [Finset.disjoint_left]; intro u h12 h3
      have := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have hsum_le : ∑ u ∈ V_end, subDeg E u ≤
        ∑ u ∈ V1, subDeg E u + ∑ u ∈ V2end, subDeg E u + ∑ u ∈ V3, subDeg E u := by
      calc ∑ u ∈ V_end, subDeg E u
          ≤ ∑ u ∈ (V1 ∪ V2end) ∪ V3, subDeg E u := Finset.sum_le_sum_of_subset hVend_sub
        _ = ∑ u ∈ V1 ∪ V2end, subDeg E u + ∑ u ∈ V3, subDeg E u := Finset.sum_union hdisj123
        _ = ∑ u ∈ V1, subDeg E u + ∑ u ∈ V2end, subDeg E u + ∑ u ∈ V3, subDeg E u := by
            rw [Finset.sum_union hdisj12]
    have hS1 : ∑ u ∈ V1, subDeg E u ≤ 2 := by
      have : ∑ u ∈ V1, subDeg E u = V1.card := by
        trans ∑ _u ∈ V1, 1; exact Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2); simp
      omega
    have hS2 : ∑ u ∈ V2end, subDeg E u ≤ 2 * K0 + 2 := by
      have : ∑ u ∈ V2end, subDeg E u = 2 * V2end.card := by
        trans ∑ _u ∈ V2end, 2; exact Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
        simp [mul_comm]
      omega
    unfold s0Const; omega
  exact
    { hK0 := hK0, hC := hC, hL := hL, hG := hG, P := P, hk_pos := hk_pos, hpath_imm := hpath_imm
      E := E, hE_def := rfl, hE_rev := hE_rev, hE_card := hE_card, V_end := V_end
      hV_end_sub := hV_end_sub, hdeg2_out := hdeg2_out
      hstart_mem := fun f => Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩))
      hend_mem := fun f => by
        by_cases hr : P.hasRoot = true ∧ f.1 = 0
        · refine Finset.mem_union_right _ ?_
          simp only [rootEndVerts, hr.1, ↓reduceIte, Finset.mem_singleton]
          have hfeq : f = ⟨0, hk_pos⟩ := Fin.ext hr.2
          subst hfeq; rfl
        · have hcl := (P.closed_spec f (fun h => fun h0 => hr ⟨h, h0⟩)).2 (hpath_pos f)
          rw [← hcl.1]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩))
      hdeg_sum_le := hdeg_sum_le }

end ThinContext

section ChainDecomp

variable {D : TwoPartDesign} {r K0 I L : ℕ} {Φ : ConfigSpace D r} {C ε : ℝ}

/-- Darts leaving `V_end` in `T.E`. -/
def ThinCtx.D_end (T : ThinCtx D r Φ K0 I L C ε) : Finset (OrientedEdge (configGraph D r Φ)) :=
  T.E.filter (fun e => e.src ∈ T.V_end)

lemma ThinCtx.D_end_card (T : ThinCtx D r Φ K0 I L C ε) :
    T.D_end.card = ∑ u ∈ T.V_end, subDeg T.E u := by
  unfold ThinCtx.D_end subDeg subOut
  rw [← Finset.card_biUnion]
  · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro ⟨he, hv⟩; exact ⟨e.src, hv, he, rfl⟩
    · rintro ⟨u, hu, he, rfl⟩; exact ⟨he, hu⟩
  · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro e h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)

lemma ThinCtx.V_end_pos (T : ThinCtx D r Φ K0 I L C ε) : 0 < T.V_end.card :=
  Finset.card_pos.mpr ⟨_, T.hstart_mem ⟨0, T.hk_pos⟩⟩

lemma ThinCtx.V_end_le (T : ThinCtx D r Φ K0 I L C ε) :
    T.V_end.card ≤ s0Const K0 (Nat.ceil C) := by
  have h1 : T.V_end.card ≤ ∑ u ∈ T.V_end, subDeg T.E u := by
    calc T.V_end.card = ∑ _u ∈ T.V_end, 1 := by simp
      _ ≤ ∑ u ∈ T.V_end, subDeg T.E u :=
          Finset.sum_le_sum (fun u hu => subDeg_pos_of_mem_subVerts T.E (T.hV_end_sub hu))
  exact le_trans h1 T.hdeg_sum_le

noncomputable def ThinCtx.revD (T : ThinCtx D r Φ K0 I L C ε)
    (d : { e // e ∈ T.D_end }) : { e // e ∈ T.D_end } :=
  have hrl := trailTo_rev_last T.E T.V_end T.hE_rev T.hdeg2_out
    (Finset.mem_filter.mp d.2).1 (Finset.mem_filter.mp d.2).2
  ⟨trailEndRev T.E T.V_end d.1, Finset.mem_filter.mpr ⟨hrl.1, hrl.2.1⟩⟩

lemma ThinCtx.revD_invol (T : ThinCtx D r Φ K0 I L C ε) (d : { e // e ∈ T.D_end }) :
    T.revD (T.revD d) = d :=
  Subtype.ext (trailEndRev_invol T.E T.V_end T.hE_rev T.hdeg2_out
    (Finset.mem_filter.mp d.2).1 (Finset.mem_filter.mp d.2).2)

lemma ThinCtx.revD_ne (T : ThinCtx D r Φ K0 I L C ε) (d : { e // e ∈ T.D_end }) :
    T.revD d ≠ d := fun h =>
  (trailTo_rev_last T.E T.V_end T.hE_rev T.hdeg2_out
    (Finset.mem_filter.mp d.2).1 (Finset.mem_filter.mp d.2).2).2.2.1 (congrArg Subtype.val h)

noncomputable def ThinCtx.eqD (T : ThinCtx D r Φ K0 I L C ε) :
    { e // e ∈ T.D_end } ≃ Fin T.D_end.card :=
  (Fintype.equivFin { e // e ∈ T.D_end }).trans (finCongr (Fintype.card_coe T.D_end))

noncomputable def ThinCtx.ChainDarts (T : ThinCtx D r Φ K0 I L C ε) :
    Finset { e // e ∈ T.D_end } :=
  Finset.univ.filter (fun d => (T.eqD d).1 < (T.eqD (T.revD d)).1)

lemma ThinCtx.ChainDarts_pos (T : ThinCtx D r Φ K0 I L C ε) : 0 < T.ChainDarts.card := by
  have hd0 : (T.P.paths ⟨0, T.hk_pos⟩)[0]'(T.pathPos ⟨0, T.hk_pos⟩) ∈ T.D_end :=
    Finset.mem_filter.mpr ⟨T.path_mem_E ⟨0, T.hk_pos⟩ _ (List.getElem_mem _),
      T.hstart_mem ⟨0, T.hk_pos⟩⟩
  let d0 : { e // e ∈ T.D_end } := ⟨_, hd0⟩
  have hne : (T.eqD d0).1 ≠ (T.eqD (T.revD d0)).1 :=
    fun h => (T.revD_ne d0).symm (T.eqD.injective (Fin.ext h))
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Finset.card_pos.mpr ⟨d0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
  · exact Finset.card_pos.mpr ⟨T.revD d0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [T.revD_invol] using hgt⟩⟩

lemma ThinCtx.ChainDarts_le (T : ThinCtx D r Φ K0 I L C ε) :
    T.ChainDarts.card ≤ s0Const K0 (Nat.ceil C) := by
  have h1 : T.ChainDarts.card ≤ Fintype.card { e // e ∈ T.D_end } := Finset.card_le_univ _
  rw [Fintype.card_coe, T.D_end_card] at h1
  exact le_trans h1 T.hdeg_sum_le

noncomputable def ThinCtx.eqV (T : ThinCtx D r Φ K0 I L C ε) :
    Fin T.V_end.card ≃ { u // u ∈ T.V_end } :=
  ((Fintype.equivFin { u // u ∈ T.V_end }).trans (finCongr (Fintype.card_coe T.V_end))).symm

noncomputable def ThinCtx.eqC (T : ThinCtx D r Φ K0 I L C ε) :
    Fin T.ChainDarts.card ≃ { d : { e // e ∈ T.D_end } // d ∈ T.ChainDarts } :=
  ((Fintype.equivFin { d : { e // e ∈ T.D_end } // d ∈ T.ChainDarts }).trans
    (finCongr (Fintype.card_coe T.ChainDarts))).symm

lemma ThinCtx.revD_mem_ChainDarts_of_not (T : ThinCtx D r Φ K0 I L C ε)
    {d : { e // e ∈ T.D_end }} (h : d ∉ T.ChainDarts) :
    T.revD d ∈ T.ChainDarts := by
  have hnot : ¬ ((T.eqD d).1 < (T.eqD (T.revD d)).1) := fun hlt =>
    h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hne : (T.eqD d).1 ≠ (T.eqD (T.revD d)).1 :=
    fun heq => (T.revD_ne d).symm (T.eqD.injective (Fin.ext heq))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [T.revD_invol]; omega⟩

lemma ThinCtx.revD_not_mem_ChainDarts (T : ThinCtx D r Φ K0 I L C ε)
    {d : { e // e ∈ T.D_end }} (h : d ∈ T.ChainDarts) :
    T.revD d ∉ T.ChainDarts := by
  intro hmem
  have h1 := (Finset.mem_filter.mp h).2
  have h2 := (Finset.mem_filter.mp hmem).2
  rw [T.revD_invol] at h2
  omega

noncomputable def ThinCtx.dartToChain (T : ThinCtx D r Φ K0 I L C ε)
    (d : { e // e ∈ T.D_end }) : Fin T.ChainDarts.card × Bool :=
  if h : d ∈ T.ChainDarts then
    (T.eqC.symm ⟨d, h⟩, true)
  else
    (T.eqC.symm ⟨T.revD d, T.revD_mem_ChainDarts_of_not h⟩, false)

noncomputable def ThinCtx.chainTrail (T : ThinCtx D r Φ K0 I L C ε)
    (ci : Fin T.ChainDarts.card) : List (OrientedEdge (configGraph D r Φ)) :=
  trailTo T.E T.V_end (T.eqC ci).1.1

noncomputable def ThinCtx.orientedTrail (T : ThinCtx D r Φ K0 I L C ε)
    (t : Fin T.ChainDarts.card × Bool) : List (OrientedEdge (configGraph D r Φ)) :=
  if t.2 then T.chainTrail t.1 else revPath (T.chainTrail t.1)

lemma ThinCtx.dartToChain_trail (T : ThinCtx D r Φ K0 I L C ε) (d : { e // e ∈ T.D_end }) :
    T.orientedTrail (T.dartToChain d) = trailTo T.E T.V_end d.1 := by
  unfold ThinCtx.dartToChain ThinCtx.orientedTrail ThinCtx.chainTrail
  by_cases h : d ∈ T.ChainDarts
  · simp [h]
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply]
    have hrl := trailTo_rev_last T.E T.V_end T.hE_rev T.hdeg2_out
      (Finset.mem_filter.mp d.2).1 (Finset.mem_filter.mp d.2).2
    change revPath (trailTo T.E T.V_end (trailEndRev T.E T.V_end d.1)) = trailTo T.E T.V_end d.1
    rw [hrl.2.2.2, revPath_revPath]

lemma ThinCtx.dartToChain_rev (T : ThinCtx D r Φ K0 I L C ε) (d : { e // e ∈ T.D_end }) :
    T.dartToChain (T.revD d) = ((T.dartToChain d).1, !(T.dartToChain d).2) := by
  unfold ThinCtx.dartToChain
  by_cases h : d ∈ T.ChainDarts
  · have hnot := T.revD_not_mem_ChainDarts h
    simp only [h, hnot, ↓reduceDIte, Bool.not_true]
    congr 1
    apply T.eqC.injective
    simp only [Equiv.apply_symm_apply]
    exact Subtype.ext (T.revD_invol d)
  · have hrev_in := T.revD_mem_ChainDarts_of_not h
    simp [h, hrev_in]

lemma ThinCtx.dartToChain_inj (T : ThinCtx D r Φ K0 I L C ε) :
    Function.Injective T.dartToChain := by
  intro d₁ d₂ h
  unfold ThinCtx.dartToChain at h
  by_cases h1 : d₁ ∈ T.ChainDarts <;> by_cases h2 : d₂ ∈ T.ChainDarts
  · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true] at h
    exact congrArg Subtype.val (T.eqC.symm.injective h)
  · simp [h1, h2] at h
  · simp [h1, h2] at h
  · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true] at h
    have hsub := congrArg Subtype.val (T.eqC.symm.injective h)
    have := congrArg T.revD hsub
    simpa [T.revD_invol] using this

lemma ThinCtx.chainLen_pos (T : ThinCtx D r Φ K0 I L C ε) (ci : Fin T.ChainDarts.card) :
    0 < (T.chainTrail ci).length :=
  trailTo_length_pos T.E T.V_end (T.eqC ci).1.1

lemma ThinCtx.chainLen_le (T : ThinCtx D r Φ K0 I L C ε) (ci : Fin T.ChainDarts.card) :
    (T.chainTrail ci).length ≤ Nat.ceil C * L := by
  have hdE := (Finset.mem_filter.mp (T.eqC ci).1.2).1
  have hds := (Finset.mem_filter.mp (T.eqC ci).1.2).2
  have hsp := trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out hdE hds
  have hrl := trailTo_rev_last T.E T.V_end T.hE_rev T.hdeg2_out hdE hds
  have hnd1 : (T.chainTrail ci).Nodup :=
    trail_nodup_of_int_not_cut T.E T.V_end T.hE_rev T.hdeg2_out hsp.1 hsp.2.1
      (fun h => by change (trailTo T.E T.V_end (T.eqC ci).1.1)[0].src ∈ T.V_end; rw [hsp.2.2.1 h]; exact hds)
      hsp.2.2.2.1
  have hnd2 : (revPath (T.chainTrail ci)).Nodup := by
    change (revPath (trailTo T.E T.V_end (T.eqC ci).1.1)).Nodup
    rw [← hrl.2.2.2]
    have hsp2 := trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out hrl.1 hrl.2.1
    exact trail_nodup_of_int_not_cut T.E T.V_end T.hE_rev T.hdeg2_out hsp2.1 hsp2.2.1
      (fun h => by rw [hsp2.2.2.1 h]; exact hrl.2.1) hsp2.2.2.2.1
  have hdisj : Disjoint (T.chainTrail ci).toFinset (revPath (T.chainTrail ci)).toFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [List.mem_toFinset] at he1 he2
    change e ∈ revPath (trailTo T.E T.V_end (T.eqC ci).1.1) at he2
    rw [← hrl.2.2.2] at he2
    exact hrl.2.2.1 (trailTo_eq_of_mem_inter T.E T.V_end T.hE_rev T.hdeg2_out hdE hrl.1 hds hrl.2.1 he1 he2).symm
  have hsub : (T.chainTrail ci).toFinset ∪ (revPath (T.chainTrail ci)).toFinset ⊆ T.E := by
    intro e he
    simp only [Finset.mem_union, List.mem_toFinset] at he
    rcases he with h1 | h2
    · exact hsp.2.1 e h1
    · simp only [revPath, List.mem_reverse, List.mem_map] at h2
      rcases h2 with ⟨e', he', rfl⟩
      exact T.hE_rev e' (hsp.2.1 e' he')
  have hc1 := List.toFinset_card_of_nodup hnd1
  have hc2 : (revPath (T.chainTrail ci)).toFinset.card = (T.chainTrail ci).length := by
    rw [List.toFinset_card_of_nodup hnd2, revPath_length]
  have hu := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_card hsub
  have hE := T.hE_card
  have h2le : 2 * (T.chainTrail ci).length ≤ 2 * (Nat.ceil C * L) := by
    calc 2 * (T.chainTrail ci).length
        = (T.chainTrail ci).toFinset.card + (revPath (T.chainTrail ci)).toFinset.card := by omega
      _ = ((T.chainTrail ci).toFinset ∪ (revPath (T.chainTrail ci)).toFinset).card := hu.symm
      _ ≤ T.E.card := hle
      _ ≤ 2 * Nat.ceil C * L := hE
      _ = 2 * (Nat.ceil C * L) := Nat.mul_assoc 2 (Nat.ceil C) L
  omega

noncomputable def ThinCtx.pathDarts (T : ThinCtx D r Φ K0 I L C ε) (f : Fin T.P.k) :
    List (OrientedEdge (configGraph D r Φ)) :=
  splitIntoTrails T.E T.V_end (T.P.paths f).length (T.P.paths f)

lemma ThinCtx.pathDarts_spec (T : ThinCtx D r Φ K0 I L C ε) (f : Fin T.P.k) :
    (T.pathDarts f).flatMap (trailTo T.E T.V_end) = T.P.paths f ∧
    (∀ d ∈ T.pathDarts f, d ∈ T.E ∧ d.src ∈ T.V_end) ∧
    (∀ (i : ℕ) (hi : i + 1 < (T.pathDarts f).length),
      ((T.pathDarts f)[i + 1]'hi).src = (trailEndRev T.E T.V_end ((T.pathDarts f)[i]'(Nat.lt_of_succ_lt hi))).src ∧
      (T.pathDarts f)[i + 1]'hi ≠ trailEndRev T.E T.V_end ((T.pathDarts f)[i]'(Nat.lt_of_succ_lt hi))) ∧
    (∀ (h1 : 0 < (T.pathDarts f).length) (h2 : 0 < (T.P.paths f).length),
      (T.pathDarts f)[0]'h1 = (T.P.paths f)[0]'h2 ∧
      trailEndRev T.E T.V_end ((T.pathDarts f)[(T.pathDarts f).length - 1]'(Nat.sub_lt h1 Nat.zero_lt_one)) =
        ((T.P.paths f)[(T.P.paths f).length - 1]'(Nat.sub_lt h2 Nat.zero_lt_one)).rev) :=
  splitIntoTrails_spec T.E T.V_end T.hE_rev T.hdeg2_out (T.P.paths f).length (T.P.paths f) le_rfl
    (Or.inr ⟨T.hpath_imm f, T.path_mem_E f, fun _ => T.hstart_mem f, fun _ => T.hend_mem f⟩)

noncomputable def ThinCtx.traversals (T : ThinCtx D r Φ K0 I L C ε) (f : Fin T.P.k) :
    List (Fin T.ChainDarts.card × Bool) :=
  (T.pathDarts f).attach.map (fun x =>
    T.dartToChain ⟨x.1, Finset.mem_filter.mpr ((T.pathDarts_spec f).2.1 x.1 x.2)⟩)

lemma ThinCtx.traversals_length (T : ThinCtx D r Φ K0 I L C ε) (f : Fin T.P.k) :
    (T.traversals f).length = (T.pathDarts f).length := by
  simp [ThinCtx.traversals]

lemma ThinCtx.traversals_get (T : ThinCtx D r Φ K0 I L C ε) (f : Fin T.P.k)
    (i : ℕ) (hi : i < (T.pathDarts f).length) :
    (T.traversals f)[i]'(by rw [T.traversals_length]; exact hi) =
      T.dartToChain ⟨(T.pathDarts f)[i]'hi,
        Finset.mem_filter.mpr ((T.pathDarts_spec f).2.1 _ (List.getElem_mem hi))⟩ := by
  simp [ThinCtx.traversals]

lemma ThinCtx.traversals_flatMap (T : ThinCtx D r Φ K0 I L C ε) (f : Fin T.P.k) :
    (T.traversals f).flatMap T.orientedTrail = T.P.paths f := by
  have h1 : (T.traversals f).flatMap T.orientedTrail = (T.pathDarts f).flatMap (trailTo T.E T.V_end) := by
    simp only [ThinCtx.traversals, List.flatMap_map]
    trans (T.pathDarts f).attach.flatMap (fun x => trailTo T.E T.V_end x.1)
    · refine List.flatMap_congr (fun x _ => ?_)
      exact T.dartToChain_trail ⟨x.1, Finset.mem_filter.mpr ((T.pathDarts_spec f).2.1 x.1 x.2)⟩
    · rw [← List.flatMap_map]
      simp
  rw [h1, (T.pathDarts_spec f).1]

lemma ThinCtx.pathLen_eq (T : ThinCtx D r Φ K0 I L C ε) (f : Fin T.P.k) :
    ((T.traversals f).map (fun t => (T.chainTrail t.1).length)).sum = (T.P.paths f).length := by
  rw [← T.traversals_flatMap f, List.length_flatMap]
  congr 1
  refine List.map_congr_left (fun t _ => ?_)
  unfold ThinCtx.orientedTrail
  cases t.2 <;> simp [revPath_length]

/-- Multiplicity upper bound `mult ci ≤ jMaxConst K0 (Nat.ceil C)`. -/
lemma ThinCtx.mult_le (T : ThinCtx D r Φ K0 I L C ε) (ci : Fin T.ChainDarts.card) :
    ∑ f : Fin T.P.k, ((T.traversals f).filter (fun t => decide (t.1 = ci))).length ≤
      jMaxConst K0 (Nat.ceil C) := by
  have hper_f : ∀ f : Fin T.P.k,
      ((T.traversals f).filter (fun t => decide (t.1 = ci))).length ≤
        2 * ((T.P.paths f).length / L + 1) := by
    intro f
    have hsplit : ((T.traversals f).filter (fun t => decide (t.1 = ci))).length =
        ((T.traversals f).filter (fun t => decide (t = (ci, true)))).length +
        ((T.traversals f).filter (fun t => decide (t = (ci, false)))).length := by
      induction (T.traversals f) with
      | nil => simp
      | cons a tl ih =>
        rcases a with ⟨ac, ab⟩
        cases ab <;> by_cases hac : ac = ci <;> simp [hac, ih] <;> omega
    rw [hsplit]
    have hdir : ∀ b : Bool,
        ((T.traversals f).filter (fun t => decide (t = (ci, b)))).length ≤
          (T.P.paths f).length / L + 1 := by
      intro b
      rw [← count_filter_eq_card_fin (T.traversals f) (ci, b)]
      let idxs := Finset.univ.filter (fun j : Fin (T.traversals f).length => (T.traversals f)[j.1]'j.2 = (ci, b))
      let posOf : Fin (T.traversals f).length → ℕ := fun j =>
        (((T.traversals f).take j.1).map (fun t => (T.chainTrail t.1).length)).sum +
          if b then 0 else (T.chainTrail ci).length - 1
      let edgeTarget := if b then (T.eqC ci).1.1 else (T.eqC ci).1.1.rev
      have hpos_spec : ∀ j ∈ idxs, ∃ hlt : posOf j < (T.P.paths f).length,
          (T.P.paths f)[posOf j]'hlt = edgeTarget := by
        intro j hj
        have hcb : (T.traversals f)[j.1]'j.2 = (ci, b) := (Finset.mem_filter.mp hj).2
        have hlen_pos := T.chainLen_pos ci
        have hoff : (if b then 0 else (T.chainTrail ci).length - 1) <
            (T.chainTrail ((T.traversals f)[j.1]'j.2).1).length := by
          rw [hcb]; dsimp only; cases b <;> simp <;> omega
        have hlt : posOf j < (T.P.paths f).length := by
          rw [← T.pathLen_eq f]
          exact sum_take_add_lt (fun t => (T.chainTrail t.1).length) (T.traversals f) j ⟨_, hoff⟩
        refine ⟨hlt, ?_⟩
        have hsplit_l : T.traversals f =
            (T.traversals f).take j.1 ++ (ci, b) :: (T.traversals f).drop (j.1 + 1) := by
          rw [← hcb, ← List.drop_eq_getElem_cons j.2, List.take_append_drop]
        have hpre_len : (((T.traversals f).take j.1).flatMap T.orientedTrail).length =
            (((T.traversals f).take j.1).map (fun t => (T.chainTrail t.1).length)).sum := by
          rw [List.length_flatMap]; congr 1
          refine List.map_congr_left (fun t _ => ?_)
          unfold ThinCtx.orientedTrail; cases t.2 <;> simp [revPath_length]
        have hflat_eq : T.P.paths f =
            ((T.traversals f).take j.1).flatMap T.orientedTrail ++
            T.orientedTrail (ci, b) ++
            ((T.traversals f).drop (j.1 + 1)).flatMap T.orientedTrail := by
          rw [← T.traversals_flatMap f]
          conv_lhs => rw [hsplit_l]
          rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
        have hget : ∀ (l : List (OrientedEdge (configGraph D r Φ))) (hl : l =
            ((T.traversals f).take j.1).flatMap T.orientedTrail ++
            T.orientedTrail (ci, b) ++
            ((T.traversals f).drop (j.1 + 1)).flatMap T.orientedTrail)
            (hp : posOf j < l.length), l[posOf j]'hp = edgeTarget := by
          intro l hl hp; subst hl
          have ho_len : (T.orientedTrail (ci, b)).length = (T.chainTrail ci).length := by
            unfold ThinCtx.orientedTrail; cases b <;> simp [revPath_length]
          have h1 : posOf j < (((T.traversals f).take j.1).flatMap T.orientedTrail ++ T.orientedTrail (ci, b)).length := by
            rw [List.length_append, hpre_len, ho_len]; dsimp only [posOf]; cases b <;> simp <;> omega
          rw [List.getElem_append_left h1, List.getElem_append_right (by rw [hpre_len]; dsimp only [posOf]; omega)]
          have hsub : posOf j - (((T.traversals f).take j.1).flatMap T.orientedTrail).length =
              if b then 0 else (T.chainTrail ci).length - 1 := by rw [hpre_len]; dsimp only [posOf]; omega
          rw [getElem_congr_idx hsub (by rw [ho_len, hsub]; cases b <;> simp <;> omega)]
          have hd0_sp := trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out
            (Finset.mem_filter.mp (T.eqC ci).1.2).1 (Finset.mem_filter.mp (T.eqC ci).1.2).2
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, ThinCtx.orientedTrail, edgeTarget]
            rw [revPath_getElem]
            rw [getElem_congr_idx (show (T.chainTrail ci).length - 1 - ((T.chainTrail ci).length - 1) = 0 by omega)
              (by omega)]
            exact congrArg OrientedEdge.rev (hd0_sp.2.2.1 hlen_pos)
          · simp only [↓reduceIte, ThinCtx.orientedTrail, edgeTarget]
            exact hd0_sp.2.2.1 hlen_pos
        exact hget (T.P.paths f) hflat_eq hlt
      have hinj : Set.InjOn posOf (idxs : Set (Fin (T.traversals f).length)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe] at hj₁ hj₂
        by_contra hne
        have hmono : ∀ a b : Fin (T.traversals f).length, a.1 < b.1 →
            (((T.traversals f).take a.1).map (fun t => (T.chainTrail t.1).length)).sum +
              (T.chainTrail ((T.traversals f)[a.1]'a.2).1).length ≤
            (((T.traversals f).take b.1).map (fun t => (T.chainTrail t.1).length)).sum := by
          intro a b hab
          have h1 : (((T.traversals f).take (a.1 + 1)).map (fun t => (T.chainTrail t.1).length)).sum =
              (((T.traversals f).take a.1).map (fun t => (T.chainTrail t.1).length)).sum +
                (T.chainTrail ((T.traversals f)[a.1]'a.2).1).length := by
            rw [List.take_add_one, List.getElem?_eq_getElem a.2, Option.toList_some,
              List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          rw [← h1]
          have h2 : (T.traversals f).take b.1 =
              (T.traversals f).take (a.1 + 1) ++ ((T.traversals f).take b.1).drop (a.1 + 1) := by
            conv_lhs => rw [← List.take_append_drop (a.1 + 1) ((T.traversals f).take b.1)]
            rw [List.take_take, Nat.min_eq_left hab]
          rw [h2, List.map_append, List.sum_append]
          exact Nat.le_add_right _ _
        have hlp := T.chainLen_pos ci
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hm := hmono j₁ j₂ hlt
          rw [(Finset.mem_filter.mp hj₁).2] at hm
          dsimp only [posOf] at heq
          dsimp only at hm
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;> omega
        · have hm := hmono j₂ j₁ hgt
          rw [(Finset.mem_filter.mp hj₂).2] at hm
          dsimp only [posOf] at heq
          dsimp only at hm
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;> omega
      rw [← Finset.card_image_of_injOn hinj]
      refine card_spaced_le (T.P.paths f).length L (by have := T.hL; omega) (idxs.image posOf) ?_ ?_
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact (hpos_spec j hj).1
      · intro x hx y hy hxy
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hlt1, heq1⟩ := hpos_spec j₁ hj₁
        obtain ⟨hlt2, heq2⟩ := hpos_spec j₂ hj₂
        exact immersed_repeat_dist T.hG (T.hpath_imm f) hxy hlt2 (heq1.trans heq2.symm)
    have h1 := hdir true; have h2 := hdir false; omega
  have hdiv_sum : ∑ f : Fin T.P.k, (T.P.paths f).length / L ≤ (∑ f : Fin T.P.k, (T.P.paths f).length) / L := by
    refine (Nat.le_div_iff_mul_le (by have := T.hL; omega)).mpr ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun f _ => Nat.div_mul_le_self _ L)
  have htot_div : (∑ f : Fin T.P.k, (T.P.paths f).length) / L ≤ Nat.ceil C := by
    have hreal : ((∑ f : Fin T.P.k, (T.P.paths f).length : ℕ) : ℝ) ≤ (Nat.ceil C : ℝ) * (L : ℝ) :=
      le_trans T.P.total_len_le (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
    have hnat : ∑ f : Fin T.P.k, (T.P.paths f).length ≤ Nat.ceil C * L := by exact_mod_cast hreal
    exact Nat.div_le_of_le_mul (by linarith)
  calc ∑ f : Fin T.P.k, ((T.traversals f).filter (fun t => decide (t.1 = ci))).length
      ≤ ∑ f : Fin T.P.k, (2 * ((T.P.paths f).length / L + 1)) := Finset.sum_le_sum (fun f _ => hper_f f)
    _ = 2 * ((∑ f : Fin T.P.k, (T.P.paths f).length / L) + T.P.k) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
    _ ≤ 2 * (Nat.ceil C + K0) := by have := T.P.hk_le; omega
    _ = jMaxConst K0 (Nat.ceil C) := rfl

/-- Multiplicity lower bound `1 ≤ mult ci`. -/
lemma ThinCtx.mult_pos (T : ThinCtx D r Φ K0 I L C ε) (ci : Fin T.ChainDarts.card) :
    1 ≤ ∑ f : Fin T.P.k, ((T.traversals f).filter (fun t => decide (t.1 = ci))).length := by
  have hd0E : (T.eqC ci).1.1 ∈ T.E := (Finset.mem_filter.mp (T.eqC ci).1.2).1
  have hd0s : (T.eqC ci).1.1.src ∈ T.V_end := (Finset.mem_filter.mp (T.eqC ci).1.2).2
  have hhd_in : (T.eqC ci).1.1 ∈ trailTo T.E T.V_end (T.eqC ci).1.1 := by
    have h0 := (trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out hd0E hd0s).2.2.1 (T.chainLen_pos ci)
    have hmem0 : (trailTo T.E T.V_end (T.eqC ci).1.1)[0]'(T.chainLen_pos ci) ∈
        trailTo T.E T.V_end (T.eqC ci).1.1 := List.getElem_mem _
    exact Eq.mp (congrArg (· ∈ trailTo T.E T.V_end (T.eqC ci).1.1) h0) hmem0
  have hmemE := hd0E
  rw [T.hE_def] at hmemE
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    List.mem_toFinset] at hmemE
  rcases hmemE with ⟨f, hmem | hmem⟩
  · rw [← T.traversals_flatMap f, List.mem_flatMap] at hmem
    rcases hmem with ⟨t, ht_in, hd0_t⟩
    have hci_eq : t.1 = ci := by
      unfold ThinCtx.orientedTrail ThinCtx.chainTrail at hd0_t
      cases hb : t.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hd0_t
        have hrl := trailTo_rev_last T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC t.1).1.2).1 (Finset.mem_filter.mp (T.eqC t.1).1.2).2
        rw [← hrl.2.2.2] at hd0_t
        have heq := trailTo_eq_of_mem_inter T.E T.V_end T.hE_rev T.hdeg2_out
          hrl.1 hd0E hrl.2.1 hd0s hd0_t hhd_in
        have hsub : T.revD (T.eqC t.1).1 = (T.eqC ci).1 := Subtype.ext heq
        exact absurd (hsub ▸ (T.eqC ci).2) (T.revD_not_mem_ChainDarts (T.eqC t.1).2)
      · simp only [hb, ↓reduceIte] at hd0_t
        have heq := trailTo_eq_of_mem_inter T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC t.1).1.2).1 hd0E
          (Finset.mem_filter.mp (T.eqC t.1).1.2).2 hd0s hd0_t hhd_in
        exact T.eqC.injective (Subtype.ext (Subtype.ext heq))
    have hpos_f : 1 ≤ ((T.traversals f).filter (fun t => decide (t.1 = ci))).length :=
      List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨ht_in, by simp [hci_eq]⟩))
    exact le_trans hpos_f
      (Finset.single_le_sum (f := fun g : Fin T.P.k => ((T.traversals g).filter (fun t => decide (t.1 = ci))).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))
  · simp only [revPath, List.mem_reverse, List.mem_map] at hmem
    rcases hmem with ⟨e', he'_in, he'_rev⟩
    have hd0_rev_in : (T.eqC ci).1.1.rev ∈ T.P.paths f := by
      have : (T.eqC ci).1.1.rev = e' := by rw [← he'_rev, OrientedEdge.rev_rev]
      exact this ▸ he'_in
    rw [← T.traversals_flatMap f, List.mem_flatMap] at hd0_rev_in
    rcases hd0_rev_in with ⟨t, ht_in, hrev_t⟩
    have hrl_ci := trailTo_rev_last T.E T.V_end T.hE_rev T.hdeg2_out hd0E hd0s
    have hd0rev_in_tr : (T.eqC ci).1.1.rev ∈ trailTo T.E T.V_end (trailEndRev T.E T.V_end (T.eqC ci).1.1) := by
      rw [hrl_ci.2.2.2]
      simp only [revPath, List.mem_reverse, List.mem_map]
      exact ⟨_, hhd_in, rfl⟩
    have hci_eq : t.1 = ci := by
      unfold ThinCtx.orientedTrail ThinCtx.chainTrail at hrev_t
      cases hb : t.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrev_t
        have hrl := trailTo_rev_last T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC t.1).1.2).1 (Finset.mem_filter.mp (T.eqC t.1).1.2).2
        rw [← hrl.2.2.2] at hrev_t
        have heq := trailTo_eq_of_mem_inter T.E T.V_end T.hE_rev T.hdeg2_out
          hrl.1 hrl_ci.1 hrl.2.1 hrl_ci.2.1 hrev_t hd0rev_in_tr
        have hrev_eq : T.revD (T.eqC t.1).1 = T.revD (T.eqC ci).1 := Subtype.ext heq
        have heq' : (T.eqC t.1).1 = (T.eqC ci).1 := by
          have := congrArg T.revD hrev_eq; simpa [T.revD_invol] using this
        exact T.eqC.injective (Subtype.ext heq')
      · simp only [hb, ↓reduceIte] at hrev_t
        have heq := trailTo_eq_of_mem_inter T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC t.1).1.2).1 hrl_ci.1
          (Finset.mem_filter.mp (T.eqC t.1).1.2).2 hrl_ci.2.1 hrev_t hd0rev_in_tr
        have hsub : (T.eqC t.1).1 = T.revD (T.eqC ci).1 := Subtype.ext heq
        exact absurd (hsub ▸ (T.eqC t.1).2) (T.revD_not_mem_ChainDarts (T.eqC ci).2)
    have hpos_f : 1 ≤ ((T.traversals f).filter (fun t => decide (t.1 = ci))).length :=
      List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨ht_in, by simp [hci_eq]⟩))
    exact le_trans hpos_f
      (Finset.single_le_sum (f := fun g : Fin T.P.k => ((T.traversals g).filter (fun t => decide (t.1 = ci))).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))

lemma ThinCtx.trav_tot_le (T : ThinCtx D r Φ K0 I L C ε) :
    ∑ f : Fin T.P.k, (T.traversals f).length ≤ T0Const K0 (Nat.ceil C) := by
  have hsum_eq : ∑ f : Fin T.P.k, (T.traversals f).length =
      ∑ ci : Fin T.ChainDarts.card, ∑ f : Fin T.P.k, ((T.traversals f).filter (fun t => decide (t.1 = ci))).length := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun f _ => (sum_filter_fst_length (T.traversals f)).symm)
  rw [hsum_eq]
  calc ∑ ci : Fin T.ChainDarts.card, ∑ f : Fin T.P.k, ((T.traversals f).filter (fun t => decide (t.1 = ci))).length
      ≤ ∑ _ci : Fin T.ChainDarts.card, jMaxConst K0 (Nat.ceil C) :=
        Finset.sum_le_sum (fun ci _ => T.mult_le ci)
    _ = T.ChainDarts.card * jMaxConst K0 (Nat.ceil C) := by simp
    _ ≤ s0Const K0 (Nat.ceil C) * jMaxConst K0 (Nat.ceil C) := Nat.mul_le_mul_right _ T.ChainDarts_le
    _ = T0Const K0 (Nat.ceil C) := by unfold T0Const; ring

/-- Construct the `PatternBlueprint` from `ThinCtx`. -/
noncomputable def ThinCtx.toBlueprint (T : ThinCtx D r Φ K0 I L C ε) :
    PatternBlueprint K0 (Nat.ceil C) I L where
  vEnd := T.V_end.card
  hvEnd_pos := T.V_end_pos
  hvEnd_le := T.V_end_le
  numChains := T.ChainDarts.card
  hChains_pos := T.ChainDarts_pos
  hChains_le := T.ChainDarts_le
  chainSrc ci := T.eqV.symm ⟨(T.eqC ci).1.1.src, (Finset.mem_filter.mp (T.eqC ci).1.2).2⟩
  chainDst ci := T.eqV.symm ⟨(T.revD (T.eqC ci).1).1.src, (Finset.mem_filter.mp (T.revD (T.eqC ci).1).2).2⟩
  chainLen ci := (T.chainTrail ci).length
  hLen_pos := T.chainLen_pos
  hLen_le := T.chainLen_le
  vEndPart u := (T.eqV u).1.isRight
  chainPart ci := (T.eqC ci).1.1.src.isRight
  hasRoot := T.P.hasRoot
  rootEnd := T.eqV.symm ⟨((T.P.paths ⟨0, T.hk_pos⟩)[0]'(T.pathPos ⟨0, T.hk_pos⟩)).src,
    T.hstart_mem ⟨0, T.hk_pos⟩⟩
  k := T.P.k
  hk_pos := T.hk_pos
  hk_le := T.P.hk_le
  traversals := T.traversals
  htrav_tot := T.trav_tot_le
  m := T.P.m
  hm_le := T.P.hm_le
  pairs := T.P.pairs
  hpair_bound := fun j => by
    have htot_le : ∑ f : Fin T.P.k, (T.P.paths f).length ≤ Nat.ceil C * L := by
      have hreal : ((∑ f : Fin T.P.k, (T.P.paths f).length : ℕ) : ℝ) ≤ (Nat.ceil C : ℝ) * (L : ℝ) :=
        le_trans T.P.total_len_le (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      exact_mod_cast hreal
    have h1 := T.P.in_bounds_1 j
    have h2 := T.P.in_bounds_2 j
    have hp1 : (T.P.paths (T.P.pairs j).p1).length ≤ ∑ f : Fin T.P.k, (T.P.paths f).length :=
      Finset.single_le_sum (f := fun f : Fin T.P.k => (T.P.paths f).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hp2 : (T.P.paths (T.P.pairs j).p2).length ≤ ∑ f : Fin T.P.k, (T.P.paths f).length :=
      Finset.single_le_sum (f := fun f : Fin T.P.k => (T.P.paths f).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega

/-- Vertex map `ψ` for `T.toBlueprint`. -/
noncomputable def ThinCtx.vertexMap (T : ThinCtx D r Φ K0 I L C ε) :
    BpVertex T.toBlueprint → D.VA r ⊕ D.VB r
  | Sum.inl u => (T.eqV u).1
  | Sum.inr ⟨ci, idx⟩ => ((T.chainTrail ci)[idx.1]'(by have := idx.2; dsimp only [ThinCtx.toBlueprint] at this; omega)).dst

/-- Edge labeling `ℓ` for `T.toBlueprint`. -/
noncomputable def ThinCtx.edgeLabel (T : ThinCtx D r Φ K0 I L C ε)
    (e : BpEdge T.toBlueprint) : SignedLetter D.S :=
  ((T.chainTrail e.1)[e.2.1]'e.2.2).letter

lemma ThinCtx.vertexMap_edgeSrc (T : ThinCtx D r Φ K0 I L C ε) (e : BpEdge T.toBlueprint) :
    T.vertexMap (T.toBlueprint.edgeSrc e) = ((T.chainTrail e.1)[e.2.1]'e.2.2).src := by
  rcases e with ⟨ci, ⟨pos, hpos⟩⟩
  have hpos_tr : pos < (trailTo T.E T.V_end (T.eqC ci).1.1).length := hpos
  have hsp := trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out
    (Finset.mem_filter.mp (T.eqC ci).1.2).1 (Finset.mem_filter.mp (T.eqC ci).1.2).2
  unfold PatternBlueprint.edgeSrc PatternBlueprint.chainVertex
  by_cases h0 : pos = 0
  · subst h0
    simp only [↓reduceDIte, ThinCtx.vertexMap, ThinCtx.toBlueprint, Equiv.apply_symm_apply]
    exact (congrArg OrientedEdge.src (hsp.2.2.1 (T.chainLen_pos ci))).symm
  · have hne : pos ≠ T.toBlueprint.chainLen ci := by
      change pos ≠ (trailTo T.E T.V_end (T.eqC ci).1.1).length; omega
    simp only [h0, hne, ↓reduceDIte, ThinCtx.vertexMap]
    have hst := hsp.1.1.2 (pos - 1) (by omega)
    rw [getElem_congr_idx (show pos - 1 + 1 = pos by omega) (by omega)] at hst
    exact hst.symm

lemma ThinCtx.vertexMap_edgeDst (T : ThinCtx D r Φ K0 I L C ε) (e : BpEdge T.toBlueprint) :
    T.vertexMap (T.toBlueprint.edgeDst e) = ((T.chainTrail e.1)[e.2.1]'e.2.2).dst := by
  rcases e with ⟨ci, ⟨pos, hpos⟩⟩
  unfold PatternBlueprint.edgeDst PatternBlueprint.chainVertex
  have hne0 : pos + 1 ≠ 0 := by omega
  by_cases hend : pos + 1 = T.toBlueprint.chainLen ci
  · simp only [hne0, ↓reduceDIte]
    simp only [hend, ↓reduceDIte, ThinCtx.vertexMap, ThinCtx.toBlueprint, Equiv.apply_symm_apply]
    change ((T.chainTrail ci)[(T.chainTrail ci).length - 1]'(Nat.sub_lt (T.chainLen_pos ci) Nat.zero_lt_one)).dst = _
    exact congrArg OrientedEdge.dst (getElem_congr_idx (show (T.chainTrail ci).length - 1 = pos by
      change pos + 1 = (T.chainTrail ci).length at hend; omega) (Nat.sub_lt (T.chainLen_pos ci) Nat.zero_lt_one))
  · simp only [hne0, hend, ↓reduceDIte, ThinCtx.vertexMap]
    congr 1

lemma ThinCtx.vertexMap_inj (T : ThinCtx D r Φ K0 I L C ε) :
    Function.Injective T.vertexMap := by
  intro v₁ v₂ heq
  cases v₁ with
  | inl u₁ =>
    cases v₂ with
    | inl u₂ => exact congrArg Sum.inl (T.eqV.injective (Subtype.ext heq))
    | inr p₂ =>
      rcases p₂ with ⟨ci₂, idx₂⟩
      dsimp only [ThinCtx.vertexMap, ThinCtx.chainTrail] at heq
      have hsp2 := trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out
        (Finset.mem_filter.mp (T.eqC ci₂).1.2).1 (Finset.mem_filter.mp (T.eqC ci₂).1.2).2
      have hidx2 : idx₂.1 < (trailTo T.E T.V_end (T.eqC ci₂).1.1).length - 1 := idx₂.2
      have h2 := hsp2.2.2.2.1 idx₂.1 (by omega)
      exact absurd (heq ▸ (T.eqV u₁).2) h2
  | inr p₁ =>
    cases v₂ with
    | inl u₂ =>
      rcases p₁ with ⟨ci₁, idx₁⟩
      dsimp only [ThinCtx.vertexMap, ThinCtx.chainTrail] at heq
      have hsp1 := trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out
        (Finset.mem_filter.mp (T.eqC ci₁).1.2).1 (Finset.mem_filter.mp (T.eqC ci₁).1.2).2
      have hidx1 : idx₁.1 < (trailTo T.E T.V_end (T.eqC ci₁).1.1).length - 1 := idx₁.2
      have h1 := hsp1.2.2.2.1 idx₁.1 (by omega)
      exact absurd (heq.symm ▸ (T.eqV u₂).2) h1
    | inr p₂ =>
      rcases p₁ with ⟨ci₁, ⟨i₁, hi₁⟩⟩
      rcases p₂ with ⟨ci₂, ⟨i₂, hi₂⟩⟩
      have hi1_tr : i₁ < (trailTo T.E T.V_end (T.eqC ci₁).1.1).length - 1 := hi₁
      have hi2_tr : i₂ < (trailTo T.E T.V_end (T.eqC ci₂).1.1).length - 1 := hi₂
      dsimp only [ThinCtx.vertexMap, ThinCtx.chainTrail] at heq
      have hsp1 := trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out
        (Finset.mem_filter.mp (T.eqC ci₁).1.2).1 (Finset.mem_filter.mp (T.eqC ci₁).1.2).2
      have hsp2 := trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out
        (Finset.mem_filter.mp (T.eqC ci₂).1.2).1 (Finset.mem_filter.mp (T.eqC ci₂).1.2).2
      set e1a := (trailTo T.E T.V_end (T.eqC ci₁).1.1)[i₁]'(by omega)
      set e1b := (trailTo T.E T.V_end (T.eqC ci₁).1.1)[i₁ + 1]'(by omega)
      set e2b := (trailTo T.E T.V_end (T.eqC ci₂).1.1)[i₂ + 1]'(by omega)
      have hv_not : e1a.dst ∉ T.V_end := hsp1.2.2.2.1 i₁ (by omega)
      have hv_mem : e1a.dst ∈ subVerts T.E :=
        Finset.mem_image.mpr ⟨e1a.rev, T.hE_rev _ (hsp1.2.1 _ (List.getElem_mem _)), rfl⟩
      obtain ⟨_, _, _, _, _, huniq⟩ := nextDeg2Edge_spec T.E T.hE_rev
        (hsp1.2.1 _ (List.getElem_mem _)) (T.hdeg2_out _ hv_mem hv_not)
      have he1b_ne : e1b ≠ e1a.rev := fun h => hsp1.1.2 i₁ (by omega) (congrArg OrientedEdge.letter h)
      have he1b_uniq := huniq e1b (hsp1.2.1 _ (List.getElem_mem _)) (hsp1.1.1.2 i₁ (by omega)) he1b_ne
      have he2b_src : e2b.src = e1a.dst := (hsp2.1.1.2 i₂ (by omega)).trans heq.symm
      by_cases hcase : e2b = e1a.rev
      · have hrl := trailTo_rev_last T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC ci₁).1.2).1 (Finset.mem_filter.mp (T.eqC ci₁).1.2).2
        have he1a_rev_in : e1a.rev ∈ trailTo T.E T.V_end (trailEndRev T.E T.V_end (T.eqC ci₁).1.1) := by
          rw [hrl.2.2.2]; simp only [revPath, List.mem_reverse, List.mem_map]
          exact ⟨e1a, List.getElem_mem _, rfl⟩
        have he2b_in : e1a.rev ∈ trailTo T.E T.V_end (T.eqC ci₂).1.1 := by
          rw [← hcase]; exact List.getElem_mem (by omega)
        have hceq := trailTo_eq_of_mem_inter T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC ci₂).1.2).1 hrl.1
          (Finset.mem_filter.mp (T.eqC ci₂).1.2).2 hrl.2.1 he2b_in he1a_rev_in
        have hsub : (T.eqC ci₂).1 = T.revD (T.eqC ci₁).1 := Subtype.ext hceq
        exact absurd (hsub ▸ (T.eqC ci₂).2) (T.revD_not_mem_ChainDarts (T.eqC ci₁).2)
      · have he2b_eq : e2b = e1b :=
          (huniq e2b (hsp2.2.1 _ (List.getElem_mem _)) he2b_src hcase).trans he1b_uniq.symm
        have he1b_in2 : e1b ∈ trailTo T.E T.V_end (T.eqC ci₂).1.1 := by
          rw [← he2b_eq]; exact List.getElem_mem (by omega)
        have hceq := trailTo_eq_of_mem_inter T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC ci₂).1.2).1 (Finset.mem_filter.mp (T.eqC ci₁).1.2).1
          (Finset.mem_filter.mp (T.eqC ci₂).1.2).2 (Finset.mem_filter.mp (T.eqC ci₁).1.2).2
          he1b_in2 (List.getElem_mem (by omega))
        have hci : ci₁ = ci₂ := (T.eqC.injective (Subtype.ext (Subtype.ext hceq))).symm
        subst hci
        have hnd := trail_nodup_of_int_not_cut T.E T.V_end T.hE_rev T.hdeg2_out hsp1.1 hsp1.2.1
          (fun h => by rw [hsp1.2.2.1 h]; exact (Finset.mem_filter.mp (T.eqC ci₁).1.2).2) hsp1.2.2.2.1
        have hp := List.nodup_iff_injective_getElem.mp hnd
          (a₁ := ⟨i₂ + 1, by omega⟩) (a₂ := ⟨i₁ + 1, by omega⟩) he2b_eq
        have hval : i₂ + 1 = i₁ + 1 := congrArg Fin.val hp
        have : i₁ = i₂ := by omega
        subst this; rfl

lemma ThinCtx.chainPart_const (T : ThinCtx D r Φ K0 I L C ε)
    (ci : Fin T.toBlueprint.numChains) (i : ℕ) (hi : i < (T.chainTrail ci).length) :
    ((T.chainTrail ci)[i]'hi).src.isRight = T.toBlueprint.chainPart ci ∧
    ((T.chainTrail ci)[i]'hi).dst.isRight = T.toBlueprint.chainPart ci := by
  have hsp := trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out
    (Finset.mem_filter.mp (T.eqC ci).1.2).1 (Finset.mem_filter.mp (T.eqC ci).1.2).2
  induction i with
  | zero =>
    have h0 := hsp.2.2.1 hi
    have hsrc : ((T.chainTrail ci)[0]'hi).src.isRight = T.toBlueprint.chainPart ci := by
      change ((trailTo T.E T.V_end (T.eqC ci).1.1)[0]'hi).src.isRight = _
      rw [h0]; rfl
    exact ⟨hsrc, (configGraph_edge_isRight D r Φ _).symm.trans hsrc⟩
  | succ i ih =>
    have hih := ih (Nat.lt_of_succ_lt hi)
    have hsrc : ((T.chainTrail ci)[i + 1]'hi).src.isRight = T.toBlueprint.chainPart ci := by
      change ((trailTo T.E T.V_end (T.eqC ci).1.1)[i + 1]'hi).src.isRight = _
      rw [hsp.1.1.2 i hi]; exact hih.2
    exact ⟨hsrc, (configGraph_edge_isRight D r Φ _).symm.trans hsrc⟩

lemma ThinCtx.facet_match (T : ThinCtx D r Φ K0 I L C ε)
    (f : Fin T.toBlueprint.k) (pos : ℕ) (hpos : pos < T.toBlueprint.pathLen f) :
    let ξ : BpFacet T.toBlueprint := ⟨f, ⟨pos, hpos⟩⟩
    let eBp := (T.chainTrail (T.toBlueprint.facetEdge ξ).1)[(T.toBlueprint.facetEdge ξ).2.1]'(T.toBlueprint.facetEdge ξ).2.2
    (T.P.paths f)[pos]'(by rw [← T.pathLen_eq f]; exact hpos) =
      if T.toBlueprint.facetDir ξ then eBp else eBp.rev := by
  let f' : Fin T.P.k := f
  let bp := T.toBlueprint
  let ξ : BpFacet bp := ⟨f, ⟨pos, hpos⟩⟩
  let res := locateInList (fun t : Fin T.ChainDarts.card × Bool => (T.chainTrail t.1).length)
    (T.traversals f') pos hpos
  let idx : Fin (T.traversals f').length := res.1
  let off : Fin (T.chainTrail ((T.traversals f')[idx.1]'idx.2).1).length := res.2
  have hpos_eq : (((T.traversals f').take idx.1).map (fun t => (T.chainTrail t.1).length)).sum + off.1 = pos :=
    locateInList_offset (fun t : Fin T.ChainDarts.card × Bool => (T.chainTrail t.1).length)
      (T.traversals f') pos hpos
  let t : Fin T.ChainDarts.card × Bool := (T.traversals f')[idx.1]'idx.2
  have hsplit_l : T.traversals f' =
      (T.traversals f').take idx.1 ++ t :: (T.traversals f').drop (idx.1 + 1) := by
    rw [← List.drop_eq_getElem_cons idx.2, List.take_append_drop]
  have hpre_len : (((T.traversals f').take idx.1).flatMap T.orientedTrail).length =
      (((T.traversals f').take idx.1).map (fun t => (T.chainTrail t.1).length)).sum := by
    rw [List.length_flatMap]
    congr 1; refine List.map_congr_left (fun x _ => ?_)
    unfold ThinCtx.orientedTrail; cases x.2 <;> simp [revPath_length]
  have hflat_eq : T.P.paths f' =
      ((T.traversals f').take idx.1).flatMap T.orientedTrail ++
      T.orientedTrail t ++
      ((T.traversals f').drop (idx.1 + 1)).flatMap T.orientedTrail := by
    rw [← T.traversals_flatMap f']
    conv_lhs => rw [hsplit_l]
    rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hget : ∀ (l : List (OrientedEdge (configGraph D r Φ))) (hl : l =
      ((T.traversals f').take idx.1).flatMap T.orientedTrail ++
      T.orientedTrail t ++
      ((T.traversals f').drop (idx.1 + 1)).flatMap T.orientedTrail)
      (hp : pos < l.length),
      l[pos]'hp = if bp.facetDir ξ then
        (T.chainTrail (bp.facetEdge ξ).1)[(bp.facetEdge ξ).2.1]'(bp.facetEdge ξ).2.2
      else ((T.chainTrail (bp.facetEdge ξ).1)[(bp.facetEdge ξ).2.1]'(bp.facetEdge ξ).2.2).rev := by
    intro l hl hp; subst hl
    have ho_len : (T.orientedTrail t).length = (T.chainTrail t.1).length := by
      unfold ThinCtx.orientedTrail; cases t.2 <;> simp [revPath_length]
    have hoff_lt : off.1 < (T.chainTrail t.1).length := off.2
    have h1 : pos < (((T.traversals f').take idx.1).flatMap T.orientedTrail ++ T.orientedTrail t).length := by
      rw [List.length_append, hpre_len, ho_len]; omega
    rw [List.getElem_append_left h1, List.getElem_append_right (by rw [hpre_len]; omega)]
    have hsub : pos - (((T.traversals f').take idx.1).flatMap T.orientedTrail).length = off.1 := by
      rw [hpre_len]; omega
    rw [getElem_congr_idx hsub (by rw [ho_len, hsub]; exact hoff_lt)]
    have hdir : bp.facetDir ξ = t.2 := rfl
    have hedge : bp.facetEdge ξ =
        if t.2 then ⟨t.1, off⟩
        else ⟨t.1, ⟨(T.chainTrail t.1).length - 1 - off.1, by
          change (T.chainTrail t.1).length - 1 - off.1 < (T.chainTrail t.1).length; omega⟩⟩ := rfl
    have htr_eq : ∀ (c1 c2 : Fin T.ChainDarts.card) (hc : c1 = c2) (a b : ℕ) (hab : a = b)
        (ha : a < (T.chainTrail c1).length) (hb : b < (T.chainTrail c2).length),
        (T.chainTrail c1)[a]'ha = (T.chainTrail c2)[b]'hb := by
      intro c1 c2 hc a b hab ha hb; subst hc; subst hab; rfl
    rw [hdir]
    cases ht2 : t.2
    · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hedge ⊢
      unfold ThinCtx.orientedTrail
      simp only [ht2, Bool.false_eq_true, ↓reduceIte]
      rw [revPath_getElem]
      have hci_eq : (bp.facetEdge ξ).1 = t.1 := by rw [hedge]
      have hpos2 : (bp.facetEdge ξ).2.1 = (T.chainTrail t.1).length - 1 - off.1 := by rw [hedge]
      congr 1
      exact htr_eq t.1 (bp.facetEdge ξ).1 hci_eq.symm _ _ hpos2.symm _ _
    · simp only [ht2, ↓reduceIte] at hedge ⊢
      unfold ThinCtx.orientedTrail
      simp only [ht2, ↓reduceIte]
      have hci_eq : (bp.facetEdge ξ).1 = t.1 := by rw [hedge]
      have hpos2 : (bp.facetEdge ξ).2.1 = off.1 := by rw [hedge]
      exact htr_eq t.1 (bp.facetEdge ξ).1 hci_eq.symm _ _ hpos2.symm _ _
  exact hget (T.P.paths f') hflat_eq (by rw [← T.pathLen_eq f']; exact hpos)

lemma ThinCtx.travStart_eq (T : ThinCtx D r Φ K0 I L C ε) (d : { e // e ∈ T.D_end }) :
    T.toBlueprint.travStart (T.dartToChain d) = T.eqV.symm ⟨d.1.src, (Finset.mem_filter.mp d.2).2⟩ := by
  unfold PatternBlueprint.travStart ThinCtx.dartToChain
  by_cases h : d ∈ T.ChainDarts
  · simp [h, ThinCtx.toBlueprint]
  · simp [h, ThinCtx.toBlueprint, T.revD_invol]

lemma ThinCtx.travEnd_eq (T : ThinCtx D r Φ K0 I L C ε) (d : { e // e ∈ T.D_end }) :
    T.toBlueprint.travEnd (T.dartToChain d) =
      T.eqV.symm ⟨(T.revD d).1.src, (Finset.mem_filter.mp (T.revD d).2).2⟩ := by
  unfold PatternBlueprint.travEnd ThinCtx.dartToChain
  by_cases h : d ∈ T.ChainDarts
  · simp [h, ThinCtx.toBlueprint]
  · simp [h, ThinCtx.toBlueprint]

lemma ThinCtx.toBlueprint_valid (T : ThinCtx D r Φ K0 I L C ε) :
    T.toBlueprint.IsValid C ε :=
  { part_src := fun ci => by simp [ThinCtx.toBlueprint]
    part_dst := fun ci => by
      simp only [ThinCtx.toBlueprint, Equiv.apply_symm_apply]
      change ((T.chainTrail ci)[(T.chainTrail ci).length - 1]'
        (Nat.sub_lt (T.chainLen_pos ci) Nat.zero_lt_one)).dst.isRight = _
      exact (T.chainPart_const ci ((T.chainTrail ci).length - 1) (Nat.sub_lt (T.chainLen_pos ci) Nat.zero_lt_one)).2
    root_part := fun hr => by
      simp only [ThinCtx.toBlueprint, Equiv.apply_symm_apply]
      obtain ⟨hk0, _, hstart0⟩ := T.P.root_spec hr
      exact congrArg Sum.isRight (hstart0 (T.pathPos ⟨0, hk0⟩))
    isSimple_noLoop := fun e h => by
      have hstep := congrArg T.vertexMap h
      rw [T.vertexMap_edgeSrc e, T.vertexMap_edgeDst e] at hstep
      exact girthGe_three_no_loops T.hL T.hG _ hstep
    isSimple_noPar := fun e₁ e₂ h => by
      rcases h with ⟨hs, hd⟩ | ⟨h1, h2⟩
      · have hs' := congrArg T.vertexMap hs; rw [T.vertexMap_edgeSrc, T.vertexMap_edgeSrc] at hs'
        have hd' := congrArg T.vertexMap hd; rw [T.vertexMap_edgeDst, T.vertexMap_edgeDst] at hd'
        have heq := girthGe_three_no_parallel T.hL T.hG _ _ hs' hd'
        have hceq := trailTo_eq_of_mem_inter T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC e₁.1).1.2).1 (Finset.mem_filter.mp (T.eqC e₂.1).1.2).1
          (Finset.mem_filter.mp (T.eqC e₁.1).1.2).2 (Finset.mem_filter.mp (T.eqC e₂.1).1.2).2
          (List.getElem_mem e₁.2.2) (heq ▸ List.getElem_mem e₂.2.2)
        have hc : e₁.1 = e₂.1 := T.eqC.injective (Subtype.ext (Subtype.ext hceq))
        rcases e₁ with ⟨c1, p1⟩; rcases e₂ with ⟨c2, p2⟩
        dsimp only at hc; subst hc
        have hsp := trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC c1).1.2).1 (Finset.mem_filter.mp (T.eqC c1).1.2).2
        have hnd := trail_nodup_of_int_not_cut T.E T.V_end T.hE_rev T.hdeg2_out hsp.1 hsp.2.1
          (fun h => by rw [hsp.2.2.1 h]; exact (Finset.mem_filter.mp (T.eqC c1).1.2).2) hsp.2.2.2.1
        have hp := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨p1.1, p1.2⟩) (a₂ := ⟨p2.1, p2.2⟩) heq
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg Fin.val hp)))
      · have h1' := congrArg T.vertexMap h1; rw [T.vertexMap_edgeSrc, T.vertexMap_edgeDst] at h1'
        have h2' := congrArg T.vertexMap h2; rw [T.vertexMap_edgeDst, T.vertexMap_edgeSrc] at h2'
        have heq := girthGe_three_no_antiparallel T.hL T.hG _ _ h1' h2'
        have hrl := trailTo_rev_last T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC e₂.1).1.2).1 (Finset.mem_filter.mp (T.eqC e₂.1).1.2).2
        have hmem_rev : ((T.chainTrail e₂.1)[e₂.2.1]'e₂.2.2).rev ∈
            trailTo T.E T.V_end (trailEndRev T.E T.V_end (T.eqC e₂.1).1.1) := by
          rw [hrl.2.2.2]; simp only [revPath, List.mem_reverse, List.mem_map]
          exact ⟨_, List.getElem_mem _, rfl⟩
        have hceq := trailTo_eq_of_mem_inter T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC e₁.1).1.2).1 hrl.1
          (Finset.mem_filter.mp (T.eqC e₁.1).1.2).2 hrl.2.1
          (List.getElem_mem e₁.2.2) (heq ▸ hmem_rev)
        have hsub : (T.eqC e₁.1).1 = T.revD (T.eqC e₂.1).1 := Subtype.ext hceq
        exact absurd (hsub ▸ (T.eqC e₁.1).2) (T.revD_not_mem_ChainDarts (T.eqC e₂.1).2)
    trav_nonempty := fun f hnil => by
      let f' : Fin T.P.k := f
      have hnil' : T.traversals f' = [] := hnil
      have hlen := T.pathLen_eq f'
      rw [hnil'] at hlen; have := T.pathPos f'; simp at hlen; omega
    trav_valid := fun f i hi => by
      let f' : Fin T.P.k := f
      have hi_tr : i + 1 < (T.traversals f').length := hi
      have hi' : i + 1 < (T.pathDarts f').length := by rw [← T.traversals_length f']; exact hi_tr
      have hst := (T.pathDarts_spec f').2.2.1 i hi'
      change T.toBlueprint.travStart ((T.traversals f')[i + 1]'hi_tr) =
          T.toBlueprint.travEnd ((T.traversals f')[i]'(Nat.lt_of_succ_lt hi_tr)) ∧
        (T.traversals f')[i + 1]'hi_tr ≠
          (((T.traversals f')[i]'(Nat.lt_of_succ_lt hi_tr)).1, !((T.traversals f')[i]'(Nat.lt_of_succ_lt hi_tr)).2)
      rw [T.traversals_get f' (i + 1) hi', T.traversals_get f' i (Nat.lt_of_succ_lt hi')]
      let d1 : { e // e ∈ T.D_end } :=
        ⟨(T.pathDarts f')[i]'(Nat.lt_of_succ_lt hi'),
          Finset.mem_filter.mpr ((T.pathDarts_spec f').2.1 _ (List.getElem_mem _))⟩
      let d2 : { e // e ∈ T.D_end } :=
        ⟨(T.pathDarts f')[i + 1]'hi',
          Finset.mem_filter.mpr ((T.pathDarts_spec f').2.1 _ (List.getElem_mem _))⟩
      refine ⟨?_, ?_⟩
      · rw [T.travStart_eq d2, T.travEnd_eq d1]
        exact congrArg T.eqV.symm (Subtype.ext hst.1)
      · rw [← T.dartToChain_rev d1]
        intro h; exact hst.2 (congrArg Subtype.val (T.dartToChain_inj h))
    trav_closed := fun f hcl hlen_tr => by
      let f' : Fin T.P.k := f
      have hlen_tr' : 0 < (T.traversals f').length := hlen_tr
      have hlen' : 0 < (T.pathDarts f').length := by rw [← T.traversals_length f']; exact hlen_tr'
      have hends := (T.pathDarts_spec f').2.2.2 hlen' (T.pathPos f')
      have hcyc := (T.P.closed_spec f' hcl).2 (T.pathPos f')
      have hlast_idx : (T.traversals f').length - 1 = (T.pathDarts f').length - 1 := by
        rw [T.traversals_length f']
      change T.toBlueprint.travStart ((T.traversals f')[0]'hlen_tr') =
          T.toBlueprint.travEnd ((T.traversals f')[(T.traversals f').length - 1]'(Nat.sub_lt hlen_tr' Nat.zero_lt_one)) ∧
        (T.traversals f')[0]'hlen_tr' ≠
          (((T.traversals f')[(T.traversals f').length - 1]'(Nat.sub_lt hlen_tr' Nat.zero_lt_one)).1,
            !((T.traversals f')[(T.traversals f').length - 1]'(Nat.sub_lt hlen_tr' Nat.zero_lt_one)).2)
      rw [T.traversals_get f' 0 hlen',
        getElem_congr_idx hlast_idx (Nat.sub_lt hlen_tr' Nat.zero_lt_one),
        T.traversals_get f' ((T.pathDarts f').length - 1) (Nat.sub_lt hlen' Nat.zero_lt_one)]
      let d0 : { e // e ∈ T.D_end } :=
        ⟨(T.pathDarts f')[0]'hlen', Finset.mem_filter.mpr ((T.pathDarts_spec f').2.1 _ (List.getElem_mem _))⟩
      let dl : { e // e ∈ T.D_end } :=
        ⟨(T.pathDarts f')[(T.pathDarts f').length - 1]'(Nat.sub_lt hlen' Nat.zero_lt_one),
          Finset.mem_filter.mpr ((T.pathDarts_spec f').2.1 _ (List.getElem_mem _))⟩
      refine ⟨?_, ?_⟩
      · rw [T.travStart_eq d0, T.travEnd_eq dl]
        apply congrArg T.eqV.symm; apply Subtype.ext
        change ((T.pathDarts f')[0]'hlen').src = (trailEndRev T.E T.V_end _).src
        rw [hends.1, hends.2]; exact hcyc.1
      · rw [← T.dartToChain_rev dl]
        intro h
        have heq := congrArg Subtype.val (T.dartToChain_inj h)
        change (T.pathDarts f')[0]'hlen' = trailEndRev T.E T.V_end _ at heq
        rw [hends.1, hends.2] at heq
        exact hcyc.2 (congrArg OrientedEdge.letter heq)
    root_start := fun _ hlen_tr => by
      let f0 : Fin T.P.k := ⟨0, T.hk_pos⟩
      have hlen_tr' : 0 < (T.traversals f0).length := hlen_tr
      have hlen' : 0 < (T.pathDarts f0).length := by rw [← T.traversals_length f0]; exact hlen_tr'
      have hends := (T.pathDarts_spec f0).2.2.2 hlen' (T.pathPos f0)
      change T.toBlueprint.travStart ((T.traversals f0)[0]'hlen_tr') = _
      rw [T.traversals_get f0 0 hlen']
      rw [T.travStart_eq ⟨(T.pathDarts f0)[0]'hlen',
        Finset.mem_filter.mpr ((T.pathDarts_spec f0).2.1 _ (List.getElem_mem _))⟩]
      exact congrArg T.eqV.symm (Subtype.ext (congrArg OrientedEdge.src hends.1))
    chainMult_pos := T.mult_pos
    chainMult_le := T.mult_le
    vEnd_covered := fun u => by
      have huE := T.hV_end_sub (T.eqV u).2
      obtain ⟨e, heE, hesrc⟩ := Finset.mem_image.mp huE
      let d : { e // e ∈ T.D_end } := ⟨e, Finset.mem_filter.mpr ⟨heE, hesrc.symm ▸ (T.eqV u).2⟩⟩
      refine ⟨(T.dartToChain d).1, ?_⟩
      have hst := T.travStart_eq d
      have hu_eq : T.eqV.symm ⟨d.1.src, (Finset.mem_filter.mp d.2).2⟩ = u := by
        apply T.eqV.injective; apply Subtype.ext; simpa using hesrc
      rw [hu_eq] at hst
      unfold PatternBlueprint.travStart at hst
      cases hb : (T.dartToChain d).2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hst; exact Or.inr hst
      · simp only [hb, ↓reduceIte] at hst; exact Or.inl hst
    totalLen_ge := by
      have htot : T.toBlueprint.totalLen = ∑ f : Fin T.P.k, (T.P.paths f).length :=
        Finset.sum_congr rfl (fun f _ => T.pathLen_eq f)
      rw [htot]; exact T.P.total_len_ge
    totalLen_le := by
      have htot : T.toBlueprint.totalLen = ∑ f : Fin T.P.k, (T.P.paths f).length :=
        Finset.sum_congr rfl (fun f _ => T.pathLen_eq f)
      rw [htot]; exact T.P.total_len_le
    in_bounds_1 := fun j => by
      let j' : Fin T.P.m := j
      change (T.P.pairs j').a1 + (T.P.pairs j').len ≤
        ((T.traversals (T.P.pairs j').p1).map (fun t => (T.chainTrail t.1).length)).sum
      rw [T.pathLen_eq]; exact T.P.in_bounds_1 j'
    in_bounds_2 := fun j => by
      let j' : Fin T.P.m := j
      change (T.P.pairs j').a2 + (T.P.pairs j').len ≤
        ((T.traversals (T.P.pairs j').p2).map (fun t => (T.chainTrail t.1).length)).sum
      rw [T.pathLen_eq]; exact T.P.in_bounds_2 j'
    disjoint_sides := T.P.disjoint_sides
    pair_ne_edge := fun j t ht => by
      dsimp only
      intro heq
      let bp := T.toBlueprint
      have h1 : (bp.pairs j).a1 + t < bp.pathLen (bp.pairs j).p1 := by
        let j' : Fin T.P.m := j
        have ht' : t < (T.P.pairs j').len := ht
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht' _) (by
          change (T.P.pairs j').a1 + (T.P.pairs j').len ≤
            ((T.traversals (T.P.pairs j').p1).map (fun x => (T.chainTrail x.1).length)).sum
          rw [T.pathLen_eq]; exact T.P.in_bounds_1 j')
      have h2 : (bp.pairs j).a2 + ((bp.pairs j).len - 1 - t) < bp.pathLen (bp.pairs j).p2 := by
        let j' : Fin T.P.m := j
        have ht' : t < (T.P.pairs j').len := ht
        have hsub : (T.P.pairs j').len - 1 - t < (T.P.pairs j').len := by omega
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsub _) (by
          change (T.P.pairs j').a2 + (T.P.pairs j').len ≤
            ((T.traversals (T.P.pairs j').p2).map (fun x => (T.chainTrail x.1).length)).sum
          rw [T.pathLen_eq]; exact T.P.in_bounds_2 j')
      let ξ1 : BpFacet bp := ⟨(bp.pairs j).p1, ⟨(bp.pairs j).a1 + t, h1⟩⟩
      let ξ2 : BpFacet bp := ⟨(bp.pairs j).p2, ⟨(bp.pairs j).a2 + ((bp.pairs j).len - 1 - t), h2⟩⟩
      have heq' : bp.facetEdge ξ1 = bp.facetEdge ξ2 := heq
      have heq_tr : (T.chainTrail (bp.facetEdge ξ1).1)[(bp.facetEdge ξ1).2.1]'(bp.facetEdge ξ1).2.2 =
          (T.chainTrail (bp.facetEdge ξ2).1)[(bp.facetEdge ξ2).2.1]'(bp.facetEdge ξ2).2.2 :=
        congrArg (fun e : BpEdge bp => (T.chainTrail e.1)[e.2.1]'e.2.2) heq'
      have hm1 := T.facet_match ξ1.1 ξ1.2.1 ξ1.2.2
      have hm2 := T.facet_match ξ2.1 ξ2.2.1 ξ2.2.2
      have hmr := T.P.match_rev j t ht
      apply hmr.2
      dsimp only at hm1 hm2
      have hsame : OrientedEdge.sameUndirected
          ((T.P.paths ξ1.1)[ξ1.2.1]'(by rw [← T.pathLen_eq ξ1.1]; exact ξ1.2.2))
          ((T.P.paths ξ2.1)[ξ2.2.1]'(by rw [← T.pathLen_eq ξ2.1]; exact ξ2.2.2)) := by
        rw [hm1, hm2, heq_tr]
        unfold OrientedEdge.sameUndirected
        cases bp.facetDir ξ1 <;> cases bp.facetDir ξ2
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr (OrientedEdge.rev_rev _).symm
        · exact Or.inl rfl
      exact hsame
    unpaired_le := by
      have htot : T.toBlueprint.totalLen = ∑ f : Fin T.P.k, (T.P.paths f).length :=
        Finset.sum_congr rfl (fun f _ => T.pathLen_eq f)
      have hpr : T.toBlueprint.pairedLen = 2 * ∑ j : Fin T.P.m, (T.P.pairs j).len := rfl
      rw [htot, hpr]; exact T.P.unpaired_le }

noncomputable def ThinCtx.toRealization (T : ThinCtx D r Φ K0 I L C ε) :
    BpRealization D r Φ T.toBlueprint where
  ψ := T.vertexMap
  ψ_inj := T.vertexMap_inj
  ℓ := T.edgeLabel
  ℓ_adm :=
    { nonbacktrack := fun ci pos h =>
        (trailTo_spec T.E T.V_end T.hE_rev T.hdeg2_out
          (Finset.mem_filter.mp (T.eqC ci).1.2).1 (Finset.mem_filter.mp (T.eqC ci).1.2).2).1.2 pos h
      pair_match := fun j t ht h1 h2 => by
        have hl_eq : ∀ (ξ : BpFacet T.toBlueprint),
            T.toBlueprint.facetLabel T.edgeLabel ξ =
              ((T.P.paths ξ.1)[ξ.2.1]'(by rw [← T.pathLen_eq ξ.1]; exact ξ.2.2)).letter := by
          intro ⟨f, ⟨pos, hpos⟩⟩
          have hm := T.facet_match f pos hpos
          dsimp only at hm
          have hlet := congrArg OrientedEdge.letter hm
          unfold PatternBlueprint.facetLabel ThinCtx.edgeLabel
          rw [hlet]
          cases T.toBlueprint.facetDir ⟨f, ⟨pos, hpos⟩⟩ <;> simp [OrientedEdge.rev]
        rw [hl_eq, hl_eq]
        exact (T.P.match_rev j t ht).1 }
  part_ok := fun v => by
    cases v with
    | inl u => rfl
    | inr p =>
      rcases p with ⟨ci, idx⟩
      exact (T.chainPart_const ci idx.1 (by have := idx.2; dsimp only [ThinCtx.toBlueprint] at this; omega)).2
  root_ok := fun hr => by
    obtain ⟨hk0, _, hstart0⟩ := T.P.root_spec hr
    have h0 := hstart0 (T.pathPos ⟨0, hk0⟩)
    simp only [ThinCtx.vertexMap, ThinCtx.toBlueprint, Equiv.apply_symm_apply]
    exact h0
  edge_ok := fun e => by
    rw [T.vertexMap_edgeSrc e, T.vertexMap_edgeDst e]
    exact ((T.chainTrail e.1)[e.2.1]'e.2.2).hstep

/-- Main thin-graph extraction theorem. -/
theorem extract_blueprint (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    {K0 I L : ℕ} {C ε : ℝ}
    (hK0 : 1 ≤ K0) (hC : 1 ≤ C) (hL : 3 ≤ L)
    (hG : GirthGe (configGraph D r Φ) L)
    (P : PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I ε L) :
    ∃ (bp : PatternBlueprint K0 (Nat.ceil C) I L),
      bp.IsValid C ε ∧ Nonempty (BpRealization D r Φ bp) :=
  let T := buildThinCtx D r Φ hK0 hC hL hG P
  ⟨T.toBlueprint, T.toBlueprint_valid, ⟨T.toRealization⟩⟩

end ChainDecomp

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound
