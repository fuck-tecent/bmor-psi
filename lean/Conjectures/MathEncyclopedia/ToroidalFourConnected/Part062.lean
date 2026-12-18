import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part011
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part012
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part051
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part060
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part061
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscExtendGlue
open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')

 

section congr

variable {E}

lemma lcomp_congr {R : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T')) (u : V) :
    E.LComp R T u = E.LComp R T' u := by
  have hset : {x | x ∈ R ∧ x ∉ T} = {x | x ∈ R ∧ x ∉ T'} := by
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hR x h1).2 h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hR x h1).1 h)⟩
  ext z
  simp only [LComp, Set.mem_setOf_eq, hset]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h2 ((hR z h1).2 h), h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h2 ((hR z h1).1 h), h3⟩

lemma latt_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) (u : V) :
    E.LAtt R A T u = E.LAtt R A T' u := by
  ext p
  simp only [LAtt, Finset.mem_filter, Finset.mem_union, List.mem_toFinset, lcomp_congr hR u]
  constructor
  · rintro ⟨h1, z, hz, hzp⟩
    refine ⟨?_, z, hz, hzp⟩
    rcases h1 with h1 | h1
    · left
      by_cases hpR : p ∈ R
      · exact (hR p hpR).1 h1
      · exact (hN z hz.1 p hzp hpR).1 h1
    · exact Or.inr h1
  · rintro ⟨h1, z, hz, hzp⟩
    refine ⟨?_, z, hz, hzp⟩
    rcases h1 with h1 | h1
    · left
      by_cases hpR : p ∈ R
      · exact (hR p hpR).2 h1
      · exact (hN z hz.1 p hzp hpR).2 h1
    · exact Or.inr h1

lemma latt_filter_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) (u : V) :
    (E.LAtt R A T u).filter (· ∈ T) = (E.LAtt R A T' u).filter (· ∈ T') := by
  rw [latt_congr hR hN u]
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨-, z, hz, hzp⟩ := Finset.mem_filter.1 h1
    by_cases hpR : p ∈ R
    · exact (hR p hpR).1 h2
    · exact (hN z hz.1 p hzp hpR).1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨-, z, hz, hzp⟩ := Finset.mem_filter.1 h1
    by_cases hpR : p ∈ R
    · exact (hR p hpR).2 h2
    · exact (hN z hz.1 p hzp hpR).2 h2

lemma lgood_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) (h : E.LGood R A T) :
    E.LGood R A T' := by
  intro u hu huT
  have huT' : u ∉ T := fun h' => huT ((hR u hu).1 h')
  obtain ⟨h1, h2⟩ := h u hu huT'
  refine ⟨by rw [← latt_congr hR hN u]; exact h1, fun hz => ?_⟩
  rw [← latt_filter_congr hR hN u]
  exact h2 (by rw [lcomp_congr hR u]; exact hz)

lemma lseg_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) {i : Fin (m + 2)}
    (h : E.LSeg R A T i) : E.LSeg R A T' i := by
  intro u hu huT hz
  have huT' : u ∉ T := fun h' => huT ((hR u hu).1 h')
  rw [← latt_congr hR hN u]
  exact h u hu huT' (by rw [lcomp_congr hR u]; exact hz)

end congr

 

lemma exists_first {k0 : ℕ} (h : ∃ k w, E.AttEdge k w ∧ k0 ≤ k) : ∃ k w, E.First k0 k w := by
  classical
  set S : Finset (ℕ × V) := ((Finset.range E.Q.length) ×ˢ E.Lset).filter
    (fun p => E.AttEdge p.1 p.2 ∧ k0 ≤ p.1) with hS
  obtain ⟨k, w, hkw, hk0⟩ := h
  have hne : S.Nonempty := ⟨(k, w), by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hkw.1, hkw.2.1⟩, hkw, hk0⟩⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => toLex (p.1, E.aIdx p.1 p.2)) hne
  simp only [hS, Finset.mem_filter] at hp
  refine ⟨p.1, p.2, hp.2.1, hp.2.2, fun k' w' h' hk' hlt => ?_⟩
  have hmem : (k', w') ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h'.1, h'.2.1⟩, h', hk'⟩
  have := hmin _ hmem
  rcases hlt with hlt | ⟨heq, hlt⟩
  · exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)))
  · subst heq
    exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hlt⟩)))

lemma exists_last (h : ∃ k w, E.AttEdge k w) : ∃ k w, E.Last k w := by
  classical
  set S : Finset (ℕ × V) := ((Finset.range E.Q.length) ×ˢ E.Lset).filter
    (fun p => E.AttEdge p.1 p.2) with hS
  obtain ⟨k, w, hkw⟩ := h
  have hne : S.Nonempty := ⟨(k, w), by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hkw.1, hkw.2.1⟩, hkw⟩⟩
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun p => toLex (p.1, E.aIdx p.1 p.2)) hne
  simp only [hS, Finset.mem_filter] at hp
  refine ⟨p.1, p.2, hp.2, fun k' w' h' hlt => ?_⟩
  have hmem : (k', w') ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h'.1, h'.2.1⟩, h'⟩
  have := hmax _ hmem
  rcases hlt with hlt | ⟨heq, hlt⟩
  · exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)))
  · subst heq
    exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hlt⟩)))

 
theorem keepOK_of_first' (k0 : ℕ) (h : ∀ k w, E.First k0 k w → ¬ E.TwoAnchor P' w) :
    E.KeepOK P' k0 := by
  intro k w hkw htw hsi
  obtain ⟨⟨k1, w1, h1, hg1, hk1⟩, ⟨k2, w2, h2, hg2, hk2⟩⟩ := hsi
  obtain ⟨kf, wf, hf⟩ := E.exists_first (k0 := k0) ⟨k2, w2, h2, hk2.le⟩
  have hl : E.AttLe k1 w1 kf wf := Or.inl (Or.inl (by have := hf.2.1; omega))
  have hr : E.AttLe kf wf k2 w2 := by
    rcases E.attLt_trichotomy hf.1 h2 with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd h' (hf.2.2 k2 w2 h2 hk2.le)
  have hg12 : E.SameGroup P' w1 w2 :=
    E.sameGroup_trans P' (E.sameGroup_symm P' hg1) hg2
  have hgf := E.contiguous P' h1 h2 hg12 hf.1 hl hr
  have hwf : E.SameGroup P' w wf := E.sameGroup_trans P' hg1 hgf
  apply h kf wf hf
  have hw : w ∈ E.Lset := hkw.2.1
  have hwfL : wf ∈ E.Lset := hf.1.2.1
  rw [E.twoAnchor_iff P' hwfL, ← E.sameGroup_anchors P' hwf, ← E.twoAnchor_iff P' hw]
  exact htw

 

 
structure Hyp where
  hT : P'.IsTutte
  hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩
  keep : Option ℕ
  hkeep : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0
  wantS : Prop
  wantE : Prop
  hS : wantS → E.StartOK P'
  hE : wantE → E.EndOK P'
  hcS : wantS → ∀ k0 ∈ keep, ∀ k w, E.First 0 k w → ¬ E.StrictIn P' w k0
  hcE : wantE → ∀ k0 ∈ keep, ∀ k w, E.Last k w → ¬ E.StrictIn P' w k0
  hcSE : wantS → wantE → ∀ k w k' w', E.First 0 k w → E.Last k' w' → ¬ E.SameGroup P' w w'

variable {E P'}

 
def PieceOK (H : E.Hyp P') (σ : ℕ) (T : List V) : Prop :=
  E.D.Γ.IsPathFT T (E.qi σ) (E.qi (E.nextSplit P' σ)) ∧
  (∀ x ∈ T, x ∈ E.Reg P' σ ∨ x = E.qi σ ∨ x = E.qi (E.nextSplit P' σ)) ∧
  (∀ k0 ∈ H.keep, σ < k0 → k0 < E.nextSplit P' σ → E.qi k0 ∈ T) ∧
  E.LGood (E.Reg P' σ) (E.Anc P' σ) T ∧
  (H.wantS → (E.Anc P' σ = ∅ ∨ ∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1) →
    E.LSeg (E.Reg P' σ) (E.Anc P' σ) T ⟨m - 1, by have := E.hm; omega⟩) ∧
  (H.wantE → (E.Anc P' σ = ∅ ∨ ∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1) →
    E.LSeg (E.Reg P' σ) (E.Anc P' σ) T ⟨m + 1, by omega⟩)

 
lemma anc_sub_anchors {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {w : V}
    (hw : E.GroupPiece P' σ w) : E.Anc P' σ ⊆ E.anchors P' w := by
  intro p hp
  obtain ⟨k, w', hkw', hg', hp'⟩ := E.anc_groupPiece P' hσ hlt hp
  rw [E.sameGroup_anchors P' (E.groupPiece_unique P' hσ hlt hw hg')]
  exact hp'

lemma piece_exists (H : E.Hyp P') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) :
    ∃ T, PieceOK H σ T := by
  have S := E.setup P' H.hC hσ hlt
  have hcard := E.anc_card P' H.hC hσ hlt
  
  by_cases c1 : H.wantS ∧ (∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1) ∧
      (E.Anc P' σ).card = 1
  · obtain ⟨hwS, ⟨s1, w1, hf, hg⟩, h1⟩ := c1
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h1
    rw [hr] at S
    obtain ⟨T, hT, hTm, hTg, hTs⟩ := E.local_start S
    refine ⟨T, hT, hTm, ?_, by rw [hr]; exact hTg, fun _ _ => by rw [hr]; exact hTs, ?_⟩
    · intro k0 hk0 h1' h2'
      exact absurd (E.strictIn_of_groupPiece P' hσ hlt hg ⟨h1', h2'⟩) (H.hcS hwS k0 hk0 s1 w1 hf)
    · intro hwE hc
      exfalso
      rcases hc with hc | ⟨t1, w2, hl, hg2⟩
      · rw [hc] at h1; simp at h1
      · exact H.hcSE hwS hwE s1 w1 t1 w2 hf hl (E.groupPiece_unique P' hσ hlt hg hg2)
  by_cases c2 : H.wantE ∧ (∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1) ∧
      (E.Anc P' σ).card = 1
  · obtain ⟨hwE, ⟨t1, w1, hl, hg⟩, h1⟩ := c2
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h1
    rw [hr] at S
    obtain ⟨T, hT, hTm, hTg, hTs⟩ := E.local_end S
    refine ⟨T, hT, hTm, ?_, by rw [hr]; exact hTg, ?_, fun _ _ => by rw [hr]; exact hTs⟩
    · intro k0 hk0 h1' h2'
      exact absurd (E.strictIn_of_groupPiece P' hσ hlt hg ⟨h1', h2'⟩) (H.hcE hwE k0 hk0 t1 w1 hl)
    · intro hwS hc
      exfalso
      rcases hc with hc | hc
      · rw [hc] at h1; simp at h1
      · exact c1 ⟨hwS, hc, h1⟩
  
  set kp : Option ℕ := if ∃ k0 ∈ H.keep, σ < k0 ∧ k0 < E.nextSplit P' σ then H.keep else none
    with hkp
  have hkp' : ∀ k ∈ kp, σ < k ∧ k < E.nextSplit P' σ ∧ (E.Anc P' σ).card ≤ 1 := by
    intro k hk
    rw [hkp] at hk
    split_ifs at hk with hc
    · obtain ⟨k0, hk0, hb⟩ := hc
      have hkk : k = k0 := by
        rw [hk] at hk0; exact (Option.some_injective _ hk0).symm ▸ rfl
      subst hkk
      refine ⟨hb.1, hb.2, ?_⟩
      by_contra h2
      exact E.anc_two_not_keep P' hσ hlt (by omega) hb (H.hkeep k hk0).2
    · simp at hk
  obtain ⟨T, hT, hTm, hTk, hTg, hTs⟩ := E.local_main S kp hkp'
  refine ⟨T, hT, hTm, ?_, hTg, ?_, ?_⟩
  · intro k0 hk0 h1 h2
    apply hTk k0
    rw [hkp, if_pos ⟨k0, hk0, h1, h2⟩]
    exact hk0
  · intro hwS hc
    rcases hc with hc | ⟨s1, w1, hf, hg⟩
    · exact (hTs hc).1
    · by_cases h0 : E.Anc P' σ = ∅
      · exact (hTs h0).1
      exfalso
      have hpos : 0 < (E.Anc P' σ).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
      rcases (show (E.Anc P' σ).card = 1 ∨ (E.Anc P' σ).card = 2 by omega) with h1 | h2
      · exact c1 ⟨hwS, ⟨s1, w1, hf, hg⟩, h1⟩
      · have hsub := anc_sub_anchors hσ hlt hg
        have h2' : 2 ≤ (E.anchors P' w1).card := h2 ▸ Finset.card_le_card hsub
        exact (H.hS hwS).2 s1 w1 hf ((E.twoAnchor_iff P' hf.1.2.1).2 h2')
  · intro hwE hc
    rcases hc with hc | ⟨t1, w1, hl, hg⟩
    · exact (hTs hc).2
    · by_cases h0 : E.Anc P' σ = ∅
      · exact (hTs h0).2
      exfalso
      have hpos : 0 < (E.Anc P' σ).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
      rcases (show (E.Anc P' σ).card = 1 ∨ (E.Anc P' σ).card = 2 by omega) with h1 | h2
      · exact c2 ⟨hwE, ⟨t1, w1, hl, hg⟩, h1⟩
      · have hsub := anc_sub_anchors hσ hlt hg
        have h2' : 2 ≤ (E.anchors P' w1).card := h2 ▸ Finset.card_le_card hsub
        exact (H.hE hwE).2 t1 w1 hl ((E.twoAnchor_iff P' hl.1.2.1).2 h2')


 

 
def Built (H : E.Hyp P') (p : ℕ) (R : List V) : Prop :=
  E.D.Γ.IsPathFT R (E.qi p) (E.qi (E.Q.length - 1)) ∧
  (∀ x ∈ R, (∃ j, p ≤ j ∧ E.Split P' j ∧ x = E.qi j) ∨
    (∃ σ, p ≤ σ ∧ E.Split P' σ ∧ σ < E.Q.length - 1 ∧ x ∈ E.Reg P' σ)) ∧
  (∀ j, p ≤ j → E.Split P' j → E.qi j ∈ R) ∧
  (∀ σ, p ≤ σ → E.Split P' σ → σ < E.Q.length - 1 →
    ∃ T, PieceOK H σ T ∧ ∀ x ∈ E.Reg P' σ, (x ∈ T ↔ x ∈ R))

lemma bd_qi {j : ℕ} (hj : E.Split P' j) : E.Bd P' (E.qi j) := Or.inr ⟨j, hj, rfl⟩

lemma mem_tail_of_head {l : List V} {a x : V} (hh : l.head? = some a) (hx : x ∈ l) (hne : x ≠ a) :
    x ∈ l.tail := by
  cases l with
  | nil => simp at hx
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases List.mem_cons.1 hx with h | h
    · exact absurd h hne
    · exact h

lemma build (H : E.Hyp P') :
    ∀ d p, E.Q.length - 1 - p = d → E.Split P' p → ∃ R, Built H p R := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hd hp
  have hpl : p < E.Q.length := hp.1
  by_cases hpe : p = E.Q.length - 1
  · subst hpe
    refine ⟨[E.qi (E.Q.length - 1)], E.D.Γ.isPathFT_singleton (E.qi_verts (by omega)), ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      exact Or.inl ⟨_, le_rfl, E.split_last P', hx⟩
    · intro j hj hjs
      have := hjs.1
      have hje : j = E.Q.length - 1 := by omega
      subst hje; simp
    · intro σ hσ _ hσl
      omega
  have hplt : p < E.Q.length - 1 := by omega
  obtain ⟨hpp', hsp', hbetween⟩ := E.nextSplit_spec P' hplt
  set p' := E.nextSplit P' p with hp'
  have hp'l : p' < E.Q.length := hsp'.1
  obtain ⟨R', hR'p, hR'm, hR's, hR'c⟩ := ih (E.Q.length - 1 - p') (by omega) p' rfl hsp'
  obtain ⟨T, hT⟩ := piece_exists H hp hplt
  have hT0 := hT
  obtain ⟨hTp, hTm, -, -, -, -⟩ := hT0
  
  have hTR' : ∀ z, z ∈ T → z ∈ R' → z = E.qi p' := by
    intro z hzT hzR
    rcases hTm z hzT with hz | hz | hz
    · exfalso
      rcases hR'm z hzR with ⟨j, -, hj, rfl⟩ | ⟨σ, hσ, hσs, hσl, hzσ⟩
      · exact E.reg_not_bd P' hz (bd_qi hj)
      · exact E.reg_disjoint P' hp hσs hplt hσl (by omega) hz hzσ
    · exfalso
      subst hz
      rcases hR'm _ hzR with ⟨j, hj1, hj, hj2⟩ | ⟨σ, hσ, hσs, hσl, hzσ⟩
      · have := E.qi_inj hpl hj.1 hj2
        omega
      · exact E.reg_not_bd P' hzσ (bd_qi hp)
    · exact hz
  have hR'head : R'.head? = some (E.qi p') := hR'p.2.1
  have hmemR : ∀ x, x ∈ T ++ R'.tail ↔ x ∈ T ∨ x ∈ R'.tail := fun x => List.mem_append
  refine ⟨T ++ R'.tail, E.D.Γ.isPathFT_append hTp hR'p hTR', ?_, ?_, ?_⟩
  · intro x hx
    rcases (hmemR x).1 hx with hx | hx
    · rcases hTm x hx with h | h | h
      · exact Or.inr ⟨p, le_rfl, hp, hplt, h⟩
      · exact Or.inl ⟨p, le_rfl, hp, h⟩
      · exact Or.inl ⟨p', hpp'.le, hsp', h⟩
    · rcases hR'm x (List.mem_of_mem_tail hx) with ⟨j, hj1, hj2, hj3⟩ | ⟨σ, hσ1, hσ2, hσ3, hσ4⟩
      · exact Or.inl ⟨j, by omega, hj2, hj3⟩
      · exact Or.inr ⟨σ, by omega, hσ2, hσ3, hσ4⟩
  · intro j hj hjs
    rcases Nat.eq_or_lt_of_le hj with hj | hj
    · subst hj
      exact (hmemR _).2 (Or.inl hTp.first_mem)
    · have hpj : p' ≤ j := E.nextSplit_le P' hj hjs
      rcases Nat.eq_or_lt_of_le hpj with hpj | hpj
      · rw [← hpj]
        exact (hmemR _).2 (Or.inl hTp.last_mem)
      · refine (hmemR _).2 (Or.inr (mem_tail_of_head hR'head (hR's j hpj.le hjs) ?_))
        intro h
        have := E.qi_inj hjs.1 hp'l h
        omega
  · intro σ hσ hσs hσl
    rcases Nat.eq_or_lt_of_le hσ with hσ | hσ
    · subst hσ
      refine ⟨T, hT, fun x hx => ⟨fun h => (hmemR x).2 (Or.inl h), fun h => ?_⟩⟩
      rcases (hmemR x).1 h with h | h
      · exact h
      · exfalso
        rcases hR'm x (List.mem_of_mem_tail h) with ⟨j, -, hj, rfl⟩ | ⟨σ', hσ', hσs', hσl', hxσ'⟩
        · exact E.reg_not_bd P' hx (bd_qi hj)
        · exact E.reg_disjoint P' hσs hσs' hσl hσl' (by omega) hx hxσ'
    · have hpσ : p' ≤ σ := E.nextSplit_le P' hσ hσs
      obtain ⟨T', hT', hT'R⟩ := hR'c σ hpσ hσs hσl
      refine ⟨T', hT', fun x hx => ?_⟩
      rw [hT'R x hx]
      constructor
      · intro h
        refine (hmemR x).2 (Or.inr (mem_tail_of_head hR'head h ?_))
        rintro rfl
        exact E.reg_not_bd P' hx (bd_qi hsp')
      · intro h
        rcases (hmemR x).1 h with h | h
        · exfalso
          rcases hTm x h with h' | h' | h'
          · exact E.reg_disjoint P' hp hσs hplt hσl (by omega) h' hx
          · subst h'; exact E.reg_not_bd P' hx (bd_qi hp)
          · subst h'; exact E.reg_not_bd P' hx (bd_qi hsp')
        · exact List.mem_of_mem_tail h


 

variable (P')

 
def newPath (Q' : List V) (i : Fin (m + 2)) : List V :=
  if h : (i : ℕ) < m then P'.path ⟨i, h⟩ else if (i : ℕ) = m then Q' else Q'.reverse

lemma newPath_lt (Q' : List V) (i : Fin m) :
    newPath (E := E) P' Q' (Fin.castLE (by omega) i) = P'.path i := by
  simp [newPath, i.isLt]

lemma newPath_m (Q' : List V) : newPath (E := E) P' Q' ⟨m, by omega⟩ = Q' := by
  simp [newPath]

lemma newPath_m1 (Q' : List V) : newPath (E := E) P' Q' ⟨m + 1, by omega⟩ = Q'.reverse := by
  simp [newPath]

lemma mem_path_sel {i : Fin m} {x : V} (hx : x ∈ P'.path i) : x ∈ P'.sel :=
  (E.mem_sel P').2 ⟨i, hx⟩

 
def newLink (Q' : List V)
    (hQ' : E.D.Γ.IsPathFT Q' (E.D.t ⟨m, by omega⟩) (E.D.t ⟨m + 1, by omega⟩))
    (hω : E.D.ω ∉ Q') (hsel : ∀ x ∈ Q', x ∉ P'.sel) : E.D.Linkage π'.extendLast where
  path := newPath (E := E) P' Q'
  isPath i := by
    obtain ⟨i, hi⟩ := i
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, newPath_lt, Pairing.extendLast_lt]
      exact E.path_isPathFT P' ⟨i, h⟩
    · by_cases h' : i = m
      · subst h'
        rw [newPath_m, Pairing.extendLast_m]
        exact hQ'
      · have e : i = m + 1 := by omega
        subst e
        rw [newPath_m1, Pairing.extendLast_m1]
        exact hQ'.reverse
  symm i := by
    obtain ⟨i, hi⟩ := i
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, Pairing.extendLast_lt, newPath_lt, newPath_lt]
      exact P'.symm _
    · by_cases h' : i = m
      · subst h'
        rw [Pairing.extendLast_m, newPath_m, newPath_m1]
      · have e : i = m + 1 := by omega
        subst e
        rw [Pairing.extendLast_m1, newPath_m, newPath_m1, List.reverse_reverse]
  avoid i := by
    obtain ⟨i, hi⟩ := i
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, newPath_lt]
      exact P'.avoid _
    · by_cases h' : i = m
      · subst h'; rw [newPath_m]; exact hω
      · have e : i = m + 1 := by omega
        subst e; rw [newPath_m1]; simpa using hω
  disj i j h1 h2 := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    
    have hdisjQ : ∀ (a : Fin m) (l : List V), (∀ x ∈ l, x ∈ Q') → List.Disjoint (P'.path a) l := by
      intro a l hl x hx1 hx2
      exact hsel x (hl x hx2) (mem_path_sel P' hx1)
    by_cases hi' : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, hi'⟩ : Fin m) := Fin.ext rfl
      by_cases hj' : j < m
      · have e2 : (⟨j, hj⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨j, hj'⟩ : Fin m) := Fin.ext rfl
        rw [e1, e2, newPath_lt, newPath_lt]
        apply P'.disj
        · intro h; apply h1; rw [e1, e2, h]
        · intro h; apply h2; rw [e1, Pairing.extendLast_lt, e2, h]
      · rw [e1, newPath_lt]
        apply hdisjQ
        intro x hx
        by_cases hjm : j = m
        · subst hjm; rw [newPath_m] at hx; exact hx
        · have e : j = m + 1 := by omega
          subst e; rw [newPath_m1] at hx; exact List.mem_reverse.1 hx
    · by_cases hj' : j < m
      · have e2 : (⟨j, hj⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨j, hj'⟩ : Fin m) := Fin.ext rfl
        rw [e2, newPath_lt]
        apply List.Disjoint.symm
        apply hdisjQ
        intro x hx
        by_cases him : i = m
        · subst him; rw [newPath_m] at hx; exact hx
        · have e : i = m + 1 := by omega
          subst e; rw [newPath_m1] at hx; exact List.mem_reverse.1 hx
      · exfalso
        have hji : j ≠ i := fun h => h1 (Fin.ext h)
        by_cases him : i = m
        · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = ⟨m, by omega⟩ := Fin.ext him
          rw [e1, Pairing.extendLast_m] at h2
          have hj2 : j ≠ m + 1 := fun h => h2 (Fin.ext h)
          omega
        · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
            Fin.ext (show i = m + 1 by omega)
          rw [e1, Pairing.extendLast_m1] at h2
          have hj2 : j ≠ m := fun h => h2 (Fin.ext h)
          omega

lemma newLink_path (Q' : List V) hQ' hω hsel (i : Fin (m + 2)) :
    (newLink (E := E) P' Q' hQ' hω hsel).path i = newPath (E := E) P' Q' i := rfl

lemma mem_newLink_sel (Q' : List V) hQ' hω hsel {x : V} :
    x ∈ (newLink (E := E) P' Q' hQ' hω hsel).sel ↔ x ∈ P'.sel ∨ x ∈ Q' := by
  simp only [PDisc.Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    newLink_path]
  constructor
  · rintro ⟨⟨i, hi⟩, hx⟩
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, newPath_lt] at hx
      exact Or.inl ⟨⟨i, h⟩, hx⟩
    · by_cases h' : i = m
      · subst h'; rw [newPath_m] at hx; exact Or.inr hx
      · have e : i = m + 1 := by omega
        subst e; rw [newPath_m1] at hx; exact Or.inr (List.mem_reverse.1 hx)
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := hx
      exact ⟨Fin.castLE (by omega) i, by rw [newPath_lt]; exact hi⟩
    · exact ⟨⟨m, by omega⟩, by rw [newPath_m]; exact hx⟩

lemma mem_newLink_S (Q' : List V) hQ' hω hsel {x : V} :
    x ∈ (newLink (E := E) P' Q' hQ' hω hsel).S ↔ x = E.D.ω ∨ x ∈ P'.sel ∨ x ∈ Q' := by
  simp only [PDisc.Linkage.S, Finset.mem_insert, mem_newLink_sel]


 

section global

 
noncomputable def gS (Q' : List V) : Finset V := insert E.D.ω (P'.sel ∪ Q'.toFinset)

variable {P'} {H : E.Hyp P'} {Q' : List V}

lemma mem_gS {x : V} : x ∈ gS P' Q' ↔ x = E.D.ω ∨ x ∈ P'.sel ∨ x ∈ Q' := by
  simp [gS]

lemma built_mem (hB : Built H 0 Q') {x : V} (hx : x ∈ Q') :
    (∃ j, E.Split P' j ∧ x = E.qi j) ∨
      (∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ x ∈ E.Reg P' σ) := by
  rcases hB.2.1 x hx with ⟨j, -, hj, h⟩ | ⟨σ, -, h1, h2, h3⟩
  · exact Or.inl ⟨j, hj, h⟩
  · exact Or.inr ⟨σ, h1, h2, h3⟩

lemma built_split (hB : Built H 0 Q') {j : ℕ} (hj : E.Split P' j) : E.qi j ∈ Q' :=
  hB.2.2.1 j (Nat.zero_le _) hj

lemma built_not_bd_sel (hB : Built H 0 Q') {x : V} (hx : x ∈ Q') : x ∉ P'.S := by
  rcases built_mem hB hx with ⟨j, hj, rfl⟩ | ⟨σ, -, -, h⟩
  · intro h
    rw [E.S_eq P', Finset.mem_insert] at h
    rcases h with h | h
    · exact E.qi_ne_ω hj.1 h
    · exact E.Lset_not_Q (E.sel_sub_Lset P' h) (E.qi_mem hj.1)
  · exact E.reg_not_S P' h

lemma built_not_sel (hB : Built H 0 Q') {x : V} (hx : x ∈ Q') : x ∉ P'.sel := fun h =>
  built_not_bd_sel hB hx (by rw [E.S_eq P']; exact Finset.mem_insert_of_mem h)

lemma built_not_ω (hB : Built H 0 Q') : E.D.ω ∉ Q' := fun h =>
  built_not_bd_sel hB h (by rw [E.S_eq P']; exact Finset.mem_insert_self _ _)

lemma built_path (hB : Built H 0 Q') :
    E.D.Γ.IsPathFT Q' (E.D.t ⟨m, by omega⟩) (E.D.t ⟨m + 1, by omega⟩) := by
  have h := hB.1
  rw [E.qi_zero, E.qi_last] at h
  exact h

lemma bd_gS (hB : Built H 0 Q') {x : V} (hx : E.Bd P' x) : x ∈ gS P' Q' := by
  rw [mem_gS]
  rcases hx with hx | ⟨j, hj, rfl⟩
  · rw [E.S_eq P', Finset.mem_insert] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (built_split hB hj))

lemma reg_gS {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : x ∈ gS P' Q' ↔ x ∈ Q' := by
  rw [mem_gS]
  constructor
  · rintro (h | h | h)
    · exact absurd (by rw [E.S_eq P', h]; exact Finset.mem_insert_self _ _) (E.reg_not_S P' hx)
    · exact absurd (by rw [E.S_eq P']; exact Finset.mem_insert_of_mem h) (E.reg_not_S P' hx)
    · exact h
  · exact fun h => Or.inr (Or.inr h)

 
lemma built_piece (hB : Built H 0 Q') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) :
    (∀ k0 ∈ H.keep, σ < k0 → k0 < E.nextSplit P' σ → E.qi k0 ∈ Q') ∧
    E.LGood (E.Reg P' σ) (E.Anc P' σ) Q' ∧
    (H.wantS → (E.Anc P' σ = ∅ ∨ ∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1) →
      E.LSeg (E.Reg P' σ) (E.Anc P' σ) Q' ⟨m - 1, by have := E.hm; omega⟩) ∧
    (H.wantE → (E.Anc P' σ = ∅ ∨ ∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1) →
      E.LSeg (E.Reg P' σ) (E.Anc P' σ) Q' ⟨m + 1, by omega⟩) := by
  obtain ⟨T, ⟨hTp, hTm, hTk, hTg, hTS, hTE⟩, hTR⟩ := hB.2.2.2 σ (Nat.zero_le _) hσ hlt
  have hσ' := (E.nextSplit_spec P' hlt).2.1
  have hN : ∀ z ∈ E.Reg P' σ, ∀ p, E.D.Γ.adj z p → p ∉ E.Reg P' σ → (p ∈ T ↔ p ∈ Q') := by
    intro z hz p hzp hpR
    rcases E.reg_closed P' hσ hlt hz hzp with h | h | h | h
    · exact absurd h hpR
    · subst h; exact ⟨fun _ => built_split hB hσ, fun _ => hTp.first_mem⟩
    · subst h; exact ⟨fun _ => built_split hB hσ', fun _ => hTp.last_mem⟩
    · have hps : p ∈ P'.sel := (Finset.mem_filter.1 h).1
      constructor
      · intro hp
        exfalso
        rcases hTm p hp with h' | h' | h'
        · exact hpR h'
        · exact E.Lset_not_Q (E.sel_sub_Lset P' hps) (h' ▸ E.qi_mem hσ.1)
        · exact E.Lset_not_Q (E.sel_sub_Lset P' hps) (h' ▸ E.qi_mem hσ'.1)
      · intro hp; exact absurd hps (built_not_sel hB hp)
  refine ⟨fun k0 hk0 h1 h2 => (hTR _ (E.Q_reg P' hσ hlt ⟨h1, h2⟩)).1 (hTk k0 hk0 h1 h2),
    lgood_congr hTR hN hTg, fun a b => lseg_congr hTR hN (hTS a b),
    fun a b => lseg_congr hTR hN (hTE a b)⟩

 
lemma reg_comp (hB : Built H 0 Q') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    {u : V} (hu : u ∈ E.Reg P' σ) (huS : u ∉ gS P' Q') {z : V} :
    z ∈ E.D.Γ.comp (gS P' Q') u ↔ z ∈ E.LComp (E.Reg P' σ) Q' u := by
  have huQ : u ∉ Q' := fun h => huS ((reg_gS hu).2 h)
  rw [PGraph.mem_comp]
  constructor
  · rintro ⟨hz, hr⟩
    have key : ∀ y, E.D.Γ.ReachIn ↑(E.D.Γ.verts \ gS P' Q') u y →
        y ∈ E.Reg P' σ ∧ y ∉ Q' ∧ E.D.Γ.ReachIn {x | x ∈ E.Reg P' σ ∧ x ∉ Q'} u y := by
      intro y hy
      induction hy with
      | refl => exact ⟨hu, huQ, Relation.ReflTransGen.refl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hb1, hb2, hb3⟩ := ih
        have hcS : c ∉ gS P' Q' := (Finset.mem_sdiff.1 hbc.2.2).2
        have hcR : c ∈ E.Reg P' σ := by
          rcases E.reg_closed P' hσ hlt hb1 hbc.1 with h | h | h | h
          · exact h
          · exact absurd (h ▸ bd_gS hB (bd_qi hσ)) hcS
          · exact absurd (h ▸ bd_gS hB (bd_qi (E.nextSplit_spec P' hlt).2.1)) hcS
          · exact absurd (mem_gS.2 (Or.inr (Or.inl (Finset.mem_filter.1 h).1))) hcS
        have hcQ : c ∉ Q' := fun h => hcS ((reg_gS hcR).2 h)
        exact ⟨hcR, hcQ, hb3.tail ⟨hbc.1, ⟨hb1, hb2⟩, ⟨hcR, hcQ⟩⟩⟩
    obtain ⟨h1, h2, h3⟩ := key z hr
    exact ⟨h1, h2, h3⟩
  · rintro ⟨hz1, hz2, hz3⟩
    refine ⟨Finset.mem_sdiff.2 ⟨E.mem_reg_verts P' hz1, fun h => hz2 ((reg_gS hz1).1 h)⟩, ?_⟩
    refine E.D.Γ.reachIn_mono ?_ hz3
    rintro x ⟨hx1, hx2⟩
    exact Finset.mem_sdiff.2 ⟨E.mem_reg_verts P' hx1, fun h => hx2 ((reg_gS hx1).1 h)⟩

lemma reg_att (hB : Built H 0 Q') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    {u : V} (hu : u ∈ E.Reg P' σ) (huS : u ∉ gS P' Q') :
    E.D.Γ.att (gS P' Q') u = E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' u := by
  ext p
  rw [PGraph.mem_att]
  simp only [LAtt, Finset.mem_filter, Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    have hw' := (reg_comp hB hσ hlt hu huS).1 hw
    refine ⟨?_, w, hw', hwp⟩
    rcases E.reg_closed P' hσ hlt hw'.1 hwp with h | h | h | h
    · exact Or.inl ((reg_gS h).1 hpS)
    · exact Or.inl (h ▸ built_split hB hσ)
    · exact Or.inl (h ▸ built_split hB (E.nextSplit_spec P' hlt).2.1)
    · exact Or.inr h
  · rintro ⟨hp, z, hz, hzp⟩
    refine ⟨?_, z, (reg_comp hB hσ hlt hu huS).2 hz, hzp⟩
    rcases hp with hp | hp
    · exact mem_gS.2 (Or.inr (Or.inr hp))
    · exact mem_gS.2 (Or.inr (Or.inl (Finset.mem_filter.1 hp).1))

 
lemma comp_no_reg (hB : Built H 0 Q') {u : V}
    (hu : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {z : V}
    (hz : z ∈ E.D.Γ.comp (gS P' Q') u) :
    ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → z ∉ E.Reg P' σ := by
  intro σ hσ hlt hzσ
  have hr := (PGraph.mem_comp _).1 (E.D.Γ.mem_comp_symm hz)
  apply hu σ hσ hlt
  refine E.reg_reach P' hzσ (E.D.Γ.reachIn_mono ?_ hr.2)
  intro x hx hbd
  exact (Finset.mem_sdiff.1 hx).2 (bd_gS hB hbd)

 
lemma qcomp_no_sel (hB : Built H 0 Q') {u z p : V} (hz : z ∈ E.D.Γ.comp (gS P' Q') u)
    (hzQ : z ∈ E.Q) (hp : p ∈ E.D.Γ.att (gS P' Q') u) : p ∉ P'.sel := by
  intro hps
  obtain ⟨-, w, hw, hwp⟩ := (PGraph.mem_att _).1 hp
  obtain ⟨i, l, hl, hlsel, -⟩ := E.exists_route P' hps E.D.ω (fun h => E.ω_not_mem_sel P' (h ▸ hps))
  have hsep := E.D.seg_separate (a := ⟨m, by omega⟩) (c := ⟨m + 1, by omega⟩)
    (by simp [Fin.lt_def]) (built_path hB) (built_not_ω hB)
    (j := ⟨m, by omega⟩) (j' := Fin.castLE (by omega) i) ⟨le_rfl, by simp [Fin.lt_def]⟩
    (Or.inr (by simp [Fin.lt_def])) ((E.mem_seg_m).2 hzQ) (E.D.t_mem_seg _)
    (fun h => (Finset.mem_sdiff.1 ((PGraph.mem_comp _).1 hz).1).2
      (mem_gS.2 (Or.inr (Or.inr h))))
    (fun h => built_not_sel hB h (E.t_mem_sel P' i))
  apply hsep
  
  have hA : ∀ x, x ∈ E.D.Γ.verts \ gS P' Q' → x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q' := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    refine ⟨hx1, fun h => hx2 (mem_gS.2 (Or.inl h)), fun h => hx2 (mem_gS.2 (Or.inr (Or.inr h)))⟩
  have hsel' : ∀ x ∈ P'.sel, x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q' := fun x hx =>
    ⟨E.Lset_verts (E.sel_sub_Lset P' hx), E.Lset_ne_ω (E.sel_sub_Lset P' hx), fun h => built_not_sel hB h hx⟩
  have h1 : E.D.Γ.ReachIn {x | x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q'} z w := by
    have := E.D.Γ.reachIn_of_mem_comp hz hw
    refine E.D.Γ.reachIn_mono ?_ this
    intro x hx
    exact hA x ((PGraph.mem_comp _).1 hx).1
  have h2 : E.D.Γ.ReachIn {x | x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q'} p
      (E.D.t (Fin.castLE (by omega) i)) :=
    hl.reachIn (fun x hx => hsel' x (hlsel x hx))
  have hwA := hA w ((PGraph.mem_comp _).1 hw).1
  exact (h1.tail ⟨hwp, hwA, hsel' p hps⟩).trans h2

end global


 

section outside

variable {P'} {H : E.Hyp P'} {Q' : List V}

lemma seed_mem_reg {σ : ℕ} {x : V} (hs : E.Seed P' σ x) (hx : x ∈ E.D.Γ.verts)
    (hbd : ¬ E.Bd P' x) : x ∈ E.Reg P' σ :=
  Finset.mem_filter.2 ⟨hx, hbd, x, hs, Relation.ReflTransGen.refl⟩

lemma groupPiece_of_sameGroup {σ : ℕ} {w w' : V} (h : E.GroupPiece P' σ w)
    (hg : E.SameGroup P' w w') : E.GroupPiece P' σ w' := by
  obtain ⟨⟨k1, w1, h1, g1, hk1⟩, ⟨k2, w2, h2, g2, hk2⟩⟩ := h
  exact ⟨⟨k1, w1, h1, E.sameGroup_trans P' (E.sameGroup_symm P' hg) g1, hk1⟩,
    ⟨k2, w2, h2, E.sameGroup_trans P' (E.sameGroup_symm P' hg) g2, hk2⟩⟩

 
lemma OComp_reach {u x : V} (hx : x ∈ E.OComp P' u) :
    E.D.Γ.ReachIn {z | z ∈ E.OComp P' u} u x := by
  obtain ⟨-, -, hr⟩ := hx
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    refine ih.tail ⟨hbc.1, ?_, ?_⟩
    · exact ⟨hbc.2.1.1, hbc.2.1.2, hab⟩
    · exact ⟨hbc.2.2.1, hbc.2.2.2, hab.tail hbc⟩

lemma OComp_not_bd {u x : V} (hx : x ∈ E.OComp P' u) : ¬ E.Bd P' x := by
  rintro (h | ⟨j, hj, rfl⟩)
  · rw [E.S_eq P', Finset.mem_insert] at h
    rcases h with h | h
    · exact E.Lset_ne_ω hx.1 h
    · exact hx.2.1 h
  · exact E.Lset_not_Q hx.1 (E.qi_mem hj.1)

lemma OComp_sameGroup {u x y : V} (hx : x ∈ E.OComp P' u) (hy : y ∈ E.OComp P' u) :
    E.SameGroup P' x y := by
  have hu : u ∈ E.Lset := by
    by_contra h
    obtain ⟨hxL, -, hr⟩ := id hx
    rcases Relation.ReflTransGen.cases_head hr with h' | ⟨c, hc, -⟩
    · exact h (h' ▸ hxL)
    · exact h hc.2.1.1
  have hus : u ∉ P'.sel := by
    by_contra h
    obtain ⟨-, hxs, hr⟩ := id hx
    rcases Relation.ReflTransGen.cases_head hr with h' | ⟨c, hc, -⟩
    · exact hxs (h' ▸ h)
    · exact hc.2.1.2 h
  exact E.sameGroup_trans P' (E.sameGroup_symm P' (E.sameGroup_of_OComp P' hu hus hx))
    (E.sameGroup_of_OComp P' hu hus hy)

 
lemma X_comp (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {z : V}
    (hz : z ∈ E.D.Γ.comp (gS P' Q') u) : E.IsX z := by
  have hr := ((PGraph.mem_comp _).1 hz).2
  have key : ∀ y, E.D.Γ.ReachIn ↑(E.D.Γ.verts \ gS P' Q') u y → E.IsX y := by
    intro y hy
    induction hy with
    | refl => exact hu
    | @tail b c hab hbc ih =>
      rcases E.IsX_adj ih hbc.1 with h | h
      · exact h
      · exfalso
        obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 h
        have hcS := (Finset.mem_sdiff.1 hbc.2.2).2
        by_cases hs : E.Split P' j
        · exact hcS (mem_gS.2 (Or.inr (Or.inr (built_split hB hs))))
        · obtain ⟨σ, hσ, hlt, hmem⟩ := E.Q_mem_some_reg P' hj hs
          have hc : E.qi j ∈ E.D.Γ.comp (gS P' Q') u :=
            (PGraph.mem_comp _).2 ⟨hbc.2.2, hab.tail hbc⟩
          exact comp_no_reg hB hnr hc σ hσ hlt hmem
  exact key z hr

 
lemma X_att (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {p : V}
    (hp : p ∈ E.D.Γ.att (gS P' Q') u) :
    ∃ j w, E.Split P' j ∧ p = E.qi j ∧ w ∈ E.D.Γ.comp (gS P' Q') u ∧ E.D.Γ.adj w (E.qi j) := by
  obtain ⟨hpS, w, hw, hwp⟩ := (PGraph.mem_att _).1 hp
  have hwX := X_comp hB hu hnr hw
  have hwS : w ∉ gS P' Q' := (Finset.mem_sdiff.1 ((PGraph.mem_comp _).1 hw).1).2
  
  have hnreg : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → p ∉ E.Reg P' σ := by
    intro σ hσ hlt hpσ
    have hwσ : w ∈ E.Reg P' σ :=
      E.reg_step P' hpσ (E.D.Γ.adj_symm hwp) (fun hb => hwS (bd_gS hB hb))
    exact comp_no_reg hB hnr hw σ hσ hlt hwσ
  rcases E.IsX_adj hwX hwp with h | h
  · exfalso
    rcases mem_gS.1 hpS with h' | h' | h'
    · exact h.2.1 h'
    · exact h.2.2.2 (E.sel_sub_Lset P' h')
    · rcases built_mem hB h' with ⟨j, hj, rfl⟩ | ⟨σ, hσ, hlt, hσm⟩
      · exact h.2.2.1 (E.qi_mem hj.1)
      · exact hnreg σ hσ hlt hσm
  · obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 h
    by_cases hs : E.Split P' j
    · exact ⟨j, w, hs, rfl, hw, hwp⟩
    · exfalso
      obtain ⟨σ, hσ, hlt, hmem⟩ := E.Q_mem_some_reg P' hj hs
      exact hnreg σ hσ hlt hmem

 
lemma X_no_three (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {j1 j2 j3 : ℕ} {w1 w3 : V}
    (h12 : j1 < j2) (h23 : j2 < j3) (hj3 : j3 < E.Q.length) (hs2 : E.Split P' j2)
    (hw1 : w1 ∈ E.D.Γ.comp (gS P' Q') u) (hw3 : w3 ∈ E.D.Γ.comp (gS P' Q') u)
    (a1 : E.D.Γ.adj w1 (E.qi j1)) (a3 : E.D.Γ.adj w3 (E.qi j3)) : False := by
  obtain ⟨-, h2⟩ := hs2
  rcases h2 with h2 | h2 | ⟨w, hw, -⟩
  · omega
  · omega
  · have hr : E.D.Γ.ReachIn {x | E.IsX x} w1 w3 := by
      refine E.D.Γ.reachIn_mono ?_ (E.D.Γ.reachIn_of_mem_comp hw1 hw3)
      intro x hx
      exact X_comp hB hu hnr hx
    exact E.noStraddleX ⟨h12, h23⟩ hj3 (X_comp hB hu hnr hw1) (X_comp hB hu hnr hw3)
      (E.D.Γ.adj_symm a1) (E.D.Γ.adj_symm a3) hr hw

lemma X_att_card (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) :
    (E.D.Γ.att (gS P' Q') u).card ≤ 2 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ :=
    Finset.two_lt_card.1 (show 2 < (E.D.Γ.att (gS P' Q') u).card by omega)
  obtain ⟨ja, wa, hsa, rfl, hwa, aa⟩ := X_att hB hu hnr ha
  obtain ⟨jb, wb, hsb, rfl, hwb, ab⟩ := X_att hB hu hnr hb
  obtain ⟨jc, wc, hsc, rfl, hwc, ac⟩ := X_att hB hu hnr hc'
  have hna : ja ≠ jb := fun h => hab (h ▸ rfl)
  have hnb : ja ≠ jc := fun h => hac (h ▸ rfl)
  have hnc : jb ≠ jc := fun h => hbc (h ▸ rfl)
  have la := hsa.1
  have lb := hsb.1
  have lc := hsc.1
  rcases lt_trichotomy ja jb with h1 | h1 | h1 <;> rcases lt_trichotomy jb jc with h2 | h2 | h2 <;>
    rcases lt_trichotomy ja jc with h3 | h3 | h3
  all_goals first
    | omega
    | exact X_no_three hB hu hnr h1 h2 lc hsb hwa hwc aa ac
    | exact X_no_three hB hu hnr h2 h1 la hsb hwc hwa ac aa
    | exact X_no_three hB hu hnr h3 (show jc < jb by omega) lb hsc hwa hwb aa ab
    | exact X_no_three hB hu hnr (show jb < jc by omega) (show jc < ja by omega) la hsc hwb hwa ab aa
    | exact X_no_three hB hu hnr (show jb < ja by omega) h3 lc hsa hwb hwc ab ac
    | exact X_no_three hB hu hnr (show jc < ja by omega) (show ja < jb by omega) lb hsa hwc hwb ac ab

 
lemma L_comp (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Lset) (huS : u ∉ gS P' Q')
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {z : V}
    (hz : z ∈ E.D.Γ.comp (gS P' Q') u) : z ∈ E.OComp P' u := by
  have hus : u ∉ P'.sel := fun h => huS (mem_gS.2 (Or.inr (Or.inl h)))
  have hr := ((PGraph.mem_comp _).1 hz).2
  have key : ∀ y, E.D.Γ.ReachIn ↑(E.D.Γ.verts \ gS P' Q') u y → y ∈ E.OComp P' u := by
    intro y hy
    induction hy with
    | refl => exact E.self_mem_OComp P' hu hus
    | @tail b c hab hbc ih =>
      have hcS := (Finset.mem_sdiff.1 hbc.2.2).2
      rcases E.OComp_adj P' ih hbc.1 with h | h | h
      · exact h
      · exact absurd (mem_gS.2 (Or.inr (Or.inl h))) hcS
      · exfalso
        obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 h
        by_cases hs : E.Split P' j
        · exact hcS (mem_gS.2 (Or.inr (Or.inr (built_split hB hs))))
        · obtain ⟨σ, hσ, hlt, hmem⟩ := E.Q_mem_some_reg P' hj hs
          have hc : E.qi j ∈ E.D.Γ.comp (gS P' Q') u :=
            (PGraph.mem_comp _).2 ⟨hbc.2.2, hab.tail hbc⟩
          exact comp_no_reg hB hnr hc σ hσ hlt hmem
  exact key z hr

lemma L_reg_contra {u y : V} (hy : y ∈ E.OComp P' u) {σ : ℕ} (hyσ : y ∈ E.Reg P' σ)
    (hnr : u ∉ E.Reg P' σ) : False := by
  apply hnr
  have h1 := OComp_reach hy
  have h2 : E.D.Γ.ReachIn {z | ¬ E.Bd P' z} y u := by
    refine E.D.Γ.reachIn_mono ?_ (E.D.Γ.reachIn_symm h1)
    intro x hx
    exact OComp_not_bd hx
  exact E.reg_reach P' hyσ h2

 
lemma L_att (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Lset) (huS : u ∉ gS P' Q')
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {p : V}
    (hp : p ∈ E.D.Γ.att (gS P' Q') u) :
    p ∈ E.anchors P' u ∨ ∃ k w, E.AttEdge k w ∧ w ∈ E.OComp P' u ∧ p = E.qi k := by
  have hus : u ∉ P'.sel := fun h => huS (mem_gS.2 (Or.inr (Or.inl h)))
  obtain ⟨hpS, w, hw, hwp⟩ := (PGraph.mem_att _).1 hp
  have hwO := L_comp hB hu huS hnr hw
  rcases E.OComp_adj P' hwO hwp with h | h | h
  · exfalso
    rcases mem_gS.1 hpS with h' | h' | h'
    · exact E.Lset_ne_ω h.1 h'
    · exact h.2.1 h'
    · rcases built_mem hB h' with ⟨j, hj, rfl⟩ | ⟨σ, hσ, hlt, hσm⟩
      · exact E.Lset_not_Q h.1 (E.qi_mem hj.1)
      · exact L_reg_contra h hσm (hnr σ hσ hlt)
  · left
    exact (E.mem_anchors P' hu hus).2 ⟨h, w, hwO, hwp⟩
  · right
    obtain ⟨k, hk, rfl⟩ := (E.mem_Q).1 h
    exact ⟨k, w, ⟨hk, hwO.1, E.D.Γ.adj_symm hwp⟩, hwO, rfl⟩

 
lemma L_degenerate {u : V} (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ)
    {k : ℕ} {y : V} (hk : E.AttEdge k y) (hy : y ∈ E.OComp P' u) {k' : ℕ} {w' : V}
    (hk' : E.AttEdge k' w') (hg : E.SameGroup P' y w') : k' = k := by
  by_contra hne
  have hys : y ∉ P'.sel := hy.2.1
  obtain ⟨σ, hσ, hlt, hgp⟩ : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ E.GroupPiece P' σ y := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨σ, hσ, hlt, hgp⟩ := E.exists_groupPiece P' hk' hk (E.sameGroup_symm P' hg) h
      exact ⟨σ, hσ, hlt, groupPiece_of_sameGroup hgp (E.sameGroup_symm P' hg)⟩
    · exact E.exists_groupPiece P' hk hk' hg h
  have hyσ : y ∈ E.Reg P' σ :=
    seed_mem_reg (Or.inr ⟨hys, ⟨k, hk⟩, hgp⟩) (E.Lset_verts hy.1) (OComp_not_bd hy)
  exact L_reg_contra hy hyσ (hnr σ hσ hlt)

lemma L_att_card (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Lset) (huS : u ∉ gS P' Q')
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) :
    (E.D.Γ.att (gS P' Q') u).card ≤ (E.anchors P' u).card ∨
    ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' u ∧
      (E.D.Γ.att (gS P' Q') u).card ≤ (E.anchors P' u).card + 1 := by
  by_cases hex : ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' u
  · obtain ⟨k, y, hk, hy⟩ := hex
    right
    refine ⟨k, y, hk, hy, ?_⟩
    have hsub : E.D.Γ.att (gS P' Q') u ⊆ insert (E.qi k) (E.anchors P' u) := by
      intro p hp
      rcases L_att hB hu huS hnr hp with h | ⟨k', w', hk', hw', rfl⟩
      · exact Finset.mem_insert_of_mem h
      · have := L_degenerate hnr hk hy hk' (OComp_sameGroup hy hw')
        subst this
        exact Finset.mem_insert_self _ _
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · left
    apply Finset.card_le_card
    intro p hp
    rcases L_att hB hu huS hnr hp with h | ⟨k', w', hk', hw', rfl⟩
    · exact h
    · exact absurd ⟨k', w', hk', hw'⟩ hex

end outside


 

section mainProof

variable {P'}

lemma gS_eq (Q' : List V) hQ' hω hsel : (newLink P' Q' hQ' hω hsel).S = gS P' Q' := by
  ext x
  rw [mem_newLink_S, mem_gS]

 
lemma Q_not_gS_reg {H : E.Hyp P'} {Q' : List V} (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Q)
    (huS : u ∉ gS P' Q') : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ := by
  obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 hu
  by_cases hs : E.Split P' j
  · exact absurd (mem_gS.2 (Or.inr (Or.inr (built_split hB hs)))) huS
  · exact E.Q_mem_some_reg P' hj hs

 
lemma exists_first0 {k : ℕ} {w : V} (h : E.AttEdge k w) : ∃ s1 w1, E.First 0 s1 w1 :=
  E.exists_first ⟨k, w, h, Nat.zero_le _⟩

theorem main (H : E.Hyp P') :
    ∃ L : E.D.Linkage π'.extendLast,
      (∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i) ∧
      (∀ x ∈ L.path ⟨m, by omega⟩, x ∈ E.Q ∨ x ∉ E.Lset ∨
        (x ∉ P'.sel ∧ ∃ w ∈ E.old.Γ.comp P'.S x, ∃ q ∈ E.Q, E.D.Γ.adj w q)) ∧
      L.IsTutte ∧ L.Ctrl ⟨m, by omega⟩ ∧
      (∀ k0 ∈ H.keep, E.qi k0 ∈ L.path ⟨m, by omega⟩) ∧
      (H.wantS → L.Ctrl ⟨m - 1, by have := E.hm; omega⟩) ∧
      (H.wantE → L.Ctrl ⟨m + 1, by omega⟩) := by
  obtain ⟨Q', hB⟩ := E.build H (E.Q.length - 1 - 0) 0 rfl (E.split_zero P')
  set L := newLink P' Q' (built_path hB) (built_not_ω hB) (fun x hx => built_not_sel hB hx)
    with hL
  have hS : L.S = gS P' Q' := gS_eq _ _ _ _
  have hpm : L.path ⟨m, by omega⟩ = Q' := newPath_m P' Q'
  
  have hregatt : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → ∀ u ∈ E.Reg P' σ,
      u ∉ gS P' Q' → E.D.Γ.att (gS P' Q') u = E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' u :=
    fun σ hσ hlt u hu huS => reg_att hB hσ hlt hu huS
  
  have hnreg_cases : ∀ u ∈ E.D.Γ.verts \ gS P' Q',
      (∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) →
      (u ∈ E.Lset ∧ u ∉ P'.sel) ∨ E.IsX u := by
    intro u hu hnr
    obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.1 hu
    rcases E.vert_cases hu1 with h | h | h | h
    · exact absurd (mem_gS.2 (Or.inl h)) hu2
    · obtain ⟨σ, hσ, hlt, hm⟩ := Q_not_gS_reg hB h hu2
      exact absurd hm (hnr σ hσ hlt)
    · exact Or.inl ⟨h, fun h' => hu2 (mem_gS.2 (Or.inr (Or.inl h')))⟩
    · exact Or.inr h
  refine ⟨L, fun i => newPath_lt P' Q' i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro x hx
    rw [hpm] at hx
    rcases built_mem hB hx with ⟨j, hj, rfl⟩ | ⟨σ, hσ, hlt, hxσ⟩
    · exact Or.inl (E.qi_mem hj.1)
    · by_cases hL' : x ∈ E.Lset
      · obtain ⟨hxs, -, k, y, hky, hy⟩ := E.reg_L P' hσ hlt hxσ hL'
        refine Or.inr (Or.inr ⟨hxs, y, (E.mem_old_comp P' hL' hxs).2 hy, E.qi k,
          E.qi_mem hky.1, E.D.Γ.adj_symm hky.2.2⟩)
      · exact Or.inr (Or.inl hL')
  · 
    show E.D.Γ.IsTutte L.S
    rw [hS]
    intro u hu
    by_cases hr : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ
    · obtain ⟨σ, hσ, hlt, huσ⟩ := hr
      have huS := (Finset.mem_sdiff.1 hu).2
      rw [hregatt σ hσ hlt u huσ huS]
      exact ((built_piece hB hσ hlt).2.1 u huσ (fun h => huS ((reg_gS huσ).2 h))).1
    · push_neg at hr
      have hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ := hr
      rcases hnreg_cases u hu hnr with ⟨hL', hus⟩ | hX
      · rcases L_att_card hB hL' (Finset.mem_sdiff.1 hu).2 hnr with h | ⟨k, y, hky, hy, h⟩
        · exact h.trans (E.anchors_card_le_three P' H.hT hL')
        · have h2 := E.anchors_card_le_two P' H.hC hky
          rw [← E.anchors_eq_of_mem P' hy] at h
          omega
      · exact (X_att_card hB hX hnr).trans (by norm_num)
  · 
    show E.D.Γ.Controls L.S (E.D.seg ⟨m, by omega⟩)
    rw [hS]
    rintro u hu ⟨w, hw, hwseg⟩
    have hwQ := (E.mem_seg_m).1 hwseg
    have hwS : w ∉ gS P' Q' := (Finset.mem_sdiff.1 ((PGraph.mem_comp _).1 hw).1).2
    obtain ⟨σ, hσ, hlt, hwσ⟩ := Q_not_gS_reg hB hwQ hwS
    rw [← E.D.Γ.att_eq_of_mem hw]
    have hw' : w ∈ E.D.Γ.comp (gS P' Q') w :=
      E.D.Γ.mem_comp_self ((PGraph.mem_comp _).1 hw).1
    rw [hregatt σ hσ hlt w hwσ hwS]
    have hwQ' : w ∉ Q' := fun h => hwS ((reg_gS hwσ).2 h)
    have hg := ((built_piece hB hσ hlt).2.1 w hwσ hwQ').2
      ⟨w, (reg_comp hB hσ hlt hwσ hwS).1 hw', hwQ⟩
    have heq : (E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' w).filter (· ∈ Q') =
        E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' w := by
      apply Finset.filter_true_of_mem
      intro p hp
      have hp' : p ∈ E.D.Γ.att (gS P' Q') w := by rw [hregatt σ hσ hlt w hwσ hwS]; exact hp
      have hns := qcomp_no_sel hB hw' hwQ hp'
      rcases Finset.mem_union.1 (Finset.mem_filter.1 hp).1 with h | h
      · exact List.mem_toFinset.1 h
      · exact absurd (Finset.mem_filter.1 h).1 hns
    rw [heq] at hg
    exact hg
  · 
    intro k0 hk0
    rw [hpm]
    have hk0l := (H.hkeep k0 hk0).1
    by_cases hs : E.Split P' k0
    · exact built_split hB hs
    · obtain ⟨σ, hσ, hlt, hm⟩ := E.Q_mem_some_reg P' hk0l hs
      obtain ⟨j, hj1, hj2, hj3⟩ := E.reg_Q P' hσ hlt hm (E.qi_mem hk0l)
      have := E.qi_inj (by have := (E.nextSplit_spec P' hlt).2.1.1; omega) hk0l hj3
      subst this
      exact (built_piece hB hσ hlt).1 j hk0 hj1 hj2
  · 
    intro hwS
    show E.D.Γ.Controls L.S (E.D.seg ⟨m - 1, by have := E.hm; omega⟩)
    rw [hS]
    rintro u hu ⟨z, hz, hzseg⟩
    have huS := (Finset.mem_sdiff.1 hu).2
    by_cases hr : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ
    · obtain ⟨σ, hσ, hlt, huσ⟩ := hr
      rw [hregatt σ hσ hlt u huσ huS]
      have huQ : u ∉ Q' := fun h => huS ((reg_gS huσ).2 h)
      have hzL := (reg_comp hB hσ hlt huσ huS).1 hz
      by_cases hc : E.Anc P' σ = ∅ ∨ ∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1
      · exact (built_piece hB hσ hlt).2.2.1 hwS hc u huσ huQ ⟨z, hzL, hzseg⟩
      · exfalso
        push_neg at hc
        obtain ⟨⟨p, hp⟩, hng⟩ := hc
        obtain ⟨k, w, hkw, -, -⟩ := E.anc_groupPiece P' hσ hlt hp
        obtain ⟨s1, w1, hf⟩ := exists_first0 hkw
        have hge := E.first_le_of_anc P' hf hσ hlt ⟨p, hp⟩
        obtain ⟨z0, hz0, hr0⟩ := E.reg_late P' hf hσ hlt hge (hng s1 w1 hf) hzL.1
        exact E.startSide P' hf ((H.hS hwS).2 s1 w1 hf) hzseg hz0 hr0
    · push_neg at hr
      have hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ := hr
      rcases hnreg_cases u hu hnr with ⟨hL', hus⟩ | hX
      · have hzO := L_comp hB hL' huS hnr hz
        rcases L_att_card hB hL' huS hnr with h | ⟨k, y, hky, hy, h⟩
        · 
          refine h.trans ?_
          have hzs : z ∉ P'.sel := hzO.2.1
          have hzold := E.mem_old_seg_of_seg hzO.1 hzseg
          have hctl := H.hC z (by
            rw [E.old_verts]
            exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
              by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩)
            ⟨z, E.old.Γ.mem_comp_self (by
              rw [E.old_verts]
              exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
                by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩),
              hzold⟩
          have ha : E.anchors P' z = E.old.Γ.att P'.S z := by
            simp only [anchors, if_neg hzs]
          rw [← E.anchors_eq_of_mem P' hzO, ha]
          exact hctl
        · obtain ⟨s1, w1, hf⟩ := exists_first0 hky
          by_cases hg : E.SameGroup P' w1 y
          · have h1 : ¬ 2 ≤ (E.anchors P' w1).card := fun h2 =>
              (H.hS hwS).2 s1 w1 hf ((E.twoAnchor_iff P' hf.1.2.1).2 h2)
            rw [← E.anchors_eq_of_mem P' hy, ← E.sameGroup_anchors P' hg] at h
            omega
          · exfalso
            refine E.startSide P' hf ((H.hS hwS).2 s1 w1 hf) hzseg (z := y)
              (Or.inr ⟨k, hky, hy.2.1, hg⟩) ?_
            have h1 : E.D.Γ.ReachIn {x | x ∈ E.OComp P' u} y z :=
              (E.D.Γ.reachIn_symm (OComp_reach hy)).trans (OComp_reach hzO)
            refine E.D.Γ.reachIn_mono ?_ h1
            intro x hx
            refine ⟨fun j _ h => E.Lset_not_Q hx.1 (h ▸ E.qi_mem ?_), hx.2.1, E.Lset_ne_ω hx.1,
              fun h => hg (E.sameGroup_trans P' h (OComp_sameGroup hx hy))⟩
            by_contra hj
            have : E.qi j = E.D.ω := by
              unfold ExtData.qi; exact List.getD_eq_default _ _ (by omega)
            exact E.Lset_ne_ω hx.1 (h.trans this)
      · exact X_att_card hB hX hnr
  · 
    intro hwE
    show E.D.Γ.Controls L.S (E.D.seg ⟨m + 1, by omega⟩)
    rw [hS]
    rintro u hu ⟨z, hz, hzseg⟩
    have huS := (Finset.mem_sdiff.1 hu).2
    by_cases hr : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ
    · obtain ⟨σ, hσ, hlt, huσ⟩ := hr
      rw [hregatt σ hσ hlt u huσ huS]
      have huQ : u ∉ Q' := fun h => huS ((reg_gS huσ).2 h)
      have hzL := (reg_comp hB hσ hlt huσ huS).1 hz
      by_cases hc : E.Anc P' σ = ∅ ∨ ∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1
      · exact (built_piece hB hσ hlt).2.2.2 hwE hc u huσ huQ ⟨z, hzL, hzseg⟩
      · exfalso
        push_neg at hc
        obtain ⟨⟨p, hp⟩, hng⟩ := hc
        obtain ⟨k, w, hkw, -, -⟩ := E.anc_groupPiece P' hσ hlt hp
        obtain ⟨t1, w1, hl⟩ := E.exists_last ⟨k, w, hkw⟩
        have hle := E.le_last_of_anc P' hl hσ hlt ⟨p, hp⟩
        obtain ⟨z0, hz0, hr0⟩ := E.reg_early P' hl hσ hlt hle (hng t1 w1 hl) hzL.1
        exact E.endSide P' hl ((H.hE hwE).2 t1 w1 hl) hzseg hz0 hr0
    · push_neg at hr
      have hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ := hr
      rcases hnreg_cases u hu hnr with ⟨hL', hus⟩ | hX
      · have hzO := L_comp hB hL' huS hnr hz
        rcases L_att_card hB hL' huS hnr with h | ⟨k, y, hky, hy, h⟩
        · refine h.trans ?_
          have hzs : z ∉ P'.sel := hzO.2.1
          have hzold := E.mem_old_seg_of_seg' hzO.1 hzseg
          have hctl := H.hC z (by
            rw [E.old_verts]
            exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
              by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩)
            ⟨z, E.old.Γ.mem_comp_self (by
              rw [E.old_verts]
              exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
                by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩),
              hzold⟩
          have ha : E.anchors P' z = E.old.Γ.att P'.S z := by
            simp only [anchors, if_neg hzs]
          rw [← E.anchors_eq_of_mem P' hzO, ha]
          exact hctl
        · obtain ⟨t1, w1, hl⟩ := E.exists_last ⟨k, y, hky⟩
          by_cases hg : E.SameGroup P' w1 y
          · have h1 : ¬ 2 ≤ (E.anchors P' w1).card := fun h2 =>
              (H.hE hwE).2 t1 w1 hl ((E.twoAnchor_iff P' hl.1.2.1).2 h2)
            rw [← E.anchors_eq_of_mem P' hy, ← E.sameGroup_anchors P' hg] at h
            omega
          · exfalso
            refine E.endSide P' hl ((H.hE hwE).2 t1 w1 hl) hzseg (z := y)
              (Or.inr ⟨k, hky, hy.2.1, hg⟩) ?_
            have h1 : E.D.Γ.ReachIn {x | x ∈ E.OComp P' u} y z :=
              (E.D.Γ.reachIn_symm (OComp_reach hy)).trans (OComp_reach hzO)
            refine E.D.Γ.reachIn_mono ?_ h1
            intro x hx
            refine ⟨fun j _ hj h => E.Lset_not_Q hx.1 (h ▸ E.qi_mem hj), hx.2.1, E.Lset_ne_ω hx.1,
              fun h => hg (E.sameGroup_trans P' h (OComp_sameGroup hx hy))⟩
      · exact X_att_card hB hX hnr

end mainProof

end ExtData

end GNW
end Source_DiscExtendGlue

section Source_TorusCylDisc
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

 
structure CylDisc (CA : CylArc S) where
  m' : ℕ
  c : Fin (m' + 1) → D
  Kk : ℕ
  e1 : ℕ
  e2 : ℕ
  he1 : e1 ≤ 1
  he2 : e2 ≤ 1
  hn : m' + 1 = 2 * Kk + e1 + e2
  hcv : Injective fun i => CA.disc.vert (c i)
  B : CA.disc.Face
  hB : ∀ i, CA.disc.cornerFace (c i) = B
  hseg : ∀ i, CA.disc.FirstHit c (CA.disc.σ (c i)) (i + 1)
   
  term_split : ∀ i, CA.Split (c i)
   
  split : ∀ d, CA.Split d → ∃ j : Fin (m' + 1), CA.disc.vert d = CA.disc.vert (c (-j))
   
  high : ∀ j : Fin (m' + 1), j.val < Kk → ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → CA.High d
   
  high_all : ∀ j : Fin (m' + 1), j.val < Kk → ∀ d, M.vert d = M.vert (c (-j)) → CA.High d →
    CA.disc.vert d = CA.disc.vert (c (-j))
   
  low : ∀ j : Fin (m' + 1), Kk + e1 ≤ j.val → j.val < 2 * Kk + e1 →
    ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → CA.Low d
   
  low_all : ∀ j : Fin (m' + 1), Kk + e1 ≤ j.val → j.val < 2 * Kk + e1 →
    ∀ d, M.vert d = M.vert (c (-j)) → CA.Low d → CA.disc.vert d = CA.disc.vert (c (-j))
   
  mixed : ∀ j : Fin (m' + 1), (Kk ≤ j.val ∧ j.val < Kk + e1) ∨ 2 * Kk + e1 ≤ j.val →
    ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → ¬ CA.High d ∧ ¬ CA.Low d
   
  high_ex : ∀ d, CA.Split d → ∃ d', M.vert d' = M.vert d ∧ CA.High d'
  low_ex : ∀ d, CA.Split d → ∃ d', M.vert d' = M.vert d ∧ CA.Low d'
   
  face : ∀ z, CA.disc.face z ≠ B → ∀ w, CA.disc.face w = CA.disc.face z ↔ M.face w = M.face z
   
  hN : m' + 1 = CA.N
  hKk : Kk = CA.Kk
  he1eq : e1 = CA.eE
  he2eq : e2 = CA.eS
  c_eq : ∀ j : Fin (m' + 1), c (-j) = CA.ee j.val

 
private lemma mod_cases3 {N A : ℕ} (hN : 0 < N) (hA : A ≤ 2 * N) :
    (A % N = A ∧ A < N) ∨ (A % N = A - N ∧ N ≤ A ∧ A < 2 * N) ∨ (A % N = 0 ∧ A = 2 * N) := by
  rcases Nat.lt_or_ge A N with h1 | h1
  · exact Or.inl ⟨Nat.mod_eq_of_lt h1, h1⟩
  rcases Nat.lt_or_ge A (2 * N) with h2 | h2
  · refine Or.inr (Or.inl ⟨?_, h1, h2⟩)
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  · refine Or.inr (Or.inr ⟨?_, by omega⟩)
    rw [show A = N * 2 by omega, Nat.mul_mod_right]

namespace CylArc

variable (CA : CylArc S)

lemma two_le_N : 2 ≤ CA.N := by
  unfold N; omega

lemma r0_le_N : CA.r0 ≤ CA.N := by
  have := CA.eS_le
  have := CA.two_le_N
  unfold r0; split_ifs <;> omega

 
noncomputable def idx (i : ℕ) : ℕ := (CA.r0 + (CA.N - i)) % CA.N

lemma idx_lt (i : ℕ) : CA.idx i < CA.N := Nat.mod_lt _ (by have := CA.two_le_N; omega)

lemma idx_inj {i i' : ℕ} (hi : i < CA.N) (hi' : i' < CA.N) (h : CA.idx i = CA.idx i') : i = i' := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx at h
  rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
    ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i')) (by omega) (by omega) with
    ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega

 
lemma idx_succ {i : ℕ} (hi : i < CA.N) :
    (CA.idx i = CA.idx ((i + 1) % CA.N) + 1) ∨
      (CA.idx i = 0 ∧ CA.idx ((i + 1) % CA.N) = CA.N - 1) := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx
  rcases Nat.lt_or_ge (i + 1) CA.N with hi1 | hi1
  · rw [Nat.mod_eq_of_lt hi1]
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
      ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - (i + 1))) (by omega) (by omega) with
      ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
  · rw [show i + 1 = CA.N by omega, Nat.mod_self]
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
      ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - 0)) (by omega) (by omega) with
      ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega

 
lemma idx_neg {j : ℕ} (hj : j < CA.N) : CA.idx ((CA.N - j) % CA.N) = (CA.r0 + j) % CA.N := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_zero, Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (show CA.N - j < CA.N by omega), show CA.N - (CA.N - j) = j by omega]

lemma exists_idx {s : ℕ} (hs : s < CA.N) : ∃ j < CA.N, (CA.r0 + j) % CA.N = s := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  refine ⟨(s + CA.N - CA.r0) % CA.N, Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.add_mod_mod, show CA.r0 + (s + CA.N - CA.r0) = s + CA.N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hs]

 
lemma firstHit_of_next {m' : ℕ} {c : Fin (m' + 1) → D}
    (hc : ∀ j, CA.IsCutC (c j)) {x : D} {j : Fin (m' + 1)} (h : CA.Next x (c j)) :
    CA.disc.FirstHit c (CA.disc.σ x) j := by
  obtain ⟨t, ht, hmin⟩ := h
  refine ⟨t, ht, fun k hk j' hk' => hmin k hk ?_⟩
  have : M.α ((CA.disc.φ ^ k) (CA.disc.σ x)) = c j' := by
    rw [show CA.disc.α = M.α from rfl] at hk'
    rw [hk', M.α_α]
  rw [this]; exact hc j'

end CylArc

 
theorem CylArc.exists_cylDisc (hS : S.IsSimple) (CA : CylArc S) : Nonempty (CylDisc CA) := by
  classical
  have hN2 := CA.two_le_N
  have hNeq := CA.N_eq
  have hN1 : CA.N - 1 + 1 = CA.N := by omega
  
  let c : Fin (CA.N - 1 + 1) → D := fun i => CA.w (CA.idx i.val)
  have hcut : ∀ i, CA.IsCutC (c i) := fun i => CA.w_isCut hS (CA.idx_lt _)
  
  have hneg : ∀ j : Fin (CA.N - 1 + 1), c (-j) = CA.ee j.val := by
    intro j
    have hj : j.val < CA.N := by have := j.isLt; omega
    show CA.w (CA.idx (-j).val) = CA.w ((CA.r0 + j.val) % CA.N)
    have hv : ((-j : Fin (CA.N - 1 + 1)) : ℕ) = (CA.N - j.val) % CA.N := by
      rw [Fin.coe_neg]; congr 1 <;> omega
    rw [hv, CA.idx_neg hj]
  refine ⟨
    { m' := CA.N - 1
      c := c
      Kk := CA.Kk
      e1 := CA.eE
      e2 := CA.eS
      he1 := CA.eE_le
      he2 := CA.eS_le
      hn := by omega
      hcv := ?_
      B := CA.disc.cornerFace (CA.arc.inC 0)
      hB := fun i => CA.disc_cornerFace_of_cut hS (hcut i)
      hseg := ?_
      term_split := fun i => CA.split_of_cut hS (hcut i)
      split := ?_
      high := ?_
      high_all := ?_
      low := ?_
      low_all := ?_
      mixed := ?_
      high_ex := fun d hd => CA.high_ex hS hd
      low_ex := fun d hd => CA.low_ex hS hd
      face := fun z hz w => CA.disc_face_of_ne hS hz w
      hN := hN1
      hKk := rfl
      he1eq := rfl
      he2eq := rfl
      c_eq := hneg }⟩
  · intro i i' h
    have h1 := CA.cut_inj hS (hcut i) (hcut i') h
    have hi : i.val < CA.N := by have := i.isLt; omega
    have hi' : i'.val < CA.N := by have := i'.isLt; omega
    exact Fin.ext (CA.idx_inj hi hi' (CA.w_inj hS (CA.idx_lt _) (CA.idx_lt _) h1))
  · intro i
    apply CA.firstHit_of_next hcut
    have hi : i.val < CA.N := by have := i.isLt; omega
    have hval : (i + 1).val = (i.val + 1) % CA.N := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]; congr 1 <;> omega
    show CA.Next (CA.w (CA.idx i.val)) (CA.w (CA.idx (i + 1).val))
    rw [hval]
    rcases CA.idx_succ hi with h | ⟨h1, h2⟩
    · rw [h]; exact CA.next_w hS (by rw [← h]; exact CA.idx_lt _)
    · rw [h1, h2]; exact CA.next_w_wrap hS
  · intro d hd
    obtain ⟨x, hx, hdx⟩ := CA.exists_cut_of_split hS hd
    obtain ⟨s, hs, rfl⟩ := CA.exists_w hS hx
    obtain ⟨j, hj, hjs⟩ := CA.exists_idx hs
    refine ⟨⟨j, by omega⟩, ?_⟩
    rw [hneg]
    show CA.disc.vert d = CA.disc.vert (CA.w ((CA.r0 + j) % CA.N))
    rw [hjs]; exact hdx
  · intro j hj d hd
    rw [hneg] at hd
    exact (CA.ee_high hS hj).1 d hd
  · intro j hj d hd hH
    rw [hneg] at hd ⊢
    exact (CA.ee_high hS hj).2 d hd hH
  · intro j hj1 hj2 d hd
    rw [hneg] at hd
    exact (CA.ee_low hS hj1 hj2).1 d hd
  · intro j hj1 hj2 d hd hL
    rw [hneg] at hd ⊢
    exact (CA.ee_low hS hj1 hj2).2 d hd hL
  · intro j hj d hd
    rw [hneg] at hd
    have hjN : j.val < CA.N := by have := j.isLt; omega
    rcases hj with ⟨h1, h2⟩ | h1
    · exact CA.ee_mixed1 hS h1 h2 d hd
    · exact CA.ee_mixed2 hS h1 hjN d hd

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
noncomputable def K (hMs : M.IsSimple) (hZ : S.cut.IsSphere) : Disc (CA.disc.addApex CD.m' CD.c) :=
  CA.disc.apexDisc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg

lemma stripNat_lt' (j : Fin (CD.m' + 1)) : stripNat CD.Kk CD.e1 j < CD.m' + 1 := by
  have h1 := j.isLt
  have hn := CD.hn
  have h2 := stripNat_lt (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j.val) (by omega)
  omega

 
def pairing : Pairing (CD.m' + 1) where
  π j := ⟨stripNat CD.Kk CD.e1 j, CD.stripNat_lt' j⟩
  invol j := by
    apply Fin.ext
    have h1 := j.isLt
    have hn := CD.hn
    exact stripNat_stripNat (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j.val) (by omega)

end CylDisc

end GNW.CMap
end Source_TorusCylDisc

section Source_TorusSixLevelQ
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 

lemma sl_eq_of_dvd {a b N : ℤ} (h : N ∣ a - b) (ha0 : 0 ≤ a) (ha : a < N) (hb0 : 0 ≤ b)
    (hb : b < N) : a = b := by
  obtain ⟨c, hc⟩ := h
  have h1 : c < 1 := by
    by_contra h'
    push_neg at h'
    nlinarith
  have h2 : -1 < c := by
    by_contra h'
    push_neg at h'
    nlinarith
  have : c = 0 := by omega
  subst this
  linarith

lemma sl_not_dvd_one {N : ℤ} (hN : 2 ≤ N) : ¬ N ∣ 1 := fun h => by
  have := Int.le_of_dvd one_pos h
  omega

lemma sl_sIdx_eq_iff {n : ℕ} {k l : ℤ} : sIdx n k = sIdx n l ↔ ((n : ℤ) + 1) ∣ k - l := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val, sIdx_val]
  constructor
  · intro h
    exact (Int.ModEq.dvd (show l ≡ k [ZMOD ((n : ℤ) + 1)] from h.symm))
  · intro h
    exact (Int.modEq_iff_dvd.2 h).symm

lemma sl_sIdx_fin {n : ℕ} (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val]
  have := i.isLt
  exact Int.emod_eq_of_lt (by omega) (by omega)

namespace SixData

variable (E : SixData τ)

 
def idx (k : ℤ) : ℕ := (k % ((E.n : ℤ) + 1)).toNat

lemma idx_cast (k : ℤ) : ((E.idx k : ℕ) : ℤ) = k % ((E.n : ℤ) + 1) := by
  unfold idx
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma idx_lt (k : ℤ) : E.idx k < E.n + 1 := by
  have h1 := E.idx_cast k
  have h2 : k % ((E.n : ℤ) + 1) < (E.n : ℤ) + 1 := Int.emod_lt_of_pos _ (by omega)
  omega

lemma dvd_sub_idx (k : ℤ) : ((E.n : ℤ) + 1) ∣ k - (E.idx k : ℤ) := by
  rw [E.idx_cast]
  have := Int.emod_add_mul_ediv k ((E.n : ℤ) + 1)
  exact ⟨k / ((E.n : ℤ) + 1), by linarith⟩

lemma idx_of_lt {i : ℕ} (hi : i < E.n + 1) : E.idx (i : ℤ) = i := by
  have h1 := E.idx_cast (i : ℤ)
  have h2 : (i : ℤ) % ((E.n : ℤ) + 1) = i := Int.emod_eq_of_lt (by omega) (by omega)
  omega

lemma idx_congr {k l : ℤ} (h : ((E.n : ℤ) + 1) ∣ k - l) : E.idx k = E.idx l := by
  have h1 := E.idx_cast k
  have h2 := E.idx_cast l
  have h3 : k % ((E.n : ℤ) + 1) = l % ((E.n : ℤ) + 1) := (Int.modEq_iff_dvd.2 h).symm
  omega

lemma eq_of_dvd_lt {i j : ℕ} (hi : i < E.n + 1) (hj : j < E.n + 1)
    (h : ((E.n : ℤ) + 1) ∣ (i : ℤ) - j) : i = j := by
  have := sl_eq_of_dvd h (by omega) (by omega) (by omega) (by omega)
  omega

lemma sv_eq_iff_dvd {k l : ℤ} : E.sv k = E.sv l ↔ ((E.n : ℤ) + 1) ∣ k - l := by
  constructor
  · intro h
    exact sl_sIdx_eq_iff.1 (E.hS.1 h)
  · intro h
    show E.S.vertex _ = E.S.vertex _
    rw [sl_sIdx_eq_iff.2 h]

lemma q_vertex_eq_sv (i : Fin (E.n + 1)) : E.S.vertex i = E.sv ((i : ℕ) : ℤ) := by
  show E.S.vertex i = E.S.vertex (sIdx E.n _)
  rw [sl_sIdx_fin]

 

section Path

variable {E} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {m : ℤ → ℕ} {e : ℤ → ℕ → D}
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
include hτ hZ he

 
lemma path_vert_S {r : ℤ} {t : ℕ} (ht : t < m r) {k : ℤ} (hk : M.vert (e r t) = E.sv k) :
    t = 0 ∧ ((E.n : ℤ) + 1) ∣ r - k := by
  have hmem := (he r).mem t ht
  by_cases hsec : e r t ∈ E.S.sector (sIdx E.n k)
  · have hd := E.lay_sector hτ hZ hsec (Or.inl hmem)
    refine ⟨((he r).vert_eq_x_iff ht).1 (hk.trans ((E.sv_eq_iff_dvd).2 ?_)), hd⟩
    rw [← neg_sub]; exact (dvd_neg).2 hd
  · have hd := E.lay_R hτ hZ hk hsec (Or.inl hmem)
    exfalso
    apply (he r).ne_y t ht
    rw [hk]
    apply (E.sv_eq_iff_dvd).2
    have : k - (r - 1) = -(r - (k + 1)) := by ring
    rw [this]; exact (dvd_neg).2 hd

 
lemma path_head_S {r : ℤ} {t : ℕ} (ht : t < m r) {k : ℤ} (hk : M.head (e r t) = E.sv k) :
    t + 1 = m r ∧ ((E.n : ℤ) + 1) ∣ r - 1 - k := by
  have hmem : M.α (M.α (e r t)) ∈ E.Lay r := by rw [M.α_α']; exact (he r).mem t ht
  have hk' : M.vert (M.α (e r t)) = E.sv k := hk
  by_cases hsec : M.α (e r t) ∈ E.S.sector (sIdx E.n k)
  · have hd := E.lay_sector hτ hZ hsec (Or.inr hmem)
    exfalso
    apply (he r).head_ne_x ht
    rw [hk]
    apply (E.sv_eq_iff_dvd).2
    rw [← neg_sub]; exact (dvd_neg).2 hd
  · have hd := E.lay_R hτ hZ hk' hsec (Or.inr hmem)
    have hy : M.head (e r t) = E.sv (r - 1) := by
      rw [hk]
      apply (E.sv_eq_iff_dvd).2
      have : k - (r - 1) = -(r - (k + 1)) := by ring
      rw [this]; exact (dvd_neg).2 hd
    refine ⟨((he r).head_eq_y_iff ht).1 hy, ?_⟩
    have : r - 1 - k = r - (k + 1) := by ring
    rw [this]; exact hd

 
lemma path_zero_sector (r : ℤ) : e r 0 ∈ E.S.sector (sIdx E.n r) := by
  by_contra hsec
  have hd := E.lay_R hτ hZ (he r).start hsec (Or.inl ((he r).mem 0 (he r).pos))
  apply sl_not_dvd_one E.N_two
  have : r - (r + 1) = -1 := by ring
  rw [this] at hd
  exact (dvd_neg).1 hd

 
lemma path_last_not_sector (r : ℤ) :
    M.α (e r (m r - 1)) ∉ E.S.sector (sIdx E.n (r - 1)) := by
  intro hsec
  have hmem : M.α (M.α (e r (m r - 1))) ∈ E.Lay r := by
    rw [M.α_α']; exact (he r).mem _ (by have := (he r).pos; omega)
  have hd := E.lay_sector hτ hZ hsec (Or.inr hmem)
  apply sl_not_dvd_one E.N_two
  have : r - (r - 1) = 1 := by ring
  rwa [this] at hd

end Path

 
lemma level_nonS (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d d' : D} (hv : M.vert d = M.vert d')
    (hnS : ∀ k : ℤ, M.vert d ≠ E.sv k) {r r' : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r)
    (hd' : d' ∈ E.Lay r' ∨ M.α d' ∈ E.Lay r') : ((E.n : ℤ) + 1) ∣ r - r' := by
  refine E.lay_level hτ hZ ?_ hd hd'
  refine (VFCurve.cut_vert_eq_iff_of_not (S := E.S) (fun i => ?_) d').2 hv
  rw [E.q_vertex_eq_sv]
  exact hnS _

 

variable (m : ℤ → ℕ) (e : ℤ → ℕ → D)

 
def Qset : Finset D := (Finset.range (E.n + 1)).biUnion fun i => (Finset.range (m i)).image (e i)

variable {E m e}

lemma mem_Qset {d : D} : d ∈ E.Qset m e ↔ ∃ i < E.n + 1, ∃ t < m i, e i t = d := by
  unfold Qset
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]

section Q

variable (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
include hτ hZ he

lemma isFamily_Q : M.IsFamily (E.Qset m e) := by
  refine DigraphAux.isFamily_of ?_ ?_ ?_ ?_
  · intro d hd d' hd' hv
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
    have hii : i = i' := by
      by_cases hS : ∃ k : ℤ, M.vert (e i t) = E.sv k
      · obtain ⟨k, hk⟩ := hS
        have h1 := path_vert_S hτ hZ he ht hk
        have h2 := path_vert_S hτ hZ he ht' (hv.symm.trans hk)
        refine E.eq_of_dvd_lt hi hi' ?_
        have := dvd_sub h1.2 h2.2
        rwa [show (i : ℤ) - k - ((i' : ℤ) - k) = i - i' by ring] at this
      · push_neg at hS
        exact E.eq_of_dvd_lt hi hi' (E.level_nonS hτ hZ hv hS (Or.inl ((he i).mem t ht))
          (Or.inl ((he i').mem t' ht')))
    subst hii
    rw [(he i).inj t ht t' ht' hv]
  · intro d hd d' hd' hv
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
    have hii : i = i' := by
      by_cases hS : ∃ k : ℤ, M.head (e i t) = E.sv k
      · obtain ⟨k, hk⟩ := hS
        have h1 := path_head_S hτ hZ he ht hk
        have h2 := path_head_S hτ hZ he ht' (hv.symm.trans hk)
        refine E.eq_of_dvd_lt hi hi' ?_
        have := dvd_sub h1.2 h2.2
        rwa [show (i : ℤ) - 1 - k - ((i' : ℤ) - 1 - k) = i - i' by ring] at this
      · push_neg at hS
        have hm1 : M.α (M.α (e i t)) ∈ E.Lay i := by rw [M.α_α']; exact (he i).mem t ht
        have hm2 : M.α (M.α (e i' t')) ∈ E.Lay i' := by rw [M.α_α']; exact (he i').mem t' ht'
        exact E.eq_of_dvd_lt hi hi' (E.level_nonS hτ hZ (d := M.α (e i t)) (d' := M.α (e i' t'))
          hv hS (Or.inr hm1) (Or.inr hm2))
    subst hii
    rw [(he i).head_inj ht ht' hv]
  · intro v
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · have hj := E.idx_lt ((i : ℤ) + 1)
        have hmj := (he (E.idx ((i : ℤ) + 1))).pos
        refine ⟨e (E.idx ((i : ℤ) + 1)) (m (E.idx ((i : ℤ) + 1)) - 1),
          mem_Qset.2 ⟨_, hj, _, by omega, rfl⟩, ?_⟩
        rw [(he _).stop, (he i).start]
        apply E.sv_eq_iff_dvd.2
        have := E.dvd_sub_idx ((i : ℤ) + 1)
        rw [show ((E.idx ((i : ℤ) + 1) : ℕ) : ℤ) - 1 - (i : ℤ) =
          -(((i : ℤ) + 1) - (E.idx ((i : ℤ) + 1) : ℤ)) by ring]
        exact (dvd_neg).2 this
      · refine ⟨e i (t - 1), mem_Qset.2 ⟨i, hi, t - 1, by omega, rfl⟩, ?_⟩
        have := (he i).chain (t - 1) (by omega)
        rw [this, Nat.sub_add_cancel htp]
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
      by_cases hlast : t + 1 < m i
      · exact ⟨e i (t + 1), mem_Qset.2 ⟨i, hi, t + 1, hlast, rfl⟩, ((he i).chain t hlast).symm⟩
      · have hj := E.idx_lt ((i : ℤ) - 1)
        refine ⟨e (E.idx ((i : ℤ) - 1)) 0, mem_Qset.2 ⟨_, hj, 0, (he _).pos, rfl⟩, ?_⟩
        rw [(he _).start, show t = m i - 1 by omega, (he i).stop]
        apply E.sv_eq_iff_dvd.2
        have := E.dvd_sub_idx ((i : ℤ) - 1)
        rw [show ((E.idx ((i : ℤ) - 1) : ℕ) : ℤ) - ((i : ℤ) - 1) =
          -(((i : ℤ) - 1) - (E.idx ((i : ℤ) - 1) : ℤ)) by ring]
        exact (dvd_neg).2 this
  · intro d hd hαd
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', h'⟩ := mem_Qset.1 hαd
    have hm : M.α (e i t) ∈ E.Lay i' := h' ▸ (he i').mem t' ht'
    exact E.α_not_mem_Lay hτ hZ ((he i).mem t ht) hm

lemma famNext_Q_succ {i : ℕ} (hi : i < E.n + 1) {t : ℕ} (ht : t + 1 < m i) :
    M.famNext (E.Qset m e) (e i t) = e i (t + 1) :=
  (isFamily_Q hτ hZ he).famNext_eq_of (mem_Qset.2 ⟨i, hi, t, by omega, rfl⟩)
    (mem_Qset.2 ⟨i, hi, t + 1, ht, rfl⟩) ((he i).chain t ht).symm

lemma famNext_Q_last {i : ℕ} (hi : i < E.n + 1) :
    M.famNext (E.Qset m e) (e i (m i - 1)) = e (E.idx ((i : ℤ) - 1)) 0 := by
  have hmi := (he i).pos
  refine (isFamily_Q hτ hZ he).famNext_eq_of (mem_Qset.2 ⟨i, hi, m i - 1, by omega, rfl⟩)
    (mem_Qset.2 ⟨_, E.idx_lt _, 0, (he _).pos, rfl⟩) ?_
  rw [(he _).start, (he i).stop]
  apply E.sv_eq_iff_dvd.2
  have := E.dvd_sub_idx ((i : ℤ) - 1)
  rw [show ((E.idx ((i : ℤ) - 1) : ℕ) : ℤ) - ((i : ℤ) - 1) =
    -(((i : ℤ) - 1) - (E.idx ((i : ℤ) - 1) : ℤ)) by ring]
  exact (dvd_neg).2 this

lemma famNext_Q_iter {i : ℕ} (hi : i < E.n + 1) {t : ℕ} :
    ∀ s : ℕ, t + s < m i → (M.famNext (E.Qset m e))^[s] (e i t) = e i (t + s) := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    rw [Function.iterate_succ_apply', ih (by omega), famNext_Q_succ hτ hZ he hi (by omega)]
    rfl

lemma reach_Q_last {i : ℕ} (hi : i < E.n + 1) {t : ℕ} (ht : t < m i) :
    ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] (e i t) = e (E.idx ((i : ℤ) - 1)) 0 := by
  refine ⟨(m i - 1 - t) + 1, ?_⟩
  rw [Function.iterate_succ_apply', famNext_Q_iter hτ hZ he hi _ (by omega),
    show t + (m i - 1 - t) = m i - 1 by omega, famNext_Q_last hτ hZ he hi]

lemma reach_Q_start {i : ℕ} (hi : i < E.n + 1) :
    ∀ s : ℕ, ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] (e i 0) = e (E.idx ((i : ℤ) - s)) 0 := by
  intro s
  induction s with
  | zero => exact ⟨0, by simp [E.idx_of_lt hi]⟩
  | succ s ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := reach_Q_last hτ hZ he (E.idx_lt ((i : ℤ) - s)) (t := 0) (he _).pos
    have heq : E.idx (((E.idx ((i : ℤ) - s) : ℕ) : ℤ) - 1) = E.idx ((i : ℤ) - ((s + 1 : ℕ) : ℤ)) := by
      apply E.idx_congr
      have := E.dvd_sub_idx ((i : ℤ) - s)
      rw [show ((E.idx ((i : ℤ) - s) : ℕ) : ℤ) - 1 - ((i : ℤ) - ((s + 1 : ℕ) : ℤ)) =
        -(((i : ℤ) - s) - (E.idx ((i : ℤ) - s) : ℤ)) by push_cast; ring]
      exact (dvd_neg).2 this
    refine ⟨k' + k, ?_⟩
    rw [Function.iterate_add_apply, hk, hk', heq]

lemma reach_Q {d d' : D} (hd : d ∈ E.Qset m e) (hd' : d' ∈ E.Qset m e) :
    ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] d = d' := by
  obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
  obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
  obtain ⟨k1, hk1⟩ := reach_Q_last hτ hZ he hi ht
  set j := E.idx ((i : ℤ) - 1) with hj
  have hjl := E.idx_lt ((i : ℤ) - 1)
  set s := E.idx ((j : ℤ) - i') with hs
  obtain ⟨k2, hk2⟩ := reach_Q_start hτ hZ he hjl s
  have hjs : E.idx ((j : ℤ) - s) = i' := by
    rw [← E.idx_of_lt hi']
    apply E.idx_congr
    have := E.dvd_sub_idx ((j : ℤ) - i')
    rw [show (j : ℤ) - (s : ℤ) - (i' : ℤ) = ((j : ℤ) - i') - (E.idx ((j : ℤ) - i') : ℤ) by
      rw [hs]; ring]
    exact this
  rw [hjs] at hk2
  refine ⟨t' + k2 + k1, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hk1, hk2,
    famNext_Q_iter hτ hZ he hi' t' (by omega), zero_add]

theorem famCycles_Q : M.famCycles (E.Qset m e) = {E.Qset m e} := by
  have hne : (E.Qset m e).Nonempty := ⟨e 0 0, mem_Qset.2 ⟨0, by omega, 0, (he 0).pos, rfl⟩⟩
  have hcyc : ∀ d ∈ E.Qset m e, M.famCycle (E.Qset m e) d = E.Qset m e := by
    intro d hd
    ext d'
    rw [IsFamily.mem_famCycle]
    exact ⟨fun h => h.1, fun h => ⟨h, reach_Q hτ hZ he hd h⟩⟩
  unfold famCycles
  rw [Finset.image_congr (g := fun _ => E.Qset m e) (fun d hd => hcyc d hd)]
  exact Finset.image_const hne _

 
lemma Q_sector_unique {i : ℕ} (hi : i < E.n + 1) {d : D}
    (hd : d ∈ E.S.sector (sIdx E.n i)) (hdQ : d ∈ E.Qset m e) : d = e i 0 := by
  obtain ⟨j, hj, t, ht, rfl⟩ := mem_Qset.1 hdQ
  have hv : M.vert (e j t) = E.sv i := VFCurve.mem_sector_vert hd
  obtain ⟨rfl, hdv⟩ := path_vert_S hτ hZ he ht hv
  have : j = i := E.eq_of_dvd_lt hj hi hdv
  rw [this]

 
lemma Q_sector_noα {k : ℤ} {d : D} (hd : d ∈ E.S.sector (sIdx E.n k)) :
    M.α d ∉ E.Qset m e := by
  intro hdQ
  obtain ⟨j, hj, t, ht, h'⟩ := mem_Qset.1 hdQ
  have hv : M.head (e j t) = E.sv k := by
    rw [h']; show M.vert (M.α (M.α d)) = _; rw [M.α_α']; exact VFCurve.mem_sector_vert hd
  have h1 := (path_head_S hτ hZ he ht hv).2
  have hm : M.α d ∈ E.Lay j := h' ▸ (he j).mem t ht
  have h2 := E.lay_sector hτ hZ hd (Or.inr hm)
  apply sl_not_dvd_one E.N_two
  have := dvd_sub h2 h1
  rwa [show (j : ℤ) - k - ((j : ℤ) - 1 - k) = 1 by ring] at this

theorem posCross_Q : PosCross E.S (E.Qset m e) := by
  intro i
  have hi : (i : ℕ) < E.n + 1 := i.isLt
  have hsi : sIdx E.n ((i : ℕ) : ℤ) = i := sl_sIdx_fin i
  have h0 : e ((i : ℕ) : ℤ) 0 ∈ E.S.sector i := by
    have := path_zero_sector hτ hZ he ((i : ℕ) : ℤ)
    rwa [hsi] at this
  have h0Q : e ((i : ℕ) : ℤ) 0 ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, 0, (he _).pos, rfl⟩
  rw [Finset.sum_eq_single (e ((i : ℕ) : ℤ) 0)]
  · have hα : M.α (e ((i : ℕ) : ℤ) 0) ∉ E.Qset m e :=
      Q_sector_noα hτ hZ he (k := ((i : ℕ) : ℤ)) (by rw [hsi]; exact h0)
    simp [CMap.flow, h0Q, hα]
  · intro d hd hne
    have hd' : d ∈ E.S.sector (sIdx E.n ((i : ℕ) : ℤ)) := by rw [hsi]; exact hd
    have h1 : d ∉ E.Qset m e := fun h => hne (Q_sector_unique hτ hZ he hi hd' h)
    have h2 : M.α d ∉ E.Qset m e := Q_sector_noα hτ hZ he hd'
    simp [CMap.flow, h1, h2]
  · intro h; exact absurd h0 h

end Q

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixLevelQ
