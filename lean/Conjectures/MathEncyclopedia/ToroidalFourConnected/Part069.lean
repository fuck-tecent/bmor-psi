import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part006
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part011
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part026
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part053
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part066
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part068
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscPeelAux
open Classical

namespace GNW

namespace PGraph

variable {V : Type*}

 

 
def InducedIn (H G : PGraph V) : Prop :=
  H.verts ⊆ G.verts ∧ ∀ u v, H.adj u v ↔ (G.adj u v ∧ u ∈ H.verts ∧ v ∈ H.verts)

lemma inducedIn_refl (G : PGraph V) : G.InducedIn G := by
  exact ⟨subset_rfl, fun u v => ⟨fun h => ⟨h, G.adj_mem h, G.adj_mem' h⟩, fun h => h.1⟩⟩

lemma InducedIn.trans {H G K : PGraph V} (h1 : H.InducedIn G) (h2 : G.InducedIn K) :
    H.InducedIn K := by
  refine ⟨h1.1.trans h2.1, fun u v => ?_⟩
  rw [h1.2, h2.2]
  constructor
  · rintro ⟨⟨h, -, -⟩, hu, hv⟩; exact ⟨h, hu, hv⟩
  · rintro ⟨h, hu, hv⟩; exact ⟨⟨h, h1.1 hu, h1.1 hv⟩, hu, hv⟩

lemma inducedIn_restrict (G : PGraph V) (D : G.SubData)
    (hK : ∀ u v, G.adj u v → u ∈ D.W → v ∈ D.W → D.K u v) : (G.restrict D).InducedIn G := by
  exact ⟨D.W_sub, fun u v => ⟨fun h => ⟨D.K_adj h, D.K_mem h, D.K_mem (D.K_symm h)⟩,
    fun ⟨h, hu, hv⟩ => hK u v h hu hv⟩⟩

lemma inducedIn_deleteVerts (G : PGraph V) (Z : Finset V) : (G.deleteVerts Z).InducedIn G := by
  unfold deleteVerts
  exact G.inducedIn_restrict _ fun u v h hu hv =>
    ⟨h, (Finset.mem_sdiff.1 hu).2, (Finset.mem_sdiff.1 hv).2⟩

lemma InducedIn.adj {H G : PGraph V} (h : H.InducedIn G) {u v : V} (huv : H.adj u v) :
    G.adj u v := by
  exact ((h.2 u v).1 huv).1

lemma InducedIn.isPathFT {H G : PGraph V} (h : H.InducedIn G) {l : List V} {x y : V}
    (hl : H.IsPathFT l x y) : G.IsPathFT l x y := by
  exact ⟨⟨hl.1.1, hl.1.2.1.imp fun _ _ e => h.adj e, hl.1.2.2.1, fun z hz => h.1 (hl.1.2.2.2 z hz)⟩,
    hl.2.1, hl.2.2⟩

lemma InducedIn.isPathFT_of {H G : PGraph V} (h : H.InducedIn G) {l : List V} {x y : V}
    (hl : G.IsPathFT l x y) (hW : ∀ z ∈ l, z ∈ H.verts) : H.IsPathFT l x y := by
  refine ⟨⟨hl.1.1, ?_, hl.1.2.2.1, hW⟩, hl.2.1, hl.2.2⟩
  exact (List.isChain_isInfix l).imp fun a b hab =>
    (h.2 a b).2 ⟨List.isChain_pair.1 (hl.1.2.1.subsegment hab), hW a (hab.subset (by simp)),
      hW b (hab.subset (by simp))⟩

lemma InducedIn.reachIn {H G : PGraph V} (h : H.InducedIn G) {A : Set V} {x y : V}
    (hr : H.ReachIn A x y) : G.ReachIn A x y := by
  unfold ReachIn at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨h.adj hbc.1, hbc.2.1, hbc.2.2⟩

lemma InducedIn.reachIn_of {H G : PGraph V} (h : H.InducedIn G) {A : Set V} {x y : V}
    (hr : G.ReachIn A x y) (hA : A ⊆ ↑H.verts) : H.ReachIn A x y := by
  unfold ReachIn at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨(h.2 _ _).2 ⟨hbc.1, hA hbc.2.1, hA hbc.2.2⟩, hbc.2.1, hbc.2.2⟩

lemma InducedIn.comp_subset {H G : PGraph V} (h : H.InducedIn G) (S : Finset V) (u : V) :
    H.comp S u ⊆ G.comp S u := by
  intro w hw
  rw [H.mem_comp] at hw
  rw [G.mem_comp]
  have hsub : H.verts \ S ⊆ G.verts \ S := Finset.sdiff_subset_sdiff h.1 (subset_refl _)
  exact ⟨hsub hw.1, G.reachIn_mono (Finset.coe_subset.2 hsub) (h.reachIn hw.2)⟩

lemma InducedIn.att_subset {H G : PGraph V} (h : H.InducedIn G) (S : Finset V) (u : V) :
    H.att S u ⊆ G.att S u := by
  intro p hp
  obtain ⟨hpS, w, hw, hwp⟩ := H.mem_att.1 hp
  exact G.mem_att.2 ⟨hpS, w, h.comp_subset S u hw, h.adj hwp⟩

 
lemma InducedIn.comp_att_eq {H G : PGraph V} (h : H.InducedIn G) {S : Finset V} {u : V}
    (hu : u ∈ H.verts) (hcomp : ∀ w ∈ G.comp S u, w ∈ H.verts) :
    H.comp S u = G.comp S u ∧ H.att S u = (G.att S u).filter (· ∈ H.verts) := by
  have hc : H.comp S u = G.comp S u := by
    refine Finset.Subset.antisymm (h.comp_subset S u) ?_
    intro w hw
    have hsub : (↑(G.comp S u) : Set V) ⊆ ↑(H.verts \ S) := by
      intro z hz
      exact Finset.mem_sdiff.2 ⟨hcomp z hz, G.not_mem_of_mem_comp hz⟩
    have hr : G.ReachIn ↑(G.comp S u) u w := G.reachIn_comp (G.mem_comp.1 hw).2
    exact H.mem_comp.2 ⟨hsub hw, H.reachIn_mono hsub (h.reachIn_of hr fun z hz => hcomp z hz)⟩
  refine ⟨hc, ?_⟩
  ext p
  rw [Finset.mem_filter, H.mem_att, G.mem_att, hc]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    exact ⟨⟨hpS, w, hw, h.adj hwp⟩, H.adj_mem' hwp⟩
  · rintro ⟨⟨hpS, w, hw, hwp⟩, hpH⟩
    exact ⟨hpS, w, hw, (h.2 w p).2 ⟨hwp, hcomp w hw, hpH⟩⟩

 
lemma comp_att_insert_of_not_mem (G : PGraph V) {S : Finset V} {z : V} (hz : z ∉ G.verts)
    (u : V) : G.comp (insert z S) u = G.comp S u ∧ G.att (insert z S) u = G.att S u := by
  have hv : G.verts \ insert z S = G.verts \ S := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hn⟩; exact ⟨hx, fun h => hn (Or.inr h)⟩
    · rintro ⟨hx, hn⟩
      refine ⟨hx, fun h => h.elim (fun e => hz ?_) hn⟩
      rw [← e]; exact hx
  have hc : G.comp (insert z S) u = G.comp S u := by
    unfold comp; rw [hv]
  refine ⟨hc, ?_⟩
  ext p
  rw [G.mem_att, G.mem_att, hc, Finset.mem_insert]
  constructor
  · rintro ⟨hp | hp, w, hw, hwp⟩
    · subst hp; exact absurd (G.adj_mem' hwp) hz
    · exact ⟨hp, w, hw, hwp⟩
  · rintro ⟨hp, h⟩; exact ⟨Or.inr hp, h⟩

 
lemma comp_att_congr {G H : PGraph V} (hv : H.verts = G.verts)
    (ha : ∀ u v, H.adj u v ↔ G.adj u v) (S : Finset V) (u : V) :
    H.comp S u = G.comp S u ∧ H.att S u = G.att S u := by
  have hadj : ∀ A : Set V, H.adjIn A = G.adjIn A := by
    intro A; funext a b; unfold adjIn; rw [ha]
  have hr : ∀ A : Set V, H.ReachIn A = G.ReachIn A := by
    intro A; unfold ReachIn; rw [hadj]
  have hc : H.comp S u = G.comp S u := by
    unfold comp; rw [hv, hr]
  refine ⟨hc, ?_⟩
  ext p
  rw [H.mem_att, G.mem_att, hc]
  simp only [ha]

 
lemma comp_att_subset_of_le {G H : PGraph V} (hv : H.verts = G.verts)
    (ha : ∀ u v, H.adj u v → G.adj u v) (S : Finset V) (u : V) :
    H.comp S u ⊆ G.comp S u ∧ H.att S u ⊆ G.att S u := by
  have hr : ∀ {A : Set V} {x y : V}, H.ReachIn A x y → G.ReachIn A x y := by
    intro A x y h
    unfold ReachIn at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ⟨ha _ _ hbc.1, hbc.2.1, hbc.2.2⟩
  have hc : H.comp S u ⊆ G.comp S u := by
    intro w hw
    rw [H.mem_comp, hv] at hw
    exact G.mem_comp.2 ⟨hw.1, hr hw.2⟩
  refine ⟨hc, ?_⟩
  intro p hp
  obtain ⟨hpS, w, hw, hwp⟩ := H.mem_att.1 hp
  exact G.mem_att.2 ⟨hpS, w, hc hw, ha _ _ hwp⟩

 

 
def HangsOn (G : PGraph V) (X : Set V) (rt : V → V) : Prop :=
  ∀ y ∈ X, rt y ∉ X ∧ ∀ y', G.ReachIn X y y' → ∀ z, G.adj y' z → z ∈ X ∨ z = rt y

 
lemma HangsOn.exit {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt) {A : Set V}
    {y v : V} (hy : y ∈ X) (hr : G.ReachIn A y v) (hv : v ∉ X) : G.ReachIn A y (rt y) := by
  have key : ∀ w, G.ReachIn A y w → (w ∈ X ∧ G.ReachIn X y w) ∨ G.ReachIn A y (rt y) := by
    intro w hw
    unfold ReachIn at hw
    induction hw with
    | refl => exact Or.inl ⟨hy, G.reachIn_refl X y⟩
    | @tail b c hyb hbc ih =>
      rcases ih with ⟨hbX, hXb⟩ | h
      · rcases (hX y hy).2 b hXb c hbc.1 with hcX | hc
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hXb ⟨hbc.1, hbX, hcX⟩⟩
        · subst hc; exact Or.inr (Relation.ReflTransGen.tail hyb hbc)
      · exact Or.inr h
  rcases key v hr with ⟨hvX, -⟩ | h
  · exact absurd hvX hv
  · exact h

 
theorem HangsOn.att_eq {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {S : Finset V}
    (hS : ∀ s ∈ S, s ∉ X) {u : V} (hu : u ∈ H.verts) : G.att S u = H.att S u := by
  have huG : u ∈ G.verts := hH.1 hu
  have huX : u ∉ X := (hHv u huG).1 hu
  
  have key : ∀ y, G.ReachIn ↑(G.verts \ S) u y →
      (y ∉ X ∧ H.ReachIn ↑(H.verts \ S) u y) ∨
      (y ∈ X ∧ ∃ r, r ∉ X ∧ H.ReachIn ↑(H.verts \ S) u r ∧
        ∀ y', G.ReachIn X y y' → ∀ z, G.adj y' z → z ∈ X ∨ z = r) := by
    intro y hy
    unfold ReachIn at hy
    induction hy with
    | refl => exact Or.inl ⟨huX, H.reachIn_refl _ u⟩
    | @tail b c _ hbc ih =>
      have hbG : b ∈ G.verts := (Finset.mem_sdiff.1 hbc.2.1).1
      have hbS : b ∉ S := (Finset.mem_sdiff.1 hbc.2.1).2
      have hcG : c ∈ G.verts := (Finset.mem_sdiff.1 hbc.2.2).1
      have hcS : c ∉ S := (Finset.mem_sdiff.1 hbc.2.2).2
      rcases ih with ⟨hbX, hb⟩ | ⟨hbX, r, hrX, hr, hhang⟩
      · by_cases hcX : c ∈ X
        · right
          refine ⟨hcX, b, hbX, hb, ?_⟩
          obtain ⟨-, hc⟩ := hX c hcX
          have hbrt : b = rt c := by
            rcases hc c (G.reachIn_refl X c) b (G.adj_symm hbc.1) with h | h
            · exact absurd h hbX
            · exact h
          rw [hbrt]; exact hc
        · left
          refine ⟨hcX, ?_⟩
          have hbH : b ∈ H.verts := (hHv b hbG).2 hbX
          have hcH : c ∈ H.verts := (hHv c hcG).2 hcX
          exact Relation.ReflTransGen.tail hb ⟨(hH.2 b c).2 ⟨hbc.1, hbH, hcH⟩,
            Finset.mem_sdiff.2 ⟨hbH, hbS⟩, Finset.mem_sdiff.2 ⟨hcH, hcS⟩⟩
      · rcases hhang b (G.reachIn_refl X b) c hbc.1 with hcX | hcr
        · right
          refine ⟨hcX, r, hrX, hr, ?_⟩
          intro y' hy' z hz
          exact hhang y' (Relation.ReflTransGen.head (show G.adjIn X b c from ⟨hbc.1, hbX, hcX⟩) hy')
            z hz
        · left
          subst hcr
          exact ⟨hrX, hr⟩
  have hA : ∀ w ∈ G.comp S u, w ∉ X → w ∈ H.comp S u := by
    intro w hw hwX
    have hwG := G.mem_verts_of_mem_comp hw
    rcases key w (G.mem_comp.1 hw).2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact H.mem_comp.2 ⟨Finset.mem_sdiff.2 ⟨(hHv w hwG).2 hwX, G.not_mem_of_mem_comp hw⟩, h⟩
    · exact absurd h hwX
  have hBr : ∀ w ∈ G.comp S u, w ∈ X → rt w ∈ G.comp S u := by
    intro w hw hwX
    have hr := hX.exit hwX (G.reachIn_symm (G.mem_comp.1 hw).2) huX
    have hne : w ≠ rt w := fun e => (hX w hwX).1 (by rw [← e]; exact hwX)
    exact G.mem_comp.2 ⟨(G.reachIn_mem_right hr hne).1, G.reachIn_trans (G.mem_comp.1 hw).2 hr⟩
  ext p
  constructor
  · intro hp
    obtain ⟨hpS, w, hw, hwp⟩ := G.mem_att.1 hp
    by_cases hwX : w ∈ X
    · exfalso
      rcases (hX w hwX).2 w (G.reachIn_refl X w) p hwp with h | h
      · exact hS p hpS h
      · subst h; exact G.not_mem_of_mem_comp (hBr w hw hwX) hpS
    · have hwH := hA w hw hwX
      have hpH : p ∈ H.verts := (hHv p (G.adj_mem' hwp)).2 (hS p hpS)
      exact H.mem_att.2 ⟨hpS, w, hwH, (hH.2 w p).2 ⟨hwp, H.mem_verts_of_mem_comp hwH, hpH⟩⟩
  · intro hp; exact hH.att_subset S u hp

 
theorem HangsOn.att_of_mem {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    {S : Finset V} (hS : ∀ s ∈ S, s ∉ X) {u : V} (hu : u ∈ X) :
    G.att S u ⊆ {rt u} ∨ rt u ∈ G.comp S u := by
  by_cases hex : ∃ w ∈ G.comp S u, w ∉ X
  · right
    obtain ⟨w, hw, hwX⟩ := hex
    have hr := hX.exit hu (G.mem_comp.1 hw).2 hwX
    have hne : u ≠ rt u := fun e => (hX u hu).1 (by rw [← e]; exact hu)
    exact G.mem_comp.2 ⟨(G.reachIn_mem_right hr hne).1, hr⟩
  · left
    have hex : ∀ w ∈ G.comp S u, w ∈ X := fun w hw => by_contra fun h => hex ⟨w, hw, h⟩
    intro p hp
    obtain ⟨hpS, w, hw, hwp⟩ := G.mem_att.1 hp
    have hsub : (↑(G.comp S u) : Set V) ⊆ X := fun z hz => hex z hz
    have hr : G.ReachIn X u w := G.reachIn_mono hsub (G.reachIn_comp (G.mem_comp.1 hw).2)
    rcases (hX u hu).2 w hr p hwp with h | h
    · exact absurd h (hS p hpS)
    · exact Finset.mem_singleton.2 h

theorem HangsOn.isTutte {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {S : Finset V}
    (hS : ∀ s ∈ S, s ∉ X) (hT : H.IsTutte S) : G.IsTutte S := by
  intro u hu
  have huG := (Finset.mem_sdiff.1 hu).1
  have huS := (Finset.mem_sdiff.1 hu).2
  by_cases huX : u ∈ X
  · rcases hX.att_of_mem hS huX with h | h
    · exact le_trans (Finset.card_le_card h) (by simp)
    · have hrX : rt u ∉ X := (hX u huX).1
      have hrG := G.mem_verts_of_mem_comp h
      have hrH : rt u ∈ H.verts := (hHv _ hrG).2 hrX
      rw [← G.att_eq_of_mem h, hX.att_eq hH hHv hS hrH]
      exact hT _ (Finset.mem_sdiff.2 ⟨hrH, G.not_mem_of_mem_comp h⟩)
  · have huH : u ∈ H.verts := (hHv u huG).2 huX
    rw [hX.att_eq hH hHv hS huH]
    exact hT u (Finset.mem_sdiff.2 ⟨huH, huS⟩)

theorem HangsOn.controls {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {S : Finset V}
    (hS : ∀ s ∈ S, s ∉ X) {Y Y' : Set V} (hC : H.Controls S Y')
    (hY : ∀ y ∈ Y, y ∉ X → y ∈ Y' ∨ y ∈ S) (hYr : ∀ y ∈ Y, y ∈ X → rt y ∈ Y' ∨ rt y ∈ S) :
    G.Controls S Y := by
  rw [G.controls_iff]
  rw [H.controls_iff] at hC
  intro x hxY hx
  have hxG := (Finset.mem_sdiff.1 hx).1
  have hxS := (Finset.mem_sdiff.1 hx).2
  by_cases hxX : x ∈ X
  · rcases hX.att_of_mem hS hxX with h | h
    · exact le_trans (Finset.card_le_card h) (by simp)
    · have hrX : rt x ∉ X := (hX x hxX).1
      have hrG := G.mem_verts_of_mem_comp h
      have hrS := G.not_mem_of_mem_comp h
      have hrH : rt x ∈ H.verts := (hHv _ hrG).2 hrX
      have hrY : rt x ∈ Y' := (hYr x hxY hxX).resolve_right hrS
      rw [← G.att_eq_of_mem h, hX.att_eq hH hHv hS hrH]
      exact hC _ hrY (Finset.mem_sdiff.2 ⟨hrH, hrS⟩)
  · have hxH : x ∈ H.verts := (hHv x hxG).2 hxX
    have hxY' : x ∈ Y' := (hY x hxY hxX).resolve_right hxS
    rw [hX.att_eq hH hHv hS hxH]
    exact hC x hxY' (Finset.mem_sdiff.2 ⟨hxH, hxS⟩)

 

 
lemma merged_trans {G : PGraph V} (D : G.SubData) {u0 v0 a b c d : V}
    (h1 : G.Merged D u0 v0 a b) (h2 : G.Merged D a b c d) : G.Merged D u0 v0 c d := by
  induction h2 with
  | base => exact h1
  | step _ ih => exact Merged.step ih
  | cross _ hK ih => exact Merged.cross ih hK

 
lemma reachIn_last_adj {G : PGraph V} {A : Set V} {x y : V} (h : G.ReachIn A x y) (hxy : x ≠ y) :
    ∃ w, G.adj w y ∧ w ∈ A ∧ y ∈ A := by
  unfold ReachIn at h
  cases h with
  | refl => exact absurd rfl hxy
  | tail _ hbc => exact ⟨_, hbc.1, hbc.2.1, hbc.2.2⟩

end PGraph

namespace PDisc

variable {V : Type*} {n : ℕ}

 

section

variable {D : PDisc V n} {P : Pairing n} (L : D.Linkage P)

lemma Linkage.t_mem_path (i : Fin n) : D.t i ∈ L.path i := by
  exact (L.isPath i).first_mem

lemma Linkage.mem_sel {x : V} : x ∈ L.sel ↔ ∃ i, x ∈ L.path i := by
  unfold Linkage.sel; simp

lemma Linkage.t_mem_sel (i : Fin n) : D.t i ∈ L.sel := by
  exact L.mem_sel.2 ⟨i, L.t_mem_path i⟩

lemma Linkage.t_mem_S (i : Fin n) : D.t i ∈ L.S := by
  exact Finset.mem_insert_of_mem (L.t_mem_sel i)

lemma Linkage.ω_mem_S : D.ω ∈ L.S := by
  exact Finset.mem_insert_self _ _

lemma Linkage.ω_not_mem_sel : D.ω ∉ L.sel := by
  intro h
  obtain ⟨i, hi⟩ := L.mem_sel.1 h
  exact L.avoid i hi

lemma Linkage.mem_S {x : V} : x ∈ L.S ↔ x = D.ω ∨ x ∈ L.sel := by
  exact Finset.mem_insert

lemma Linkage.sel_verts {x : V} (hx : x ∈ L.sel) : x ∈ D.Γ.verts := by
  obtain ⟨i, hi⟩ := L.mem_sel.1 hx
  exact (L.isPath i).mem_verts hi

lemma Linkage.S_verts {x : V} (hx : x ∈ L.S) : x ∈ D.Γ.verts := by
  rcases L.mem_S.1 hx with rfl | h
  · exact D.ω_mem
  · exact L.sel_verts h

 
lemma Linkage.ω_not_mem_att (u : V) : D.ω ∉ D.Γ.att L.S u := by
  intro h
  obtain ⟨-, w, hw, hwω⟩ := D.Γ.mem_att.1 h
  obtain ⟨i, rfl⟩ := D.t_all w (D.Γ.adj_symm hwω)
  exact D.Γ.not_mem_of_mem_comp hw (L.t_mem_S i)

lemma Linkage.path_fixed {i : Fin n} (h : P.π i = i) : L.path i = [D.t i] := by
  have h' := L.isPath i
  rw [h] at h'
  exact h'.eq_singleton

 
lemma Linkage.not_mem_of_mem {i j : Fin n} (hji : j ≠ i) (hjπ : j ≠ P.π i) {x : V}
    (hx : x ∈ L.path i) : x ∉ L.path j := by
  exact fun hj => L.disj i j hji hjπ hx hj

end

 
def Linkage.transfer {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₁.Linkage P) (hω : D₁.ω = D₂.ω)
    (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ) : D₂.Linkage P where
  path := L.path
  isPath i := by
    have h := hΓ.isPathFT (L.isPath i)
    simpa only [ht] using h
  symm := L.symm
  avoid i := by rw [← hω]; exact L.avoid i
  disj := L.disj

lemma Linkage.transfer_sel {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₁.Linkage P)
    (hω : D₁.ω = D₂.ω) (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ) :
    (L.transfer hω ht hΓ).sel = L.sel := rfl

lemma Linkage.transfer_S {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₁.Linkage P)
    (hω : D₁.ω = D₂.ω) (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ) :
    (L.transfer hω ht hΓ).S = L.S := by
  unfold Linkage.S
  rw [Linkage.transfer_sel, hω]

 
def Linkage.restrictTo {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₂.Linkage P) (hω : D₁.ω = D₂.ω)
    (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ)
    (hW : ∀ i, ∀ x ∈ L.path i, x ∈ D₁.Γ.verts) : D₁.Linkage P where
  path := L.path
  isPath i := by
    have h := hΓ.isPathFT_of (L.isPath i) (hW i)
    simpa only [ht] using h
  symm := L.symm
  avoid i := by rw [hω]; exact L.avoid i
  disj := L.disj

lemma Linkage.restrictTo_S {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₂.Linkage P)
    (hω : D₁.ω = D₂.ω) (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ)
    (hW : ∀ i, ∀ x ∈ L.path i, x ∈ D₁.Γ.verts) : (L.restrictTo hω ht hΓ hW).S = L.S := by
  have hs : (L.restrictTo hω ht hΓ hW).sel = L.sel := rfl
  unfold Linkage.S
  rw [hs, hω]

 
lemma sub_inducedIn (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) :
    (D.sub W hW hω hm hmn ht).Γ.InducedIn D.Γ := by
  exact D.Γ.inducedIn_restrict (D.subData W hW) fun _ _ h hu hv => ⟨h, hu, hv⟩

@[simp] lemma sub_verts (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) :
    (D.sub W hW hω hm hmn ht).Γ.verts = W := rfl

@[simp] lemma sub_ω (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) :
    (D.sub W hW hω hm hmn ht).ω = D.ω := rfl

@[simp] lemma sub_t (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) (j : Fin m) :
    (D.sub W hW hω hm hmn ht).t j = D.t (Fin.castLE hmn j) := rfl

end PDisc

end GNW
end Source_DiscPeelAux

section Source_TorusCylGlueBase
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

section SectorOf

variable {N : CMap D}

 
lemma mem_sectorOf_right {c e : D} (h : N.σ.SameCycle c e) (hne : c ≠ e) : e ∈ N.sectorOf c e := by
  classical
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hex : ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = e :=
    ⟨k, Nat.pos_of_ne_zero (by rintro rfl; exact hne (by simpa using hk)), hk⟩
  unfold sectorOf
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j' hj'0 hj' h' => Nat.find_min hex hj' ⟨hj'0, h'⟩⟩

 
lemma not_mem_sectorOf_left {c e : D} (h : N.σ.SameCycle c e) (hne : c ≠ e) :
    c ∉ N.sectorOf c e := by
  classical
  unfold sectorOf
  rw [Finset.mem_filter]
  rintro ⟨-, j, hj0, hjc, hjmin⟩
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hper : ∀ q : ℕ, (N.σ ^ (j * q)) c = c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hjc, ih]
  have hmod : (N.σ ^ (k % j)) c = e := by
    rw [← hk]
    conv_rhs => rw [← Nat.mod_add_div k j]
    rw [pow_add, Perm.mul_apply, hper]
  have hpos : 0 < k % j := by
    rcases Nat.eq_zero_or_pos (k % j) with h0 | h0
    · rw [h0, pow_zero, Perm.one_apply] at hmod
      exact absurd hmod hne
    · exact h0
  exact hjmin (k % j) hpos (Nat.mod_lt _ hj0) hmod

end SectorOf

variable {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylArc

variable (CA : CylArc S)

 
def LocPos (X : Finset D) : Prop :=
  (∀ d ∈ X, CA.Split d → CA.High d) ∧ ∀ e ∈ X, CA.Split (M.α e) → CA.Low (M.α e)

variable {CA}

lemma LocPos.mono {X Y : Finset D} (h : CA.LocPos X) (hYX : Y ⊆ X) : CA.LocPos Y :=
  ⟨fun d hd => h.1 d (hYX hd), fun e he => h.2 e (hYX he)⟩

variable (CA)

 
lemma not_high_and_low {d : D} (hs : CA.Split d) (hH : CA.High d) (hL : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hL.1 i hi (hH.1 i hi)
  · exact hL.2 k hk (hH.2 k hk)

lemma split_inC (k : Fin (CA.m + 1)) : CA.Split (CA.arc.inC k) := Or.inr ⟨k, rfl⟩

lemma split_outC (k : Fin (CA.m + 1)) : CA.Split (CA.arc.outC k) :=
  Or.inr ⟨k, VFArc.vert_outC CA.arc k⟩

lemma vert_inC_eq_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.inC k) = M.vert (CA.arc.outC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) ((S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k))

 
def delta (P : CA.disc.Vertex → ℤ × ℤ) (k : Fin (CA.m + 1)) : ℤ × ℤ :=
  P (CA.disc.vert (CA.arc.inC k)) - P (CA.disc.vert (CA.arc.outC k))

 
lemma high_outC (k : Fin (CA.m + 1)) (hk : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) :
    CA.High (CA.arc.outC k) := by
  refine ⟨fun i hi => absurd ((CA.vert_inC_eq_vert_outC k).trans hi) (hk i), fun k' hk' => ?_⟩
  have : k = k' := CA.simple.1 ((VFArc.vert_outC CA.arc k).symm.trans hk')
  subst this
  exact mem_sectorOf_right (CA.arc.same_vertex k) (CA.arc.ne k)

 
lemma low_inC (k : Fin (CA.m + 1)) (hk : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) :
    CA.Low (CA.arc.inC k) := by
  refine ⟨fun i hi => absurd hi (hk i), fun k' hk' => ?_⟩
  have : k = k' := CA.simple.1 hk'
  subst this
  exact not_mem_sectorOf_left (CA.arc.same_vertex k) (CA.arc.ne k)

 
theorem locPos_of_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    CA.LocPos A :=
  ⟨fun d hd _ => ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 d hd hi,
      fun k hk => hpos.1 k d hd hk⟩,
    fun e he _ => ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e he hi,
      fun k hk => hpos.2.1 k e he hk⟩⟩

 
theorem covers_split_of_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hpos : CA.APos A) : ∀ d, CA.Split d → ∃ e ∈ A, M.vert e = M.vert d := by
  intro d hd
  have hS : ∀ i, M.vert d = S.vertex i → ∃ e ∈ A, M.vert e = M.vert d := by
    intro i hi
    obtain ⟨e, he, hes⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
    exact ⟨e, he, (VFCurve.mem_sector_vert hes).trans hi.symm⟩
  rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hS i hi
  · have hdk : M.vert d = M.vert (CA.arc.inC k) := VFCurve.vert_eq_of_cut_vert_eq (S := S) hk
    by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
    · obtain ⟨i, hi⟩ := hon
      exact hS i (hdk.trans hi)
    · push Not at hon
      obtain ⟨e, he, hek⟩ := hpos.2.2 k hon
      exact ⟨e, he, (VFCurve.vert_eq_of_cut_vert_eq (S := S) hek).trans hdk.symm⟩

end CylArc

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
lemma high_part {y : D} (hs : CA.Split y) (hH : CA.High y) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ CA.disc.vert y = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨j, hj⟩ := CD.split y hs
  have hjl := j.isLt
  have hn := CD.hn
  by_cases h1 : j.val < CD.Kk
  · exact ⟨j, h1, hj⟩
  by_cases h2 : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
  · exact (CA.not_high_and_low hs hH (CD.low j h2.1 h2.2 y hj)).elim
  · exact ((CD.mixed j (by omega) y hj).1 hH).elim

 
lemma low_part {y : D} (hs : CA.Split y) (hL : CA.Low y) :
    ∃ j : Fin (CD.m' + 1), CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1 ∧
      CA.disc.vert y = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨j, hj⟩ := CD.split y hs
  have hjl := j.isLt
  have hn := CD.hn
  by_cases h1 : j.val < CD.Kk
  · exact (CA.not_high_and_low hs (CD.high j h1 y hj) hL).elim
  by_cases h2 : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
  · exact ⟨j, h2.1, h2.2, hj⟩
  · exact ((CD.mixed j (by omega) y hj).2 hL).elim

include CD in
 
lemma high_eq {y y' : D} (hs : CA.Split y) (hH : CA.High y) (hH' : CA.High y')
    (hv : M.vert y = M.vert y') : CA.disc.vert y = CA.disc.vert y' := by
  obtain ⟨j, hj, hy⟩ := CD.high_part hs hH
  exact hy.trans (CD.high_all j hj y' (hv.symm.trans (CA.vert_eq_of_disc_vert_eq hy)) hH').symm

include CD in
 
lemma low_eq {y y' : D} (hs : CA.Split y) (hL : CA.Low y) (hL' : CA.Low y')
    (hv : M.vert y = M.vert y') : CA.disc.vert y = CA.disc.vert y' := by
  obtain ⟨j, hj1, hj2, hy⟩ := CD.low_part hs hL
  exact hy.trans
    (CD.low_all j hj1 hj2 y' (hv.symm.trans (CA.vert_eq_of_disc_vert_eq hy)) hL').symm

end CylDisc

end GNW.CMap
end Source_TorusCylGlueBase

section Source_TorusSixArcBase
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylArc

variable (CA : CylArc S) (Q : Finset D)

 
def QUp (k : Fin (CA.m + 1)) : Prop :=
  (∃ o ∈ Q, o ∈ CA.sector k) ∧ ∀ e ∈ Q, M.α e ∉ CA.sector k

 
def QDown (k : Fin (CA.m + 1)) : Prop :=
  (∀ o ∈ Q, o ∉ CA.sector k) ∧ ∃ e ∈ Q, M.α e ∈ CA.sector k

end CylArc

namespace TorusCoords

variable {τ : M.TorusCoords}

 

section Vertex

variable (τ S) in
 
def AtV (X : τ.SFace S) (u : D × ℤ × ℤ) : Prop := ∃ r, SameSV S u r ∧ τ.SAt S X r

variable (τ S) in
 
def scf (q : D × ℤ × ℤ) : τ.SFace S := τ.sface S (S.cut.σ q.1, q.2)

variable (τ S) in
 
def ccf (q : D × ℤ × ℤ) : τ.SFace S := τ.sface S (τ.cover.α q)

lemma sameSV_refl (p : D × ℤ × ℤ) : SameSV S p p := ⟨rfl, Perm.SameCycle.refl _ _⟩

lemma SameSV.trans {p q r : D × ℤ × ℤ} (h1 : SameSV S p q) (h2 : SameSV S q r) : SameSV S p r :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

lemma SameSV.cut_vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : S.cut.vert p.1 = S.cut.vert q.1 :=
  (S.cut.vert_eq_iff _ _).2 h.2

lemma SameSV.vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : M.vert p.1 = M.vert q.1 :=
  VFCurve.vert_eq_of_cut_vert_eq h.cut_vert

lemma sameSV_cut_σ (p : D × ℤ × ℤ) : SameSV S p (S.cut.σ p.1, p.2) :=
  ⟨rfl, (Perm.SameCycle.refl _ _).apply_right⟩

lemma sameSV_of_cut_vert {p q : D × ℤ × ℤ} (h2 : p.2 = q.2) (h : S.cut.vert p.1 = S.cut.vert q.1) :
    SameSV S p q :=
  ⟨h2, (S.cut.vert_eq_iff _ _).1 h⟩

lemma AtV.congr {X : τ.SFace S} {u v : D × ℤ × ℤ} (h : SameSV S u v) (hX : τ.AtV S X u) :
    τ.AtV S X v := by
  obtain ⟨r, hr, hX⟩ := hX
  exact ⟨r, h.symm.trans hr, hX⟩

lemma atV_sface (p : D × ℤ × ℤ) : τ.AtV S (τ.sface S p) p := ⟨p, sameSV_refl p, Or.inl rfl⟩

lemma atV_ccf (q : D × ℤ × ℤ) : τ.AtV S (τ.ccf S q) q := ⟨q, sameSV_refl q, Or.inr rfl⟩

lemma atV_scf (q : D × ℤ × ℤ) : τ.AtV S (τ.scf S q) q :=
  ⟨(S.cut.σ q.1, q.2), sameSV_cut_σ q, Or.inl rfl⟩

lemma atV_sface_α (p : D × ℤ × ℤ) : τ.AtV S (τ.sface S p) (τ.cover.α p) :=
  ⟨τ.cover.α p, sameSV_refl _, Or.inr (by rw [τ.cover.α_α])⟩

lemma scf_snd (q : D × ℤ × ℤ) : (τ.scf S q).2 = S.cut.cornerFace q.1 := rfl

lemma ccf_snd (q : D × ℤ × ℤ) : (τ.ccf S q).2 = S.cut.cornerFace q.1 := by
  show S.cut.face (M.α q.1) = _
  rw [S.cut.cornerFace_eq]
  rfl

lemma ccf_fst (q : D × ℤ × ℤ) : (τ.ccf S q).1 = τ.cover.cornerFace q :=
  (τ.cover.cornerFace_eq q).symm

lemma scf_fst (q : D × ℤ × ℤ) : (τ.scf S q).1 = τ.cover.face (S.cut.σ q.1, q.2) := rfl

 
lemma scf_eq_ccf {q : D × ℤ × ℤ} (hq : ∀ i, q.1 ≠ S.inC i ∧ q.1 ≠ S.outC i) :
    τ.scf S q = τ.ccf S q := by
  refine Prod.ext ?_ ((scf_snd q).trans (ccf_snd q).symm)
  rw [scf_fst, ccf_fst, VFCurve.cut_σ_of_ne hq]
  rfl

 
lemma AtV.cases {X : τ.SFace S} {u : D × ℤ × ℤ} (h : τ.AtV S X u) :
    ∃ q, SameSV S u q ∧ (X = τ.scf S q ∨ X = τ.ccf S q) := by
  obtain ⟨r, hr, hX | hX⟩ := h
  · refine ⟨(S.cut.σ.symm r.1, r.2), hr.trans ⟨rfl, ⟨-1, by rw [zpow_neg_one]; rfl⟩⟩, Or.inl ?_⟩
    · rw [hX]
      show _ = τ.sface S (S.cut.σ (S.cut.σ.symm r.1), r.2)
      rw [Equiv.apply_symm_apply]
  · exact ⟨r, hr, Or.inr hX⟩

 
lemma AtV.adj {X Y : τ.SFace S} {u : D × ℤ × ℤ} (hX : τ.AtV S X u) (hY : τ.AtV S Y u)
    (hne : X ≠ Y) : (τ.stripGraph S).Adj X Y := by
  obtain ⟨r, hr, hX⟩ := hX
  obtain ⟨r', hr', hY⟩ := hY
  exact ⟨hne, r, r', hr.symm.trans hr', hX, hY⟩

lemma exists_atV_of_adj {X Y : τ.SFace S} (h : (τ.stripGraph S).Adj X Y) :
    ∃ u, τ.AtV S X u ∧ τ.AtV S Y u := by
  obtain ⟨-, p, q, hpq, hX, hY⟩ := h
  exact ⟨p, ⟨p, sameSV_refl p, hX⟩, ⟨q, hpq, hY⟩⟩

 
lemma AtV.inStripD (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ} (hX : τ.InStrip S X)
    (h : τ.AtV S X u) : τ.InStripD S u := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  obtain ⟨r, hr, hX | hX⟩ := h
  · exact (hp.cylReach (sr_cylReach_of_sface_eq hS hX)).cylReach
      (cylReach_of_sameSV hr.symm)
  · have h1 := (hp.cylReach (sr_cylReach_of_sface_eq hS hX)).α
    rw [τ.cover.α_α] at h1
    exact h1.cylReach (cylReach_of_sameSV hr.symm)

 
lemma AtV.inStrip (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ} (hu : τ.InStripD S u)
    (h : τ.AtV S X u) : τ.InStrip S X := by
  obtain ⟨r, hr, rfl | rfl⟩ := h
  · exact (hu.cylReach (cylReach_of_sameSV hr)).inStrip hS
  · exact (hu.cylReach (cylReach_of_sameSV hr)).α.inStrip hS

lemma AtV.translate {X : τ.SFace S} {u : D × ℤ × ℤ} (w : ℤ × ℤ) (h : τ.AtV S X u) :
    τ.AtV S (τ.sshift S w X) (u.1, u.2 + w) := by
  obtain ⟨r, hr, hX⟩ := h
  refine ⟨(r.1, r.2 + w), ⟨by rw [hr.1], hr.2⟩, ?_⟩
  rcases hX with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr ?_
    show _ = τ.sface S (τ.cover.α (TorusCoords.shift w r))
    rw [strip_cover_α_shift]
    rfl

 

lemma shiftFace_add (w w' : ℤ × ℤ) (F : τ.cover.Face) :
    τ.shiftFace w (τ.shiftFace w' F) = τ.shiftFace (w' + w) F := by
  obtain ⟨p, rfl⟩ := τ.cover.face_surjective F
  rw [shiftFace_face, shiftFace_face, shiftFace_face]
  congr 1
  refine Prod.ext rfl ?_
  show p.2 + w' + w = p.2 + (w' + w)
  abel

lemma sshift_add (w w' : ℤ × ℤ) (X : τ.SFace S) :
    τ.sshift S w (τ.sshift S w' X) = τ.sshift S (w' + w) X :=
  Prod.ext (shiftFace_add w w' X.1) rfl

lemma sshift_zero (X : τ.SFace S) : τ.sshift S 0 X = X := by
  obtain ⟨p, hp⟩ := τ.cover.face_surjective X.1
  refine Prod.ext ?_ rfl
  show τ.shiftFace 0 X.1 = X.1
  rw [← hp, shiftFace_face]
  congr 1
  exact Prod.ext rfl (add_zero _)

 
lemma InStrip.sshift_zsmul (hS : S.IsSimple) {X : τ.SFace S} (hX : τ.InStrip S X) (t : ℤ) :
    τ.InStrip S (τ.sshift S (t • τ.curveCls S) X) := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  exact (hp.shift hS t).inStrip hS

lemma lGap_add_zsmul (k t : ℤ) :
    τ.lGap S (k + t * (n + 1)) = τ.sshift S (t • τ.curveCls S) (τ.lGap S k) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [show k + (↑t + 1) * ((n : ℤ) + 1) = (k + ↑t * (n + 1)) + (n + 1) by ring, lGap_add, ih,
      sshift_add, add_smul, one_smul]
  | pred t ih =>
    have e := lGap_add (τ := τ) (S := S) (k + (-↑t - 1) * (n + 1))
    rw [show k + (-↑t - 1) * ((n : ℤ) + 1) + (n + 1) = k + -↑t * (n + 1) by ring, ih] at e
    have e2 := congrArg (τ.sshift S (-τ.curveCls S)) e
    rw [sshift_add, sshift_add, add_neg_cancel, sshift_zero] at e2
    rw [← e2]
    congr 1
    rw [sub_smul, neg_smul, one_smul]
    abel

lemma rGap_add_zsmul (T : ℤ × ℤ) (k t : ℤ) :
    τ.rGap S T (k + t * (n + 1)) = τ.sshift S (t • τ.curveCls S) (τ.rGap S T k) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [show k + (↑t + 1) * ((n : ℤ) + 1) = (k + ↑t * (n + 1)) + (n + 1) by ring, rGap_add, ih,
      sshift_add, add_smul, one_smul]
  | pred t ih =>
    have e := rGap_add (τ := τ) (S := S) T (k + (-↑t - 1) * (n + 1))
    rw [show k + (-↑t - 1) * ((n : ℤ) + 1) + (n + 1) = k + -↑t * (n + 1) by ring, ih] at e
    have e2 := congrArg (τ.sshift S (-τ.curveCls S)) e
    rw [sshift_add, sshift_add, add_neg_cancel, sshift_zero] at e2
    rw [← e2]
    congr 1
    rw [sub_smul, neg_smul, one_smul]
    abel

end Vertex

namespace SixData

variable (E : SixData τ)

 
structure ArcCtx where
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  Q : Finset D
  hQ : τ.cover.Face → ℤ
  hQf : M.IsFamily Q
  hQ1 : M.famCycles Q = {Q}
  hQpos : PosCross E.S Q
  hQh : τ.IsHeight Q hQ
  hQL : ∀ k, hQ (τ.lGap E.S k).1 = k
  hQR : ∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1
  hQlev : ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
    τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
    τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1

 


structure StripArc (C : E.ArcCtx) where
  m : ℕ
  p : ℕ
  hp : p < m
  Z : ℕ → τ.SFace E.S
  V : ℕ → D × ℤ × ℤ
  inStrip : ∀ k ≤ m + 1, τ.InStrip E.S (Z k)
  atL : ∀ k ≤ m, τ.AtV E.S (Z k) (V k)
  atR : ∀ k ≤ m, τ.AtV E.S (Z (k + 1)) (V k)
  up : ∀ k ≤ p, C.hQ (Z (k + 1)).1 = C.hQ (Z k).1 + 1
  down : ∀ k, p < k → k ≤ m → C.hQ (Z (k + 1)).1 = C.hQ (Z k).1 - 1
  start : ∃ j, Z 0 = τ.lGap E.S j
  stop : ∃ j, Z (m + 1) = τ.rGap E.S E.a j
  hole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ E.S.hOut ∧ (Z k).2 ≠ E.S.hIn
  face_inj : ∀ k k', 1 ≤ k → k ≤ m → 1 ≤ k' → k' ≤ m → (Z k).2 = (Z k').2 → k = k'
  vert_inj : ∀ k k', k ≤ m → k' ≤ m → E.S.cut.vert (V k).1 = E.S.cut.vert (V k').1 → k = k'
  inner : ∀ k, 0 < k → k < m → ∀ i, M.vert (V k).1 ≠ E.S.vertex i
  startS : ∀ i, M.vert (V 0).1 = E.S.vertex i → (V 0).1 ∈ E.S.sector i
  stopS : ∀ i, M.vert (V m).1 = E.S.vertex i → (V m).1 ∉ E.S.sector i

variable {E}

namespace ArcCtx

variable (C : E.ArcCtx)
include C

 

lemma q_lip : τ.SLip E.S C.hQ := C.hQh.sLip C.hQf

lemma hR0 : ∀ k, τ.InStrip E.S (τ.rGap E.S E.a k) := E.inStrip_rGap C.hτ

lemma φ_lip : τ.SLip E.S (fun F => C.hQ F - 1) := fun X Y h => by
  show |C.hQ X.1 - 1 - (C.hQ Y.1 - 1)| ≤ 1
  rw [show C.hQ X.1 - 1 - (C.hQ Y.1 - 1) = C.hQ X.1 - C.hQ Y.1 by ring]
  exact C.q_lip X Y h

lemma φR : ∀ k, (fun F => C.hQ F - 1) (τ.rGap E.S E.a k).1 = k := fun k => by
  show C.hQ (τ.rGap E.S E.a k).1 - 1 = k
  rw [C.hQR]
  ring

lemma f_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.fL E.S X - τ.fL E.S Y| ≤ 1 :=
  fL_lip E.hS C.q_lip C.hQL hX h

lemma g_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.gR E.S E.a X - τ.gR E.S E.a Y| ≤ 1 :=
  gR_lip E.hS C.hR0 C.φ_lip C.φR hX h

lemma h_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.hR E.S E.a X - τ.hR E.S E.a Y| ≤ 1 := by
  have h1 := C.f_lip hX h
  have h2 := C.g_lip hX h
  unfold hR
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)

lemma q_adj {X Y : τ.SFace E.S} (h : (τ.stripGraph E.S).Adj X Y) : |C.hQ X.1 - C.hQ Y.1| ≤ 1 :=
  C.q_lip X Y h

 
lemma f_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.fL E.S X - τ.fL E.S Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.f_lip hX (hXu.adj hYu h)

lemma g_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.gR E.S E.a X - τ.gR E.S E.a Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.g_lip hX (hXu.adj hYu h)

lemma h_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.hR E.S E.a X - τ.hR E.S E.a Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.h_lip hX (hXu.adj hYu h)

lemma q_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hXu : τ.AtV E.S X u) (hYu : τ.AtV E.S Y u) :
    |C.hQ X.1 - C.hQ Y.1| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.q_adj (hXu.adj hYu h)

lemma f_lGap (k : ℤ) : τ.fL E.S (τ.lGap E.S k) = k := fL_lGap E.hS C.q_lip C.hQL k

lemma g_rGap (k : ℤ) : τ.gR E.S E.a (τ.rGap E.S E.a k) = k + 1 :=
  gR_rGap E.hS C.hR0 C.φ_lip C.φR k

 
lemma g_lGap (k : ℤ) : k + 1 ≤ τ.gR E.S E.a (τ.lGap E.S k) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA C.hτ
  exact (fL_lt_gR_lGap E.hS C.hR0 (hψ.sLip E.hA) hψL hψR k).2

 
lemma f_rGap (k : ℤ) : k + 2 ≤ τ.fL E.S (τ.rGap E.S E.a k) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightB C.hτ
  refine (gR_lt_fL_rGap E.hS C.hR0 C.φ_lip C.φR (hψ.sLip E.hB) hψL (fun k => ?_) k).2
  rw [hψR]
  have h1 : (2 : ℤ) ≤ ((E.n + 1 : ℕ) : ℤ) := by have := E.hn; push_cast; omega
  have h2 := E.he
  nlinarith

lemma h_lGap (k : ℤ) : τ.hR E.S E.a (τ.lGap E.S k) = k := by
  unfold hR
  rw [C.f_lGap]
  exact min_eq_left (by linarith [C.g_lGap k])

lemma h_rGap (k : ℤ) : τ.hR E.S E.a (τ.rGap E.S E.a k) = k + 1 := by
  unfold hR
  rw [C.g_rGap]
  exact min_eq_right (by linarith [C.f_rGap k])

lemma q_le_h {X : τ.SFace E.S} (hX : τ.InStrip E.S X) : C.hQ X.1 ≤ τ.hR E.S E.a X :=
  le_hR E.hS C.hR0 C.q_lip C.hQL C.hQR hX

lemma lGap_inj {k k' : ℤ} (h : τ.lGap E.S k = τ.lGap E.S k') : k = k' := by
  have := congrArg (τ.fL E.S) h
  rwa [C.f_lGap, C.f_lGap] at this

lemma rGap_inj {k k' : ℤ} (h : τ.rGap E.S E.a k = τ.rGap E.S E.a k') : k = k' := by
  have := congrArg (τ.gR E.S E.a) h
  rw [C.g_rGap, C.g_rGap] at this
  linarith

lemma lGap_ne_rGap (k k' : ℤ) : τ.lGap E.S k ≠ τ.rGap E.S E.a k' := by
  intro h
  have h1 := C.g_lGap k
  have h2 := C.f_rGap k'
  rw [h, C.g_rGap] at h1
  rw [← h, C.f_lGap] at h2
  linarith

 
lemma det_Q : det (τ.cls C.Q) (τ.curveCls E.S) = E.n + 1 := by
  have h1 := C.hQh.shift (τ.lGap E.S 0).1 (τ.curveCls E.S)
  have h2 := C.hQL (0 + (E.n + 1))
  rw [lGap_add] at h2
  rw [C.hQL] at h1
  change C.hQ (τ.shiftFace (τ.curveCls E.S) (τ.lGap E.S 0).1) = _ at h2
  rw [h1] at h2
  linarith

lemma q_shift (X : τ.SFace E.S) (t : ℤ) :
    C.hQ (τ.sshift E.S (t • τ.curveCls E.S) X).1 = C.hQ X.1 + t * (E.n + 1) := by
  show C.hQ (τ.shiftFace (t • τ.curveCls E.S) X.1) = _
  rw [C.hQh.shift, ← C.det_Q]
  congr 1
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma f_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.fL E.S (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.fL E.S X + t * (E.n + 1) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [add_smul, one_smul, ← sshift_add,
      fL_shift E.hS C.q_lip C.hQL (InStrip.sshift_zsmul E.hS hX t), ih]
    ring
  | pred t ih =>
    have h1 := fL_shift E.hS C.q_lip C.hQL (InStrip.sshift_zsmul E.hS hX (-↑t - 1))
    rw [sshift_add, show (-↑t - 1) • τ.curveCls E.S + τ.curveCls E.S = (-↑t : ℤ) • τ.curveCls E.S by
      rw [sub_smul, one_smul]; abel, ih] at h1
    linarith

lemma g_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.gR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.gR E.S E.a X + t * (E.n + 1) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [add_smul, one_smul, ← sshift_add,
      gR_shift E.hS C.hR0 C.φ_lip C.φR E.ha (InStrip.sshift_zsmul E.hS hX t), ih]
    ring
  | pred t ih =>
    have h1 := gR_shift E.hS C.hR0 C.φ_lip C.φR E.ha (InStrip.sshift_zsmul E.hS hX (-↑t - 1))
    rw [sshift_add, show (-↑t - 1) • τ.curveCls E.S + τ.curveCls E.S = (-↑t : ℤ) • τ.curveCls E.S by
      rw [sub_smul, one_smul]; abel, ih] at h1
    linarith

lemma h_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.hR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.hR E.S E.a X + t * (E.n + 1) := by
  unfold hR
  rw [C.f_shift hX, C.g_shift hX, min_add_add_right]

 

 
lemma sface_eq_shift {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (hY : τ.InStrip E.S Y)
    (h : X.2 = Y.2) (hin : X.2 ≠ E.S.hIn) (hout : X.2 ≠ E.S.hOut) :
    ∃ t : ℤ, Y = τ.sshift E.S (t • τ.curveCls E.S) X :=
  inStrip_sface_eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B E.ha hX hY h hin
    hout

 
lemma vert_shift {u v : D × ℤ × ℤ} (hu : τ.InStripD E.S u) (hv : τ.InStripD E.S v)
    (h : E.S.cut.vert u.1 = E.S.cut.vert v.1) :
    ∃ t : ℤ, SameSV E.S (u.1, u.2 + t • τ.curveCls E.S) v := by
  have hw : SameSV E.S v (u.1, v.2) := sameSV_of_cut_vert rfl h.symm
  have hw' : τ.InStripD E.S (u.1, v.2) := hv.cylReach (cylReach_of_sameSV hw)
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B
    E.ha hu hw' rfl
  refine ⟨t, ?_⟩
  have e : (u.1, u.2 + t • τ.curveCls E.S) = (u.1, v.2) := Prod.ext rfl ht.symm
  rw [e]
  exact hw.symm

end ArcCtx

end SixData

end TorusCoords

end GNW.CMap
end Source_TorusSixArcBase
