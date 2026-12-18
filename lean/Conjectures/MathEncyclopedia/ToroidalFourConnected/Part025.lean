import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part016
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part017

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_PlanarOzekiExpose
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

lemma comp_subset_verts (Z : Finset V) (u : V) : P.comp Z u ⊆ P.verts :=
  fun _ hw => P.mem_verts_of_mem_comp hw

 
noncomputable def outerSeg (u0 v0 : V) (k : ℕ) : Finset V :=
  (Finset.range (k + 1)).image (P.faceSeq u0 v0)

lemma mem_outerSeg {u0 v0 : V} {k : ℕ} {z : V} :
    z ∈ P.outerSeg u0 v0 k ↔ ∃ i, i ≤ k ∧ P.faceSeq u0 v0 i = z := by
  unfold outerSeg
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by simpa [Nat.lt_succ_iff] using hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by simpa [Nat.lt_succ_iff] using hi, rfl⟩

lemma outerSeg_onFace {u0 v0 : V} {k : ℕ} : ∀ p ∈ P.outerSeg u0 v0 k, P.OnFace u0 v0 p := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := P.mem_outerSeg.1 hp
  exact ⟨i, rfl⟩

 
lemma mem_comp_of_reach {Z : Finset V} {u w x : V} (hw : w ∈ P.comp Z u)
    (h : P.ReachIn ↑(P.verts \ Z) w x) : x ∈ P.comp Z u := by
  rw [← P.comp_eq_of_mem hw]
  exact P.mem_comp.2 ⟨P.reachIn_mem_of_mem h (P.comp_subset Z u hw), h⟩

 
lemma comp_exists_adj (hc : P.Connected) {Z : Finset V} {u p0 : V} (hu : u ∈ P.verts \ Z)
    (hp0 : p0 ∈ Z) (hp0v : p0 ∈ P.verts) : ∃ z ∈ P.comp Z u, ∃ p ∈ Z, P.adj z p := by
  have key : ∀ w, P.ReachIn ↑P.verts u w →
      w ∈ P.comp Z u ∨ ∃ z ∈ P.comp Z u, ∃ p ∈ Z, P.adj z p := by
    intro w h
    unfold ReachIn at h
    induction h with
    | refl => exact Or.inl (P.mem_comp_self hu)
    | @tail b c _ hbc ih =>
      rcases ih with hb | h
      · by_cases hcZ : c ∈ Z
        · exact Or.inr ⟨b, hb, c, hcZ, hbc.1⟩
        · exact Or.inl (P.mem_comp_of_adj hb hbc.1 hcZ)
      · exact Or.inr h
  rcases key p0 (hc u (Finset.mem_sdiff.1 hu).1 p0 hp0v) with h | h
  · exact absurd h (P.not_mem_comp_of_mem hp0)
  · exact h

 

 
lemma subRot_eq_rot {K : V → V → Prop} {v w : V} (h : K v (P.rot v w)) :
    P.subRot K v w = P.rot v w := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] w) := ⟨1, one_pos, by simpa using h⟩
  unfold subRot
  rw [dif_pos hex]
  have e : Nat.find hex = 1 :=
    le_antisymm (Nat.find_min' hex ⟨one_pos, by simpa using h⟩) (Nat.find_spec hex).1
  rw [e]; rfl

 

lemma restrict_dartSeq_seg' (D : P.SubData) (u0 v0 : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1))) :
    ∀ t, a + t < b → (P.restrict D).dartSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t =
      (P.faceSeq u0 v0 (a + t), P.faceSeq u0 v0 (a + t + 1)) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [(P.restrict D).dartSeq_succ, ih (by omega), restrict_rot]
    have hk := hK (a + t + 1) (by omega) (by omega)
    have e : P.rot (P.faceSeq u0 v0 (a + t + 1)) (P.faceSeq u0 v0 (a + t)) =
        P.faceSeq u0 v0 (a + t + 1 + 1) := P.rot_faceSeq u0 v0 (a + t)
    dsimp only
    rw [P.subRot_eq_rot (by rw [e]; exact hk), e, show a + (t + 1) = a + t + 1 by omega]

lemma restrict_faceSeq_seg' (D : P.SubData) (u0 v0 : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1))) :
    ∀ t, a + t ≤ b → (P.restrict D).faceSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t =
      P.faceSeq u0 v0 (a + t) := by
  intro t ht
  cases t with
  | zero => rfl
  | succ t =>
    rw [(P.restrict D).faceSeq_succ, P.restrict_dartSeq_seg' D u0 v0 hK t (by omega)]
    rfl

 

section CompFace

variable {P} {Z : Finset V} {u : V}

lemma compGraph_reachIn {a z : V} (ha : a ∈ P.comp Z u) (hz : z ∈ P.comp Z u) :
    (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).ReachIn ↑(P.comp Z u) a z := by
  rw [P.ind_reachIn _ _ subset_rfl]
  exact P.reachIn_of_mem_comp ha hz

lemma compGraph_nbr (hcard : 2 ≤ (P.comp Z u).card) {z : V} (hz : z ∈ P.comp Z u) :
    ∃ w, (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K z w := by
  obtain ⟨z', hz', hne⟩ : ∃ z' ∈ P.comp Z u, z' ≠ z :=
    Finset.exists_mem_ne (by omega) z
  rcases Relation.ReflTransGen.cases_head (compGraph_reachIn hz hz') with h | ⟨c, hc, -⟩
  · exact absurd h.symm hne
  · exact ⟨c, hc.1⟩

lemma compGraph_merged_of_onFace {u0 v0 : V} (h0 : P.adj u0 v0) {z : V} (hz : P.OnFace u0 v0 z) :
    ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z :=
  P.onFace_merged _ h0 hz

lemma compGraph_merged_of_adjZ {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    {z p : V} (hp : p ∈ Z) (hzp : P.adj z p) :
    ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z := by
  obtain ⟨q, hq⟩ :=
    P.onFace_merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) h0 (hZ p hp)
  exact ⟨p, P.merged_around' _ h0 hq (P.not_mem_comp_of_mem hp) (P.adj_symm hzp)⟩

 

theorem compGraph_face {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card) {a b : V}
    (hab : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b)
    (hM : P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b) :
    (∀ z ∈ P.comp Z u, (P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) →
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).OnFace a b z) ∧
    (∀ c d, P.DartOnFace u0 v0 c d → c ∈ P.comp Z u → d ∈ P.comp Z u →
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).DartOnFace a b c d) := by
  have ha : a ∈ P.comp Z u := hab.2.1
  refine ⟨?_, ?_⟩
  · intro z hz hzC
    obtain ⟨q, hq⟩ : ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z := by
      rcases hzC with h | ⟨p, hp, hzp⟩
      · exact compGraph_merged_of_onFace h0 h
      · exact compGraph_merged_of_adjZ h0 hZ hp hzp
    exact P.merged_onFace _ h0 hab hM hq hz (compGraph_nbr hcard hz) (compGraph_reachIn ha hz)
  · intro c d hcd hc hd
    obtain ⟨m, hm⟩ := hcd
    have hMcd := P.merged_dartSeq (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 m
    have hadj := P.dartSeq_adj h0 m
    rw [hm] at hMcd hadj
    have hKcd : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K c d := ⟨hadj, hc, hd⟩
    exact P.merged_sameFace _ h0 hab hKcd hM hMcd (compGraph_reachIn ha hc)

 

lemma compGraph_base {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card)
    (hex : ∃ z ∈ P.comp Z u, P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) :
    ∃ a b, (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b ∧
      P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b := by
  obtain ⟨z, hz, hzC⟩ := hex
  obtain ⟨q, hq⟩ : ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z := by
    rcases hzC with h | ⟨p, hp, hzp⟩
    · exact compGraph_merged_of_onFace h0 h
    · exact compGraph_merged_of_adjZ h0 hZ hp hzp
  obtain ⟨z', hK, hM⟩ := P.exists_kept_merged _ h0 hq (compGraph_nbr hcard hz)
  exact ⟨z, z', hK, hM⟩

 

theorem compGraph_outerFace {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card)
    (hex : ∃ z ∈ P.comp Z u, P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) :
    ∃ a b, (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).adj a b ∧
      (∀ z ∈ P.comp Z u, (P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) →
        (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).OnFace a b z) ∧
      (∀ c d, P.DartOnFace u0 v0 c d → c ∈ P.comp Z u → d ∈ P.comp Z u →
        (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).DartOnFace a b c d) := by
  obtain ⟨a, b, hab, hM⟩ := compGraph_base h0 hZ hcard hex
  exact ⟨a, b, hab, compGraph_face h0 hZ hcard hab hM⟩

 
lemma compGraph_outerDart {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card) {a b : V}
    (hab : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b)
    (hM : P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b) {t : ℕ}
    (ht : P.faceSeq u0 v0 t ∈ P.comp Z u) (ht1 : P.faceSeq u0 v0 (t + 1) ∈ P.comp Z u) :
    (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).DartOnFace a b
      (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) :=
  (compGraph_face h0 hZ hcard hab hM).2 _ _ ⟨t, P.dartSeq_eq u0 v0 t⟩ ht ht1

 
lemma compGraph_faceSeq_seg {u0 v0 : V} (h0 : P.adj u0 v0) {t s : ℕ}
    (hseg : ∀ m, t ≤ m → m ≤ s → P.faceSeq u0 v0 m ∈ P.comp Z u) :
    ∀ r, t + r ≤ s →
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).faceSeq
        (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) r = P.faceSeq u0 v0 (t + r) := by
  intro r hr
  refine P.restrict_faceSeq_seg' _ u0 v0 (b := s) ?_ r hr
  intro m h1 h2
  exact ⟨P.adj_faceSeq h0 m, hseg m h1 (by omega), hseg (m + 1) (by omega) (by omega)⟩

end CompFace

 

section Bridges

variable {P} {Z : Finset V} {u : V}

 
lemma comp_union_eq {T : Finset V} {w : V} (hw : w ∈ P.comp Z u) (hwT : w ∉ T) :
    P.comp (Z ∪ T) w =
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).comp T w := by
  have hsub : (↑(P.comp Z u \ T) : Set V) ⊆ ↑(P.comp Z u) :=
    Finset.coe_subset.2 Finset.sdiff_subset
  have hsub2 : (↑(P.comp Z u \ T) : Set V) ⊆ ↑(P.verts \ (Z ∪ T)) := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_sdiff] at hz ⊢
    refine ⟨P.mem_verts_of_mem_comp hz.1, ?_⟩
    rw [Finset.mem_union, not_or]
    exact ⟨P.not_mem_of_mem_comp hz.1, hz.2⟩
  ext x
  rw [mem_comp, mem_comp, restrict_verts, indData_W, P.ind_reachIn _ _ hsub]
  constructor
  · rintro ⟨-, h⟩
    have key : ∀ y, P.ReachIn ↑(P.verts \ (Z ∪ T)) w y →
        y ∈ P.comp Z u \ T ∧ P.ReachIn ↑(P.comp Z u \ T) w y := by
      intro y hy
      unfold ReachIn at hy
      induction hy with
      | refl => exact ⟨Finset.mem_sdiff.2 ⟨hw, hwT⟩, Relation.ReflTransGen.refl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hb, hr⟩ := ih
        have hc := Finset.mem_sdiff.1 hbc.2.2
        rw [Finset.mem_union, not_or] at hc
        have hcK : c ∈ P.comp Z u := P.mem_comp_of_adj (Finset.mem_sdiff.1 hb).1 hbc.1 hc.2.1
        have hc' : c ∈ P.comp Z u \ T := Finset.mem_sdiff.2 ⟨hcK, hc.2.2⟩
        exact ⟨hc', hr.tail ⟨hbc.1, hb, hc'⟩⟩
    exact key x h
  · rintro ⟨hx, h⟩
    exact ⟨hsub2 hx, P.reachIn_mono hsub2 h⟩

 
lemma att_union_iff {T : Finset V} (hT : T ⊆ P.comp Z u) {w : V} (hw : w ∈ P.comp Z u)
    (hwT : w ∉ T) {p : V} :
    p ∈ P.att (Z ∪ T) w ↔
      (p ∈ Z ∧ ∃ x ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).comp T w,
        P.adj x p) ∨
      p ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).att T w := by
  rw [mem_att, mem_att, comp_union_eq hw hwT, Finset.mem_union]
  constructor
  · rintro ⟨hpZ | hpT, x, hx, hxp⟩
    · exact Or.inl ⟨hpZ, x, hx, hxp⟩
    · refine Or.inr ⟨hpT, x, hx, hxp, ?_, hT hpT⟩
      exact (Finset.mem_sdiff.1 ((P.restrict _).comp_subset T w hx)).1
  · rintro (⟨hpZ, x, hx, hxp⟩ | ⟨hpT, x, hx, hxp⟩)
    · exact ⟨Or.inl hpZ, x, hx, hxp⟩
    · exact ⟨Or.inr hpT, x, hx, hxp.1⟩

 
lemma att_union_subset_of_not_mem {T : Finset V} (hT : T ⊆ P.comp Z u) {w : V}
    (hwK : w ∉ P.comp Z u) : P.att (Z ∪ T) w ⊆ Z := by
  intro p hp
  obtain ⟨hpZT, x, hx, hxp⟩ := P.mem_att.1 hp
  rcases Finset.mem_union.1 hpZT with h | hpT
  · exact h
  · exfalso
    have hxZT := P.not_mem_of_mem_comp hx
    rw [Finset.mem_union, not_or] at hxZT
    have hxK : x ∈ P.comp Z u := P.mem_comp_of_adj (hT hpT) (P.adj_symm hxp) hxZT.1
    have hwx : w ∈ P.comp (Z ∪ T) x := P.mem_comp_symm hx
    rw [comp_union_eq hxK hxZT.2] at hwx
    exact hwK (Finset.mem_sdiff.1 ((P.restrict _).comp_subset T x hwx)).1

 

theorem claim3_first {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card) {a b : V}
    (hab : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b)
    (hM : P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b)
    {T : Finset V} (hT : T ⊆ P.comp Z u)
    (hTc : (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).Controls T
      {z | (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).OnFace a b z})
    {w : V} (hw : w ∈ P.comp Z u) (hwT : w ∉ T)
    (hB : (∃ p ∈ Z, p ∈ P.att (Z ∪ T) w) ∨ ∃ x ∈ P.comp (Z ∪ T) w, P.OnFace u0 v0 x) :
    ((P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).att T w).card ≤ 2 := by
  have hface := (compGraph_face h0 hZ hcard hab hM).1
  have hwH : w ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).verts \ T :=
    Finset.mem_sdiff.2 ⟨hw, hwT⟩
  have hxK : ∀ x ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).comp T w,
      x ∈ P.comp Z u := fun x hx => (Finset.mem_sdiff.1 ((P.restrict _).comp_subset T w hx)).1
  rcases hB with ⟨p, hpZ, hp⟩ | ⟨x, hx, hxC⟩
  · rcases (att_union_iff hT hw hwT).1 hp with ⟨-, x, hx, hxp⟩ | hp'
    · exact hTc w hwH ⟨x, hx, hface x (hxK x hx) (Or.inr ⟨p, hpZ, hxp⟩)⟩
    · exfalso
      exact P.not_mem_comp_of_mem hpZ (hT ((P.restrict _).att_subset T w hp'))
  · rw [comp_union_eq hw hwT] at hx
    exact hTc w hwH ⟨x, hx, hface x (hxK x hx) (Or.inl hxC)⟩

end Bridges

end PGraph

end GNW
end Source_PlanarOzekiExpose

section Source_PlanarOzekiGen
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

lemma OzekiGProp.apply {Q : PGraph V} (h : OzekiGProp Q) {u0 v0 x y : V} (r : OzReq V)
    (h0 : Q.adj u0 v0) (hx : Q.OnFace u0 v0 x) (hy : y ∈ Q.verts) (hyf : Q.OnFace u0 v0 y)
    (hxy : x ≠ y) (hr : Q.ReqOn u0 v0 r) (hp : ∃ l, Q.IsPathFT l x y ∧ r.holds l) :
    ∃ l, Q.IsPathFT l x y ∧ r.holds l ∧ Q.IsTutte l.toFinset ∧
      Q.Controls l.toFinset {z | Q.OnFace u0 v0 z} :=
  h r h0 hx hy hyf hxy hr hp

lemma ozekiI_of_G {Q : PGraph V} (h : OzekiGProp Q) : OzekiIProp Q := by
  intro u0 v0 x y a b h0 hx hy hyf hxy hab hpath
  exact h.apply (OzReq.edge a b) h0 hx hy hyf hxy hab hpath

 

theorem ozekiG_step' (Q : PGraph V) (hI2 : Q.TwoConnected → OzekiIProp Q)
    (hsmall : ∀ Q' : PGraph V, Q'.verts.card < Q.verts.card → OzekiGProp Q') :
    OzekiGProp Q := by
  intro u0 v0 x y r h0 hx hy hyf hxy hrOn hpath
  obtain ⟨l0, hl0, hl0r⟩ := hpath
  have hxv : x ∈ Q.verts := hl0.first_mem_verts
  by_cases h3 : Q.verts.card < 3
  · 
    refine ⟨l0, hl0, hl0r, Q.tutte_controls_of_verts_subset ?_ _⟩
    have hsub : ({x, y} : Finset V) ⊆ Q.verts := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hxv
      · rw [Finset.mem_singleton.1 hz]; exact hy
    have hcard2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
    have heq : ({x, y} : Finset V) = Q.verts := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq]
    intro z hz
    rw [List.mem_toFinset]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hl0.first_mem
    · rw [Finset.mem_singleton.1 hz]; exact hl0.last_mem
  by_cases h2 : Q.TwoConnected
  · 
    cases r with
    | none =>
      obtain ⟨a, b, hab, hp⟩ := Q.twoConn_none_edge h2 h0 hx hy hxy
      obtain ⟨T, hT, -, hTt, hTc⟩ := hI2 h2 h0 hx hy hyf hxy hab hp
      exact ⟨T, hT, trivial, hTt, hTc⟩
    | edge a b =>
      have hab : Q.DartOnFace u0 v0 a b := hrOn
      have hl0r' : UsesEdge l0 a b := hl0r
      exact hI2 h2 h0 hx hy hyf hxy hab ⟨l0, hl0, hl0r'⟩
    | vert w =>
      have hw : Q.OnFace u0 v0 w := hrOn
      by_cases hwx : w = x
      · obtain ⟨a, b, hab, hp⟩ := Q.twoConn_none_edge h2 h0 hx hy hxy
        obtain ⟨T, hT, -, hTt, hTc⟩ := hI2 h2 h0 hx hy hyf hxy hab hp
        refine ⟨T, hT, ?_, hTt, hTc⟩
        show w ∈ T
        rw [hwx]; exact hT.first_mem
      · obtain ⟨a, b, hab, hwab, hp⟩ := Q.twoConn_vert_edge h2 h0 hx hy hxy hw hwx
        obtain ⟨T, hT, hTe, hTt, hTc⟩ := hI2 h2 h0 hx hy hyf hxy hab hp
        refine ⟨T, hT, ?_, hTt, hTc⟩
        show w ∈ T
        rcases hwab with rfl | rfl
        · exact hTe.mem_left
        · exact hTe.mem_right
  · 
    obtain ⟨W, v, hW, hxW, hvW, hcard, hbd, hreach, hcase⟩ :=
      Q.exists_split h2 (by omega) hxv hy hxy (hl0.reachIn fun z hz => hl0.mem_verts hz)
    have hMx := Q.onFace_merged (Q.indData W hW) h0 hx
    rcases hcase with hyW | ⟨hxv', hyW, hconnQ⟩
    · 
      have hl0W := path_mem_W hbd hl0 hxW hyW
      obtain ⟨x1, hK, hM, hconn, hnbr⟩ := side_setup hW hbd h0 hxW hyW hxy hreach hMx
      obtain ⟨T, hT, hTr, hTt, hTc⟩ :=
        (hsmall (Q.restrict (Q.indData W hW)) hcard).apply (u0 := x) (v0 := x1) (x := x) (y := y)
          r hK ⟨0, rfl⟩ hyW (side_onFace hW h0 hK hM hconn hnbr hyW (Q.onFace_merged _ h0 hyf))
          hxy (side_req hW h0 hK hM hconn hnbr hrOn hl0.isPath hl0W hl0r)
          ⟨l0, (Q.ind_isPathFT_iff W hW).2 ⟨hl0, hl0W⟩, hl0r⟩
      obtain ⟨hT', hTW⟩ := (Q.ind_isPathFT_iff W hW).1 hT
      have hS : T.toFinset ⊆ W := fun z hz => hTW z (List.mem_toFinset.1 hz)
      exact ⟨T, hT', hTr, lift_case1 hW h0 hK hM hconn hnbr hbd hS hTt hTc⟩
    · 
      have hW2 : insert v (Q.verts \ W) ⊆ Q.verts :=
        Finset.insert_subset (hW hvW) Finset.sdiff_subset
      have hbd2 : Q.Bdry (insert v (Q.verts \ W)) v := by
        intro p q hpq hp hq
        by_contra hpv
        have hpW : p ∉ W := by
          rcases Finset.mem_insert.1 hp with h | h
          · exact absurd h hpv
          · exact (Finset.mem_sdiff.1 h).2
        have hqW : q ∈ W := by
          by_contra hqW
          exact hq (Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨Q.adj_mem' hpq, hqW⟩))
        have hqv : q ≠ v := fun h => hq (h ▸ Finset.mem_insert_self _ _)
        exact hqv (hbd (Q.adj_symm hpq) hqW hpW)
      have hW12 : ∀ z, z ∈ W → z ∈ insert v (Q.verts \ W) → z = v := by
        intro z hz hz2
        rcases Finset.mem_insert.1 hz2 with h | h
        · exact h
        · exact absurd hz (Finset.mem_sdiff.1 h).2
      have hy2 : y ∈ insert v (Q.verts \ W) :=
        Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hy, hyW⟩)
      have hcard2 : (insert v (Q.verts \ W)).card < Q.verts.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hW2]
        exact ⟨x, hxv, fun h => hxv' (hW12 x hxW h)⟩
      have hvy : v ≠ y := fun h => hyW (h ▸ hvW)
      have hvl0 : v ∈ l0 := by
        by_contra hvl
        exact hyW (pathFT_mem_W hbd hl0 hxW
          (fun z hz hzv => hvl (hzv ▸ mem_of_mem_dropLast' hz)) y hl0.last_mem)
      obtain ⟨l₁, l₂, hl0e, hP1, hP2⟩ := hl0.exists_split hvl0
      have hnd := hl0.isPath.nodup
      rw [hl0e] at hnd
      have hv1 : v ∉ l₁ := fun h => List.disjoint_of_nodup_append hnd h List.mem_cons_self
      have hv2 : v ∉ l₂ := (List.nodup_cons.1 (hnd.sublist (List.sublist_append_right _ _))).1
      have hP1W : ∀ z ∈ l₁ ++ [v], z ∈ W := pathFT_mem_W hbd hP1 hxW (by
        rw [List.dropLast_concat]; intro z hz hzv; exact hv1 (hzv ▸ hz))
      have hP2W : ∀ z ∈ v :: l₂, z ∈ insert v (Q.verts \ W) := by
        have h := pathFT_mem_W hbd2 hP2.reverse hy2 (by
          rw [List.reverse_cons, List.dropLast_concat]
          intro z hz hzv; exact hv2 (hzv ▸ List.mem_reverse.1 hz))
        intro z hz; exact h z (List.mem_reverse.2 hz)
      
      rw [hl0e] at hl0r
      obtain ⟨r1, r2, hr1, hr2, hrOn1, hrOn2, hrr⟩ : ∃ r1 r2 : OzReq V,
          r1.holds (l₁ ++ [v]) ∧ r2.holds (v :: l₂) ∧ Q.ReqOn u0 v0 r1 ∧ Q.ReqOn u0 v0 r2 ∧
          (r1 = r ∨ r2 = r) := by
        rcases OzReq.holds_split hl0r with h | h
        · exact ⟨r, .none, h, trivial, hrOn, trivial, Or.inl rfl⟩
        · exact ⟨.none, r, trivial, h, trivial, hrOn, Or.inr rfl⟩
      
      obtain ⟨x1, hK1, hM1, hconn1, hnbr1⟩ := side_setup hW hbd h0 hxW hvW hxv' hreach hMx
      
      have hMv1 : ∃ p, Q.Merged (Q.indData W hW) u0 v0 p v := by
        obtain ⟨p, hp⟩ := Q.onFace_merged (Q.indData W hW) h0 hyf
        exact Q.merged_exit (Q.indData W hW) h0 hbd
          (hl0.reverse.reachIn (A := ↑Q.verts) fun z hz => hl0.mem_verts (List.mem_reverse.1 hz))
          hxW p hp hyW
      have hMv : ∃ p, Q.Merged (Q.indData (insert v (Q.verts \ W)) hW2) u0 v0 p v := by
        obtain ⟨p, hp⟩ := Q.onFace_merged (Q.indData (insert v (Q.verts \ W)) hW2) h0 hx
        exact Q.merged_exit (Q.indData (insert v (Q.verts \ W)) hW2) h0 hbd2
          (hl0.reachIn (A := ↑Q.verts) fun z hz => hl0.mem_verts hz) hy2 p hp
          (fun h => hxv' (hW12 x hxW h))
      obtain ⟨v1, hK2, hM2, hconn2, hnbr2⟩ := side_setup hW2 hbd2 h0 (Finset.mem_insert_self _ _)
        hy2 hvy (fun z hz => hconnQ v (hW hvW) z (hW2 hz)) hMv
      obtain ⟨T1, hT1, hT1r, hT1t, hT1c⟩ :=
        (hsmall (Q.restrict (Q.indData W hW)) hcard).apply (u0 := x) (v0 := x1) (x := x) (y := v)
          r1 hK1 ⟨0, rfl⟩ hvW (side_onFace hW h0 hK1 hM1 hconn1 hnbr1 hvW hMv1)
          hxv' (side_req hW h0 hK1 hM1 hconn1 hnbr1 hrOn1 hP1.isPath hP1W hr1)
          ⟨_, (Q.ind_isPathFT_iff W hW).2 ⟨hP1, hP1W⟩, hr1⟩
      obtain ⟨T2, hT2, hT2r, hT2t, hT2c⟩ :=
        (hsmall (Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)) hcard2).apply
          (u0 := v) (v0 := v1) (x := v) (y := y)
          r2 hK2 ⟨0, rfl⟩ hy2 (side_onFace hW2 h0 hK2 hM2 hconn2 hnbr2 hy2 (Q.onFace_merged _ h0 hyf))
          hvy (side_req hW2 h0 hK2 hM2 hconn2 hnbr2 hrOn2 hP2.isPath hP2W hr2)
          ⟨_, (Q.ind_isPathFT_iff (insert v (Q.verts \ W)) hW2).2 ⟨hP2, hP2W⟩, hr2⟩
      obtain ⟨hT1', hT1W⟩ := (Q.ind_isPathFT_iff W hW).1 hT1
      obtain ⟨hT2', hT2W⟩ := (Q.ind_isPathFT_iff (insert v (Q.verts \ W)) hW2).1 hT2
      have hT := Q.isPathFT_append hT1' hT2' (fun z h1 h2 => hW12 z (hT1W z h1) (hT2W z h2))
      refine ⟨T1 ++ T2.tail, hT, ?_, ?_⟩
      · rcases hrr with rfl | rfl
        · exact hT1r.mono (List.prefix_append _ _).isInfix
        · exact hT2r.mono (suffix_append_tail hT1'.2.2 hT2'.2.1).isInfix
      · have hvT : v ∈ (T1 ++ T2.tail).toFinset :=
          List.mem_toFinset.2 (List.mem_append_left _ hT1'.last_mem)
        obtain ⟨t2, ht2⟩ := List.head?_eq_some_iff.1 hT2'.2.1
        have hvt : v ∉ t2 := by
          have h := hT2'.isPath.nodup; rw [ht2] at h; exact (List.nodup_cons.1 h).1
        have hc1 : ∀ z ∈ (Q.restrict (Q.indData W hW)).verts,
            z ∈ T1.toFinset ↔ z ∈ (T1 ++ T2.tail).toFinset := by
          intro z hz
          rw [List.mem_toFinset, List.mem_toFinset, List.mem_append, ht2, List.tail_cons]
          constructor
          · exact Or.inl
          · rintro (h | h)
            · exact h
            · exfalso
              have hz2 := hT2W z (by rw [ht2]; exact List.mem_cons_of_mem _ h)
              have hzv := hW12 z hz hz2
              rw [hzv] at h; exact hvt h
        have hc2 : ∀ z ∈ (Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)).verts,
            z ∈ T2.toFinset ↔ z ∈ (T1 ++ T2.tail).toFinset := by
          intro z hz
          rw [List.mem_toFinset, List.mem_toFinset, List.mem_append, ht2, List.tail_cons,
            List.mem_cons]
          constructor
          · rintro (h | h)
            · rw [h]; exact Or.inl hT1'.last_mem
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (hW12 z (hT1W z h) hz)
            · exact Or.inr h
        rw [(Q.restrict (Q.indData W hW)).isTutte_congr hc1] at hT1t
        rw [(Q.restrict (Q.indData W hW)).controls_congr hc1] at hT1c
        rw [(Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)).isTutte_congr hc2] at hT2t
        rw [(Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)).controls_congr hc2] at hT2c
        apply Q.tutte_controls_of_forall
        intro u hu
        have huS := (Finset.mem_sdiff.1 hu).2
        by_cases huW : u ∈ W
        · exact lift_side hW h0 hK1 hM1 hconn1 hnbr1 hbd (Or.inl hvT) hT1t hT1c
            (Finset.mem_sdiff.2 ⟨huW, huS⟩)
        · have huW2 : u ∈ insert v (Q.verts \ W) :=
            Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hu).1, huW⟩)
          exact lift_side hW2 h0 hK2 hM2 hconn2 hnbr2 hbd2 (Or.inl hvT) hT2t hT2c
            (Finset.mem_sdiff.2 ⟨huW2, huS⟩)

 
theorem ozekiG_of_I_lt (n : ℕ) (h : ∀ Q : PGraph V, Q.verts.card < n → OzekiIProp Q) :
    ∀ Q : PGraph V, Q.verts.card < n → OzekiGProp Q := by
  suffices key : ∀ m, ∀ Q : PGraph V, Q.verts.card = m → m < n → OzekiGProp Q from
    fun Q hQ => key _ Q rfl hQ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Q hQ hmn
    exact ozekiG_step' Q (fun _ => h Q (by omega))
      (fun Q' hQ' => ih _ (by omega) Q' rfl (by omega))

 
theorem ozekiG_of_IH {P : PGraph V} {R : PGraph V → Prop}
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiIProp Q ∧ R Q) :
    ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q :=
  ozekiG_of_I_lt _ fun Q hQ => (hIH Q hQ).1

end PGraph

end GNW
end Source_PlanarOzekiGen

section Source_PlanarParallel
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

private lemma bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

private lemma bool_ne_not (x : Bool) : x ≠ !x := by
  cases x <;> decide

 
lemma reachIn_of_mem_isChain {A : Set V} :
    ∀ (l : List V) (x : V), (x :: l).IsChain P.adj → (∀ z ∈ x :: l, z ∈ A) →
      ∀ z ∈ x :: l, P.ReachIn A x z
  | [], x, _, _, z, hz => by rw [List.mem_singleton.1 hz]; exact P.reachIn_refl A x
  | b :: t, x, hc, hA, z, hz => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hz with rfl | hz
    · exact P.reachIn_refl A _
    · exact Relation.ReflTransGen.head ⟨hc.1, hA x (by simp), hA b (by simp)⟩
        (reachIn_of_mem_isChain t b hc.2 (fun w hw => hA w (List.mem_cons_of_mem _ hw)) z hz)

 

private lemma theta_half {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {a b : ℕ}
    (hab : a < b) (hbn : b < n) {v1 v2 : V} {L1 : List V}
    (h1 : P.IsPath (P.faceSeq u0 v0 a :: v1 :: (L1 ++ [P.faceSeq u0 v0 b])))
    (h1A : ∀ z ∈ v1 :: L1, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t)
    (hv2n : v2 ∉ v1 :: L1) (hv2arc : ∀ t, a ≤ t → t ≤ b → v2 ≠ P.faceSeq u0 v0 t)
    (hadj2 : P.adj (P.faceSeq u0 v0 a) v2) {o : ℕ}
    (hq : P.ReachIn {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} v2
      (P.faceSeq u0 v0 o))
    (hex1 : ∃ m, (P.rot (P.faceSeq u0 v0 a))^[m] (P.faceSeq u0 v0 (a + 1)) = v1)
    (hex2 : ∃ m, (P.rot (P.faceSeq u0 v0 a))^[m] (P.faceSeq u0 v0 (a + 1)) = v2) :
    ¬ Nat.find hex2 < Nat.find hex1 := by
  classical
  intro hlt
  obtain ⟨hadj0, -, -, hinj⟩ := hC
  set c := P.faceSeq u0 v0 with hcdef
  have hcadj : ∀ m, P.adj (c m) (c (m + 1)) := P.adj_faceSeq hadj0
  
  have hch1 := h1.2.1
  have hnd1 := h1.2.2.1
  have hv1 : P.adj (c a) v1 := (List.isChain_cons_cons.1 hch1).1
  have hch1' : (v1 :: (L1 ++ [c b])).IsChain P.adj := (List.isChain_cons_cons.1 hch1).2
  have hlast : (v1 :: (L1 ++ [c b])).getLast (List.cons_ne_nil _ _) = c b := by simp
  let W1 : P.toSG.Walk (c a) (c b) := SimpleGraph.Walk.cons (P.toSG_adj hv1)
    ((P.listWalk v1 (L1 ++ [c b]) hch1').copy rfl hlast)
  have hW1supp : W1.support = c a :: v1 :: (L1 ++ [c b]) := by
    simp only [W1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      P.support_listWalk]
  have hW1 : W1.IsPath := by rw [SimpleGraph.Walk.isPath_def, hW1supp]; exact hnd1
  have hW1e : ∀ y, s(c a, y) ∈ W1.edges ↔ y = v1 := by
    intro y
    simp only [W1, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Sym2.congr_right.1 h
      · exfalso
        have := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h
        rw [P.support_listWalk] at this
        exact (List.nodup_cons.1 hnd1).1 this
    · rintro rfl; exact Or.inl rfl
  
  have hba : a + (b - a) = b := by omega
  let WA : P.toSG.Walk (c a) (c b) := (P.seqWalk c hcadj a (b - a)).copy rfl (congrArg c hba)
  have hWA : WA.IsPath := by
    simp only [WA, SimpleGraph.Walk.isPath_copy]
    exact P.isPath_seqWalk c hcadj a (b - a) (fun s t hs ht e => by
      have := hinj (a + s) (a + t) (by omega) (by omega) e; omega)
  have memA : ∀ x, x ∈ WA.support ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ x = c t := by
    intro x
    simp only [WA, SimpleGraph.Walk.support_copy, P.mem_support_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  have edgeA : ∀ e, e ∈ WA.edges ↔ ∃ t, a ≤ t ∧ t < b ∧ e = s(c t, c (t + 1)) := by
    intro e
    simp only [WA, SimpleGraph.Walk.edges_copy, P.mem_edges_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  
  let E : V → V → Prop := fun x y => ¬ (s(x, y) ∈ W1.edges ↔ s(x, y) ∈ WA.edges)
  obtain ⟨s, hface, hflip⟩ := P.jordan E
    (fun {x y} h => by simp only [E] at h ⊢; rwa [Sym2.eq_swap (a := y)])
    (fun {x y} h => by
      simp only [E] at h
      by_cases hA : s(x, y) ∈ W1.edges
      · exact W1.adj_of_mem_edges hA
      · have hB : s(x, y) ∈ WA.edges := by
          by_contra hB; exact h (iff_of_false hA hB)
        exact WA.adj_of_mem_edges hB)
    (fun v => by convert P.even_xor W1 WA hW1.isTrail hWA.isTrail v)
  have hσ : ∀ m, s (c m) (c (m + 1)) = s u0 v0 := fun m => side_dartSeq hface hadj0 m
  
  have hfree : ∀ x, x ∉ v1 :: L1 → (∀ t, a ≤ t → t ≤ b → x ≠ c t) → ∀ y, ¬ E x y := by
    intro x hx1 hxA y hE
    simp only [E] at hE
    by_cases hA : s(x, y) ∈ W1.edges
    · have := W1.fst_mem_support_of_mem_edges hA
      rw [hW1supp] at this
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
      rcases this with h | h | h | h
      · exact hxA a le_rfl hab.le h
      · exact hx1 (by rw [h]; exact List.mem_cons_self)
      · exact hx1 (List.mem_cons_of_mem _ h)
      · exact hxA b hab.le le_rfl h
    · have hB : s(x, y) ∈ WA.edges := by
        by_contra hB; exact hE (iff_of_false hA hB)
      obtain ⟨t, h1', h2', e⟩ := (memA x).1 (WA.fst_mem_support_of_mem_edges hB)
      exact hxA t h1' h2' e
  
  have hy1 : P.adj (c a) (c (a + 1)) := hcadj a
  have hv1y1 : v1 ≠ c (a + 1) := h1A v1 List.mem_cons_self (a + 1) (by omega) (by omega)
  have hEa : ∀ y, E (c a) y ↔ y = c (a + 1) ∨ y = v1 := by
    intro y
    have hAy : s(c a, y) ∈ WA.edges ↔ y = c (a + 1) := by
      rw [edgeA]
      constructor
      · rintro ⟨t, ht1, ht2, e⟩
        rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have := hinj a t (by omega) (by omega) e1; subst this; exact e2
        · have := hinj a (t + 1) (by omega) (by omega) e1; omega
      · rintro rfl; exact ⟨a, le_rfl, hab, rfl⟩
    simp only [E, hW1e, hAy]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      exact h ⟨fun h' => absurd h' hc.2, fun h' => absurd h' hc.1⟩
    · rintro (rfl | rfl)
      · intro h; exact hv1y1 (h.2 rfl).symm
      · intro h; exact hv1y1 (h.1 rfl)
  
  have hm1spec : (P.rot (c a))^[Nat.find hex1] (c (a + 1)) = v1 := Nat.find_spec hex1
  have hm2spec : (P.rot (c a))^[Nat.find hex2] (c (a + 1)) = v2 := Nat.find_spec hex2
  have hmid : ∀ m', 0 < m' → m' < Nat.find hex1 →
      ¬ E (c a) ((P.rot (c a))^[m'] (c (a + 1))) := by
    intro m' hpos hlt' hE
    rcases (hEa _).1 hE with h | h
    · have e1 := hm1spec
      rw [show Nat.find hex1 = (Nat.find hex1 - m') + m' by omega, Function.iterate_add_apply,
        h] at e1
      exact Nat.find_min hex1 (show Nat.find hex1 - m' < Nat.find hex1 by omega) e1
    · exact Nat.find_min hex1 hlt' h
  have hv2y1 : v2 ≠ c (a + 1) := hv2arc (a + 1) (by omega) (by omega)
  obtain ⟨m2', hm2'⟩ : ∃ k, Nat.find hex2 = k + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex2) with h | h
    · rw [h] at hm2spec; exact absurd hm2spec.symm hv2y1
    · exact ⟨Nat.find hex2 - 1, by omega⟩
  
  have hsv2 : s (c a) v2 = !(s u0 v0) := by
    have hy1' : P.adj (c a) (P.rot (c a) (c (a + 1))) := P.rot_adj hy1
    have harc := side_arc hface hflip hy1' m2' (fun m' hm' => by
      have := hmid (m' + 1) (by omega) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e : (P.rot (c a))^[m2'] (P.rot (c a) (c (a + 1))) = v2 := by
      rw [← hm2spec, hm2', Function.iterate_succ_apply]
    rw [e] at harc
    rw [harc, hface (P.adj_symm hy1)]
    have hf := (hflip hy1).2 ((hEa _).2 (Or.inl rfl))
    rw [hσ a] at hf
    exact bool_eq_not_of_ne (Ne.symm hf)
  
  have hv2A : v2 ∈ {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ c t} := ⟨hv2n, hv2arc⟩
  have hoA := P.reachIn_mem_of_mem hq hv2A
  have hgood : ∀ x, P.ReachIn {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ c t} (c o) x →
      ∀ w, P.adj x w → s x w = s u0 v0 := by
    intro x hx
    unfold ReachIn at hx
    induction hx with
    | refl =>
      intro w hw
      rw [side_const hface hflip (hcadj o) hw (fun w' _ => hfree _ hoA.1 hoA.2 w')]
      exact hσ o
    | @tail x' x'' _ hst ih =>
      intro w hw
      obtain ⟨hxy, hx'A, hx''A⟩ := hst
      have e1 : s x'' x' = s u0 v0 := by
        rw [side_symm_of_not hflip hxy (hfree _ hx'A.1 hx'A.2 _)]; exact ih x'' hxy
      rw [side_const hface hflip (P.adj_symm hxy) hw (fun w' _ => hfree _ hx''A.1 hx''A.2 w')]
      exact e1
  have e1 : s v2 (c a) = s u0 v0 := hgood v2 (P.reachIn_symm hq) (c a) (P.adj_symm hadj2)
  have e2 : s (c a) v2 = s v2 (c a) :=
    side_symm_of_not hflip (P.adj_symm hadj2) (hfree _ hv2A.1 hv2A.2 _)
  rw [e2, e1] at hsv2
  exact bool_ne_not _ hsv2

 

theorem faceCycle_theta {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {a b : ℕ}
    (hab : a < b) (hbn : b < n) {v1 v2 : V} {L1 L2 : List V}
    (h1 : P.IsPath (P.faceSeq u0 v0 a :: v1 :: (L1 ++ [P.faceSeq u0 v0 b])))
    (h2 : P.IsPath (P.faceSeq u0 v0 a :: v2 :: (L2 ++ [P.faceSeq u0 v0 b])))
    (h1A : ∀ z ∈ v1 :: L1, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t)
    (h2A : ∀ z ∈ v2 :: L2, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t)
    (h12 : ∀ z ∈ v1 :: L1, z ∉ v2 :: L2) {o1 o2 : ℕ}
    (hq1 : ∃ z ∈ v1 :: L1, P.ReachIn
      {z | z ∉ v2 :: L2 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} z (P.faceSeq u0 v0 o1))
    (hq2 : ∃ z ∈ v2 :: L2, P.ReachIn
      {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} z (P.faceSeq u0 v0 o2)) :
    False := by
  have hy1 : P.adj (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) := P.adj_faceSeq hC.1 a
  have hv1 : P.adj (P.faceSeq u0 v0 a) v1 := (List.isChain_cons_cons.1 h1.2.1).1
  have hv2 : P.adj (P.faceSeq u0 v0 a) v2 := (List.isChain_cons_cons.1 h2.2.1).1
  have hex1 := P.rot_orbit hy1 hv1
  have hex2 := P.rot_orbit hy1 hv2
  
  have hreach : ∀ {v : V} {L L' : List V},
      P.IsPath (P.faceSeq u0 v0 a :: v :: (L ++ [P.faceSeq u0 v0 b])) →
      (∀ z ∈ v :: L, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t) → (∀ z ∈ v :: L, z ∉ L') →
      ∀ {o : ℕ}, (∃ z ∈ v :: L, P.ReachIn
        {z | z ∉ L' ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} z (P.faceSeq u0 v0 o)) →
      P.ReachIn {z | z ∉ L' ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} v
        (P.faceSeq u0 v0 o) := by
    intro v L L' hp hA hdisj o ⟨z, hz, hr⟩
    have hch : (v :: L).IsChain P.adj := by
      have := (List.isChain_cons_cons.1 hp.2.1).2
      exact this.subsegment ⟨[], [P.faceSeq u0 v0 b], by simp⟩
    refine P.reachIn_trans (P.reachIn_of_mem_isChain L v hch ?_ z hz) hr
    intro w hw
    exact ⟨hdisj w hw, hA w hw⟩
  have hv2n : v2 ∉ v1 :: L1 := fun h => h12 v2 h List.mem_cons_self
  have hv1n : v1 ∉ v2 :: L2 := h12 v1 List.mem_cons_self
  have r1 := P.theta_half hC hab hbn h1 h1A hv2n (h2A v2 List.mem_cons_self) hv2
    (hreach h2 h2A (fun z hz h => h12 z h hz) hq2) hex1 hex2
  have r2 := P.theta_half hC hab hbn h2 h2A hv1n (h1A v1 List.mem_cons_self) hv1
    (hreach h1 h1A h12 hq1) hex2 hex1
  have hne : Nat.find hex1 ≠ Nat.find hex2 := by
    intro e
    have h' := Nat.find_spec hex1
    rw [e, Nat.find_spec hex2] at h'
    exact hv1n (by rw [← h']; exact List.mem_cons_self)
  omega

 

theorem faceCycle_parallel_bridges {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {a b : ℕ} (hab : a < b) (hbn : b < n)
    (harc : ∀ t, a ≤ t → t ≤ b → P.faceSeq u0 v0 t ∈ S)
    (hua : P.faceSeq u0 v0 a ∈ P.att S u) (hub : P.faceSeq u0 v0 b ∈ P.att S u)
    (hwa : P.faceSeq u0 v0 a ∈ P.att S w) (hwb : P.faceSeq u0 v0 b ∈ P.att S w)
    {du dw : V} (hdu : du ∈ P.comp S u) (hdw : dw ∈ P.comp S w) {o1 o2 : ℕ}
    (hq1 : P.ReachIn {z | z ∉ P.comp S w ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} du
      (P.faceSeq u0 v0 o1))
    (hq2 : P.ReachIn {z | z ∉ P.comp S u ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} dw
      (P.faceSeq u0 v0 o2)) : False := by
  have hd := P.comp_disjoint_of_not_mem hw
  have hinj := hC.2.2.2
  have hcab : P.faceSeq u0 v0 a ≠ P.faceSeq u0 v0 b := fun e => by
    have := hinj a b (by omega) hbn e; omega
  
  have arch : ∀ {r : V}, P.faceSeq u0 v0 a ∈ P.att S r → P.faceSeq u0 v0 b ∈ P.att S r →
      ∃ v L, P.IsPath (P.faceSeq u0 v0 a :: v :: (L ++ [P.faceSeq u0 v0 b])) ∧
        ∀ z ∈ v :: L, z ∈ P.comp S r := by
    intro r hra hrb
    obtain ⟨-, x, hx, hxa⟩ := P.mem_att.1 hra
    obtain ⟨-, y, hy, hyb⟩ := P.mem_att.1 hrb
    obtain ⟨L, hL, hLc⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hx hy)
      (P.mem_verts_of_mem_comp hx) hx
    have hbL : P.faceSeq u0 v0 b ∉ L := fun h =>
      P.not_mem_of_mem_comp (hLc _ h) (harc b hab.le le_rfl)
    have haL : P.faceSeq u0 v0 a ∉ L ++ [P.faceSeq u0 v0 b] := by
      rw [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => P.not_mem_of_mem_comp (hLc _ h) (harc a le_rfl hab.le), hcab⟩
    have hp := (hL.concat hyb hbL).cons (P.adj_symm hxa) haL
    obtain ⟨L', rfl⟩ := List.head?_eq_some_iff.1 hL.2.1
    exact ⟨x, L', hp.1, hLc⟩
  have hnotarc : ∀ {r z : V}, z ∈ P.comp S r → ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t := by
    intro r z hz t h1 h2 e
    exact P.not_mem_of_mem_comp hz (by rw [e]; exact harc t h1 h2)
  obtain ⟨v1, L1, hp1, hc1⟩ := arch hua hub
  obtain ⟨v2, L2, hp2, hc2⟩ := arch hwa hwb
  refine P.faceCycle_theta (o1 := o1) (o2 := o2) hC hab hbn hp1 hp2 (fun z hz => hnotarc (hc1 z hz))
    (fun z hz => hnotarc (hc2 z hz))
    (fun z hz hz2 => Finset.disjoint_left.1 hd (hc1 z hz) (hc2 z hz2)) ?_ ?_
  · refine ⟨v1, List.mem_cons_self, P.reachIn_trans ?_ (P.reachIn_mono ?_ hq1)⟩
    · refine P.reachIn_mono ?_ (P.reachIn_of_mem_comp (hc1 v1 List.mem_cons_self) hdu)
      intro z hz
      exact ⟨fun h => Finset.disjoint_left.1 hd hz (hc2 z h), hnotarc hz⟩
    · intro z hz
      exact ⟨fun h => hz.1 (hc2 z h), hz.2⟩
  · refine ⟨v2, List.mem_cons_self, P.reachIn_trans ?_ (P.reachIn_mono ?_ hq2)⟩
    · refine P.reachIn_mono ?_ (P.reachIn_of_mem_comp (hc2 v2 List.mem_cons_self) hdw)
      intro z hz
      exact ⟨fun h => Finset.disjoint_left.1 hd (hc1 z h) hz, hnotarc hz⟩
    · intro z hz
      exact ⟨fun h => hz.1 (hc1 z h), hz.2⟩

end PGraph

end GNW
end Source_PlanarParallel
