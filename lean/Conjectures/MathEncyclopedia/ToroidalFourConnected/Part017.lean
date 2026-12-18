import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part006
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part007

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_PlanarThomasYuFacts
open Classical

namespace GNW

 
def CycUses {V : Type*} (l : List V) (a b : V) : Prop :=
  UsesEdge l a b ∨ ∃ x y, l.head? = some x ∧ l.getLast? = some y ∧ s(x, y) = s(a, b)

namespace PGraph

variable {V : Type*} (P : PGraph V)

lemma dartSeq_add' (u v : V) (m k : ℕ) :
    P.dartSeq u v (m + k) = P.dartSeq (P.dartSeq u v m).1 (P.dartSeq u v m).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc]; show (_, _) = (_, _); rw [ih]

lemma adj_faceSeq' {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.faceSeq u v n) (P.faceSeq u v (n + 1)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)

 

section FaceCycle

variable {P} {u0 v0 : V} {n : ℕ}

lemma tyf_faceSeq_shift (a t : ℕ) :
    P.faceSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t = P.faceSeq u0 v0 (a + t) := by
  unfold faceSeq
  rw [P.dartSeq_add' u0 v0 a t]
  rfl

lemma dartSeq_shift' (a t : ℕ) :
    P.dartSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t = P.dartSeq u0 v0 (a + t) := by
  rw [P.dartSeq_add' u0 v0 a t]
  rfl

variable (hC : P.IsFaceCycle u0 v0 n)
include hC

lemma IsFaceCycle.adj_seq (t : ℕ) : P.adj (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) :=
  P.adj_faceSeq' hC.1 t

lemma IsFaceCycle.three_le : 3 ≤ n := hC.2.1

lemma IsFaceCycle.dartSeq_n_add (t : ℕ) : P.dartSeq u0 v0 (n + t) = P.dartSeq u0 v0 t := by
  rw [P.dartSeq_add', hC.2.2.1]

lemma IsFaceCycle.seq_add_n (t : ℕ) : P.faceSeq u0 v0 (t + n) = P.faceSeq u0 v0 t := by
  unfold faceSeq; rw [Nat.add_comm, hC.dartSeq_n_add]

lemma IsFaceCycle.seq_n : P.faceSeq u0 v0 n = P.faceSeq u0 v0 0 := by
  simpa using hC.seq_add_n 0

lemma IsFaceCycle.seq_mod (t : ℕ) : P.faceSeq u0 v0 (t % n) = P.faceSeq u0 v0 t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hC.seq_add_n, ih]

lemma IsFaceCycle.seq_inj {s t : ℕ} (hs : s < n) (ht : t < n)
    (h : P.faceSeq u0 v0 s = P.faceSeq u0 v0 t) : s = t :=
  hC.2.2.2 s t hs ht h

lemma IsFaceCycle.seq_mem (t : ℕ) : P.faceSeq u0 v0 t ∈ P.verts :=
  P.adj_mem (hC.adj_seq t)

lemma IsFaceCycle.seq_ne {s t : ℕ} (hs : s < n) (ht : t < n) (hst : s ≠ t) :
    P.faceSeq u0 v0 s ≠ P.faceSeq u0 v0 t := fun h => hst (hC.seq_inj hs ht h)

 
lemma IsFaceCycle.seq_ne_zero {s : ℕ} (hs0 : 0 < s) (hs : s < n) :
    P.faceSeq u0 v0 s ≠ P.faceSeq u0 v0 0 := hC.seq_ne hs (by omega) (by omega)

lemma IsFaceCycle.onFace_iff (z : V) : P.OnFace u0 v0 z ↔ ∃ t, t < n ∧ P.faceSeq u0 v0 t = z := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t % n, Nat.mod_lt _ (by have := hC.three_le; omega), hC.seq_mod t⟩
  · rintro ⟨t, -, rfl⟩; exact ⟨t, rfl⟩

 
lemma IsFaceCycle.shift (a : ℕ) :
    P.IsFaceCycle (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) n := by
  refine ⟨hC.adj_seq a, hC.three_le, ?_, ?_⟩
  · rw [dartSeq_shift', Nat.add_comm, P.dartSeq_add', hC.2.2.1]
    rfl
  · intro s t hs ht h
    rw [tyf_faceSeq_shift, tyf_faceSeq_shift] at h
    rw [← hC.seq_mod (a + s), ← hC.seq_mod (a + t)] at h
    have hn : 0 < n := by have := hC.three_le; omega
    have := hC.seq_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
    
    have h1 : (a + s) % n = (a + t) % n := this
    have h2 : s % n = t % n := by
      have := Nat.ModEq.add_left_cancel' a h1
      exact this
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2

 
lemma IsFaceCycle.seq_ne_of_lt_add {s t : ℕ} (hst : s < t) (hts : t < s + n) :
    P.faceSeq u0 v0 s ≠ P.faceSeq u0 v0 t := by
  intro h
  have hn : 0 < n := by have := hC.three_le; omega
  rw [← hC.seq_mod s, ← hC.seq_mod t] at h
  have h1 := hC.seq_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
  have h2 : n ∣ t - s := (Nat.modEq_iff_dvd' hst.le).1 h1
  have h3 := Nat.le_of_dvd (by omega) h2
  omega

end FaceCycle

 

 
def segList (u0 v0 : V) (a b : ℕ) : List V :=
  (List.range (b + 1 - a)).map (fun t => P.faceSeq u0 v0 (a + t))

lemma mem_segList {u0 v0 : V} {a b : ℕ} {z : V} :
    z ∈ P.segList u0 v0 a b ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ P.faceSeq u0 v0 t = z := by
  unfold segList
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩

lemma segList_cons {u0 v0 : V} {a b : ℕ} (hab : a ≤ b) :
    P.segList u0 v0 a b = P.faceSeq u0 v0 a :: P.segList u0 v0 (a + 1) b := by
  unfold segList
  rw [show b + 1 - a = (b + 1 - (a + 1)) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply]
  congr 1; omega

lemma segList_self {u0 v0 : V} (a : ℕ) : P.segList u0 v0 a a = [P.faceSeq u0 v0 a] := by
  unfold segList; simp

lemma segList_length {u0 v0 : V} (a b : ℕ) : (P.segList u0 v0 a b).length = b + 1 - a := by
  unfold segList; simp

section SegPath

variable {P} {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
include hC

 
lemma segList_isPathFT {a b : ℕ} (hab : a ≤ b) (hb : b < a + n) :
    P.IsPathFT (P.segList u0 v0 a b) (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 b) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  clear hab
  induction k generalizing a with
  | zero =>
    rw [Nat.add_zero, P.segList_self]
    exact isPathFT_singleton (hC.seq_mem a)
  | succ k ih =>
    have h := ih (a := a + 1) (by omega)
    rw [show a + 1 + k = a + (k + 1) by omega] at h
    rw [P.segList_cons (show a ≤ a + (k + 1) by omega)]
    refine h.cons (hC.adj_seq a) ?_
    intro hmem
    obtain ⟨t, h1, h2, ht⟩ := P.mem_segList.1 hmem
    exact hC.seq_ne_of_lt_add (s := a) (t := t) (by omega) (by omega) ht.symm

 
lemma segList_usesEdge {a b m : ℕ} (ham : a ≤ m) (hmb : m < b) :
    UsesEdge (P.segList u0 v0 a b) (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = a + k := ⟨m - a, by omega⟩
  clear ham
  induction k generalizing a with
  | zero =>
    simp only [Nat.add_zero] at hmb ⊢
    rw [P.segList_cons (show a ≤ b by omega), P.segList_cons (show a + 1 ≤ b by omega)]
    left
    exact ⟨[], P.segList u0 v0 (a + 1 + 1) b, rfl⟩
  | succ k ih =>
    have h := ih (a := a + 1) (by omega)
    rw [show a + 1 + k = a + (k + 1) by omega] at h
    rw [P.segList_cons (show a ≤ b by omega)]
    exact h.mono (List.suffix_cons _ _).isInfix

end SegPath

 
lemma dartSeq_succ_tyf (u v : V) (k : ℕ) :
    P.dartSeq u v (k + 1) = ((P.dartSeq u v k).2, P.rot (P.dartSeq u v k).2 (P.dartSeq u v k).1) :=
  rfl

 
lemma subRot_eq_rot_tyf (K : V → V → Prop) {x y : V} (h : K x (P.rot x y)) :
    P.subRot K x y = P.rot x y := by
  have hex : ∃ k, 0 < k ∧ K x ((P.rot x)^[k] y) := ⟨1, Nat.one_pos, h⟩
  have h1 : Nat.find hex = 1 := by
    have hle : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨Nat.one_pos, h⟩
    have hpos := (Nat.find_spec hex).1
    omega
  unfold subRot
  rw [dif_pos hex, h1]
  rfl

 

 

lemma tyf_restrict_dartSeq_seg (D : P.SubData) (u v : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u v m) (P.faceSeq u v (m + 1))) :
    ∀ t, a + t < b → (P.restrict D).dartSeq (P.faceSeq u v a) (P.faceSeq u v (a + 1)) t =
      (P.faceSeq u v (a + t), P.faceSeq u v (a + t + 1)) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [dartSeq_succ_tyf, ih (by omega)]
    have hk : D.K (P.faceSeq u v (a + t + 1))
        (P.rot (P.faceSeq u v (a + t + 1)) (P.faceSeq u v (a + t))) :=
      hK (a + t + 1) (by omega) (by omega)
    show (P.faceSeq u v (a + t + 1),
      P.subRot D.K (P.faceSeq u v (a + t + 1)) (P.faceSeq u v (a + t))) = _
    rw [P.subRot_eq_rot_tyf D.K hk]
    rfl

lemma tyf_restrict_faceSeq_seg (D : P.SubData) (u v : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u v m) (P.faceSeq u v (m + 1))) :
    ∀ t, a + t ≤ b → (P.restrict D).faceSeq (P.faceSeq u v a) (P.faceSeq u v (a + 1)) t =
      P.faceSeq u v (a + t) := by
  intro t ht
  cases t with
  | zero => rfl
  | succ s =>
    show ((P.restrict D).dartSeq (P.faceSeq u v a) (P.faceSeq u v (a + 1)) s).2 = _
    rw [P.tyf_restrict_dartSeq_seg D u v hK s (by omega)]
    rfl

 

 
lemma tyf_merged_around (D : P.SubData) {u0 v0 a w z : V} (hm : P.Merged D u0 v0 a w)
    (hw : w ∉ D.W) (h0 : P.adj u0 v0) (hz : P.adj w z) : P.Merged D u0 v0 w z := by
  have haw : P.adj w a := P.adj_symm (P.merged_adj D h0 hm)
  have key : ∀ k, P.Merged D u0 v0 w ((P.rot w)^[k + 1] a) := by
    intro k
    induction k with
    | zero => exact Merged.step hm
    | succ k ih =>
      have hnK : ¬ D.K w ((P.rot w)^[k + 1] a) := fun hK => hw (D.K_mem hK)
      rw [Function.iterate_succ_apply']
      exact Merged.step (Merged.cross ih hnK)
  obtain ⟨m, hm'⟩ := P.rot_orbit haw hz
  obtain ⟨p, hp, hpa⟩ := P.rot_period haw
  have := key (m + p - 1)
  rwa [show m + p - 1 + 1 = m + p by omega, Function.iterate_add_apply, hpa, hm'] at this

 

lemma tyf_merged_along (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) :
    ∀ (L : List V) (a x : V), P.Merged D u0 v0 a x → (x :: L).IsChain P.adj →
      (∀ z ∈ (x :: L).dropLast, z ∉ D.W) → ∀ y, (x :: L).getLast? = some y →
        ∃ b, P.Merged D u0 v0 b y := by
  intro L
  induction L with
  | nil =>
    intro a x hm _ _ y hy
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hy
    exact ⟨a, hm⟩
  | cons c L ih =>
    intro a x hm hc hW y hy
    rw [List.isChain_cons_cons] at hc
    have hxW : x ∉ D.W := hW x (by rw [List.dropLast_cons₂]; exact List.mem_cons.2 (Or.inl rfl))
    have hm' := P.tyf_merged_around D hm hxW h0 hc.1
    refine ih x c hm' hc.2 ?_ y ?_
    · intro z hz
      apply hW z
      rw [List.dropLast_cons₂]
      exact List.mem_cons_of_mem _ hz
    · rw [List.getLast?_cons_cons] at hy; exact hy

 

lemma tyf_deleteVerts_comp (Z S : Finset V) (u : V) :
    (P.deleteVerts Z).comp S u = P.comp (Z ∪ S) u := by
  have hv : (P.deleteVerts Z).verts \ S = P.verts \ (Z ∪ S) := by
    ext x; simp only [deleteVerts_verts, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hA : (↑((P.deleteVerts Z).verts \ S) : Set V) \ ↑Z = ↑(P.verts \ (Z ∪ S)) := by
    rw [hv]; ext x
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_union]; tauto
  ext w
  rw [mem_comp, mem_comp, deleteVerts_reachIn, hA, hv]

lemma tyf_deleteVerts_att (Z S : Finset V) (u : V) :
    (P.deleteVerts Z).att S u = P.att (Z ∪ S) u \ Z := by
  ext p
  simp only [mem_att, Finset.mem_sdiff, tyf_deleteVerts_comp, deleteVerts_adj, Finset.mem_union]
  constructor
  · rintro ⟨hpS, w, hw, hwp, hwZ, hpZ⟩
    exact ⟨⟨Or.inr hpS, w, hw, hwp⟩, hpZ⟩
  · rintro ⟨⟨hpZS, w, hw, hwp⟩, hpZ⟩
    have hwZ : w ∉ Z := fun h => P.not_mem_of_mem_comp hw (Finset.mem_union_left _ h)
    exact ⟨hpZS.resolve_left hpZ, w, hw, hwp, hwZ, hpZ⟩

 
lemma tyf_comp_att_eq_of_att_subset {S S' : Finset V} {u : V} (hu : u ∈ P.verts \ S)
    (hatt : P.att S u ⊆ S') (hdisj : ∀ z ∈ S', z ∉ P.comp S u) :
    P.comp S' u = P.comp S u ∧ P.att S' u = P.att S u := by
  have hcomp : P.comp S' u = P.comp S u := by
    apply Finset.Subset.antisymm
    · intro w hw
      have hsub : (↑(P.verts \ S') : Set V) ⊆ ↑(P.verts \ P.att S u) := by
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_sdiff] at hz ⊢
        exact ⟨hz.1, fun h => hz.2 (hatt h)⟩
      exact P.mem_comp_of_reachIn_compl_att hu (P.reachIn_mono hsub (P.mem_comp.1 hw).2)
    · intro w hw
      have hsub : (↑(P.comp S u) : Set V) ⊆ ↑(P.verts \ S') := by
        intro z hz
        exact Finset.mem_sdiff.2 ⟨P.mem_verts_of_mem_comp hz, fun h => hdisj z h hz⟩
      exact P.mem_comp.2 ⟨hsub hw, P.reachIn_mono hsub (P.reachIn_comp (P.mem_comp.1 hw).2)⟩
  refine ⟨hcomp, ?_⟩
  ext p
  rw [mem_att, mem_att, hcomp]
  constructor
  · rintro ⟨hpS', w, hw, hwp⟩
    rcases P.mem_comp_or_att_of_adj hw hwp with h | h
    · exact absurd h (hdisj p hpS')
    · exact P.mem_att.1 h
  · rintro ⟨hpS, w, hw, hwp⟩
    exact ⟨hatt (P.mem_att.2 ⟨hpS, w, hw, hwp⟩), w, hw, hwp⟩

 

 
lemma tyf_exists_path_att_att {S : Finset V} {w a b : V} (ha : a ∈ P.att S w) (hb : b ∈ P.att S w)
    (hab : a ≠ b) :
    ∃ q, P.IsPathFT q a b ∧ ∀ z ∈ q, z = a ∨ z = b ∨ z ∈ P.comp S w := by
  obtain ⟨haS, x, hx, hxa⟩ := P.mem_att.1 ha
  obtain ⟨hbS, y, hy, hyb⟩ := P.mem_att.1 hb
  obtain ⟨l, hl, hlA⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hx hy)
    (P.mem_verts_of_mem_comp hx) hx
  have hal : a ∉ l := fun h => P.not_mem_comp_of_mem haS (hlA a h)
  have hbl : b ∉ a :: l := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hab h.symm
    · exact P.not_mem_comp_of_mem hbS (hlA b h)
  refine ⟨(a :: l) ++ [b], (hl.cons (P.adj_symm hxa) hal).concat hyb hbl, ?_⟩
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · rcases List.mem_cons.1 hz with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hlA z hz))
  · rw [List.mem_singleton.1 hz]; exact Or.inr (Or.inl rfl)

 
lemma tyf_exists_path_att_mem {S : Finset V} {w a x : V} (ha : a ∈ P.att S w)
    (hx : x ∈ P.comp S w) :
    ∃ q, P.IsPathFT q a x ∧ ∀ z ∈ q, z = a ∨ z ∈ P.comp S w := by
  obtain ⟨haS, y, hy, hya⟩ := P.mem_att.1 ha
  obtain ⟨l, hl, hlA⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hy hx)
    (P.mem_verts_of_mem_comp hy) hy
  have hal : a ∉ l := fun h => P.not_mem_comp_of_mem haS (hlA a h)
  refine ⟨a :: l, hl.cons (P.adj_symm hya) hal, ?_⟩
  intro z hz
  rcases List.mem_cons.1 hz with rfl | hz
  · exact Or.inl rfl
  · exact Or.inr (hlA z hz)

 

 
lemma IsFaceCycle.sep {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {l m r m' : ℕ}
    (hlm : l < m) (hmr : m < r) (hr : r < n) (hm' : m' < n) (hout : m' < l ∨ r < m')
    {p q : List V} (hp : P.IsPathFT p (P.faceSeq u0 v0 l) (P.faceSeq u0 v0 r))
    (hq : P.IsPathFT q (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 m')) : ∃ z, z ∈ p ∧ z ∈ q := by
  rcases hout with h | h
  · obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross hC h hlm hmr hr hq.reverse hp
    exact ⟨z, hz2, List.mem_reverse.1 hz1⟩
  · exact P.faceCycle_noCross hC hlm hmr h hm' hp hq

 

 
lemma tyf_isPathFT_append_edge {l₁ l₂ : List V} {x a b y : V} (h₁ : P.IsPathFT l₁ x a)
    (h₂ : P.IsPathFT l₂ b y) (hab : P.adj a b) (hdisj : ∀ z, z ∈ l₁ → z ∉ l₂) :
    P.IsPathFT (l₁ ++ l₂) x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂.2.1
  have hb : b ∉ l₁ := fun h => hdisj b h (List.mem_cons.2 (Or.inl rfl))
  have h₁' := h₁.concat hab hb
  have hd : ∀ z, z ∈ l₁ ++ [b] → z ∈ b :: t → z = b := by
    intro z hz1 hz2
    rcases List.mem_append.1 hz1 with hz | hz
    · exact absurd hz2 (hdisj z hz)
    · exact List.mem_singleton.1 hz
  have := P.isPathFT_append h₁' h₂ hd
  rw [List.tail_cons, List.append_assoc, List.singleton_append] at this
  exact this

end PGraph

end GNW
end Source_PlanarThomasYuFacts

section Source_PlanarOzekiSplit
open Classical

namespace GNW

 
inductive OzReq (V : Type*)
  | none
  | edge (a b : V)
  | vert (w : V)

namespace OzReq

variable {V : Type*}

 
def holds : OzReq V → List V → Prop
  | none, _ => True
  | edge a b, l => UsesEdge l a b
  | vert w, l => w ∈ l

lemma holds.mono {r : OzReq V} {l m : List V} (h : r.holds l) (hlm : l <:+: m) : r.holds m := by
  cases r with
  | none => trivial
  | edge a b => exact UsesEdge.mono h hlm
  | vert w => exact hlm.subset h

end OzReq

 
lemma pair_infix_split {V : Type*} {a b v : V} {l₂ : List V} :
    ∀ {l₁ : List V}, [a, b] <:+: l₁ ++ v :: l₂ → [a, b] <:+: l₁ ++ [v] ∨ [a, b] <:+: v :: l₂ := by
  intro l₁ h
  induction l₁ with
  | nil => exact Or.inr (by simpa using h)
  | cons c l₁ ih =>
    rw [List.cons_append, List.subsegment_cons_iff] at h
    rcases h with h | h
    · left
      rw [List.cons_prefix_cons] at h
      obtain ⟨rfl, h⟩ := h
      apply List.IsPrefix.isInfix
      rw [List.cons_append, List.cons_prefix_cons]
      refine ⟨rfl, ?_⟩
      cases l₁ with
      | nil => simp at h ⊢; exact h
      | cons d l₁ => simp at h ⊢; exact h
    · rcases ih h with h' | h'
      · exact Or.inl (h'.trans (List.suffix_cons _ _).isInfix)
      · exact Or.inr h'

lemma OzReq.holds_split {V : Type*} {r : OzReq V} {l₁ l₂ : List V} {v : V}
    (h : r.holds (l₁ ++ v :: l₂)) : r.holds (l₁ ++ [v]) ∨ r.holds (v :: l₂) := by
  cases r with
  | none => exact Or.inl trivial
  | edge a b =>
    rcases h with h | h
    · rcases pair_infix_split h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases pair_infix_split h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | vert w =>
    have h' : w ∈ l₁ ++ v :: l₂ := h
    rcases List.mem_append.1 h' with h' | h'
    · exact Or.inl (List.mem_append_left _ h' : w ∈ l₁ ++ [v])
    · exact Or.inr h'

 
lemma suffix_append_tail {V : Type*} {T1 T2 : List V} {v : V} (h1 : T1.getLast? = some v)
    (h2 : T2.head? = some v) : T2 <:+ T1 ++ T2.tail := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h2
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 h1
  simp only [List.tail_cons, List.append_assoc, List.singleton_append]
  exact List.suffix_append _ _

 
lemma list_exists_first {V : Type*} (p : V → Prop) :
    ∀ l : List V, (∃ z ∈ l, p z) → ∃ l₁ s l₂, l = l₁ ++ s :: l₂ ∧ p s ∧ ∀ z ∈ l₁, ¬ p z
  | [], ⟨_, hz, _⟩ => absurd hz (List.not_mem_nil)
  | a :: t, ⟨z, hz, hpz⟩ => by
    by_cases ha : p a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have hz' : z ∈ t := by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hpz ha
        · exact hz
      obtain ⟨l₁, s, l₂, rfl, hs, hl₁⟩ := list_exists_first p t ⟨z, hz', hpz⟩
      refine ⟨a :: l₁, s, l₂, rfl, hs, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ha
      · exact hl₁ w hw

 

 
def seqArc {V : Type*} (f : ℕ → V) (p : ℕ) : ℕ → List V
  | 0 => [f p]
  | k + 1 => f p :: seqArc f (p + 1) k

section seqArc

variable {V : Type*} (f : ℕ → V)

lemma seqArc_succ (p k : ℕ) : seqArc f p (k + 1) = f p :: seqArc f (p + 1) k := rfl

lemma seqArc_ne_nil (p k : ℕ) : seqArc f p k ≠ [] := by
  cases k <;> simp [seqArc]

lemma seqArc_head? (p k : ℕ) : (seqArc f p k).head? = some (f p) := by
  cases k <;> rfl

lemma seqArc_eq_cons (p k : ℕ) : ∃ t, seqArc f p k = f p :: t := by
  cases k with
  | zero => exact ⟨[], rfl⟩
  | succ k => exact ⟨_, rfl⟩

lemma seqArc_getLast? (p k : ℕ) : (seqArc f p k).getLast? = some (f (p + k)) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t, ht⟩ := seqArc_eq_cons f (p + 1) k
    rw [seqArc_succ, ht, List.getLast?_cons_cons, ← ht, ih, show p + 1 + k = p + (k + 1) by omega]

lemma mem_seqArc {p k : ℕ} {z : V} : z ∈ seqArc f p k ↔ ∃ t, p ≤ t ∧ t ≤ p + k ∧ f t = z := by
  induction k generalizing p with
  | zero =>
    simp only [seqArc, List.mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl; exact ⟨p, le_rfl, le_rfl, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩; rw [show t = p by omega]
  | succ k ih =>
    rw [seqArc_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, h1, h2, rfl⟩)
      · exact ⟨p, le_rfl, by omega, rfl⟩
      · exact ⟨t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      by_cases htp : t = p
      · left; rw [htp]
      · right; exact ⟨t, by omega, by omega, rfl⟩

lemma seqArc_isChain {R : V → V → Prop} (hR : ∀ m, R (f m) (f (m + 1))) (p k : ℕ) :
    (seqArc f p k).IsChain R := by
  induction k generalizing p with
  | zero => exact List.isChain_singleton _
  | succ k ih =>
    obtain ⟨t, ht⟩ := seqArc_eq_cons f (p + 1) k
    rw [seqArc_succ, ht, List.isChain_cons_cons]
    exact ⟨hR p, ht ▸ ih (p + 1)⟩

lemma seqArc_nodup {p k : ℕ}
    (hinj : ∀ s t, p ≤ s → s ≤ p + k → p ≤ t → t ≤ p + k → f s = f t → s = t) :
    (seqArc f p k).Nodup := by
  induction k generalizing p with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
    rw [seqArc_succ, List.nodup_cons]
    refine ⟨?_, ih (fun s t h1 h2 h3 h4 he => hinj s t (by omega) (by omega) (by omega) (by omega) he)⟩
    rw [mem_seqArc]
    rintro ⟨t, h1, h2, he⟩
    have := hinj t p (by omega) (by omega) le_rfl (by omega) he
    omega

lemma seqArc_usesEdge {p k m : ℕ} (hpm : p ≤ m) (hmk : m < p + k) :
    UsesEdge (seqArc f p k) (f m) (f (m + 1)) := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [seqArc_succ]
    by_cases hm : m = p
    · subst hm
      obtain ⟨t, ht⟩ := seqArc_eq_cons f (m + 1) k
      rw [ht]
      exact Or.inl (List.prefix_append [f m, f (m + 1)] t).isInfix
    · exact (ih (p := p + 1) (by omega) (by omega)).mono (List.suffix_cons _ _).isInfix

end seqArc

namespace PGraph

variable {V : Type*} (P : PGraph V)

 

 
def ReqOn (u0 v0 : V) : OzReq V → Prop
  | .none => True
  | .edge a b => P.DartOnFace u0 v0 a b
  | .vert w => P.OnFace u0 v0 w

 
def OzekiGProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 x y : V⦄ (r : OzReq V), Q.adj u0 v0 → Q.OnFace u0 v0 x → y ∈ Q.verts →
    Q.OnFace u0 v0 y → x ≠ y → Q.ReqOn u0 v0 r → (∃ l, Q.IsPathFT l x y ∧ r.holds l) →
    ∃ l, Q.IsPathFT l x y ∧ r.holds l ∧ Q.IsTutte l.toFinset ∧
      Q.Controls l.toFinset {z | Q.OnFace u0 v0 z}

 

 
noncomputable def indData (W : Finset V) (hW : W ⊆ P.verts) : P.SubData where
  W := W
  K := fun a b => P.adj a b ∧ a ∈ W ∧ b ∈ W
  K_symm := fun ⟨h, ha, hb⟩ => ⟨P.adj_symm h, hb, ha⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := hW

@[simp] lemma indData_W (W : Finset V) (hW : W ⊆ P.verts) : (P.indData W hW).W = W := rfl

 
def Bdry (W : Finset V) (v : V) : Prop := ∀ ⦃p q : V⦄, P.adj p q → p ∈ W → q ∉ W → p = v

lemma ind_reachIn (W : Finset V) (hW : W ⊆ P.verts) {A : Set V} (hA : A ⊆ ↑W) :
    (P.restrict (P.indData W hW)).ReachIn A = P.ReachIn A := by
  unfold ReachIn
  congr 1
  ext a b
  unfold adjIn
  constructor
  · rintro ⟨h, ha, hb⟩; exact ⟨h.1, ha, hb⟩
  · rintro ⟨h, ha, hb⟩; exact ⟨⟨h, hA ha, hA hb⟩, ha, hb⟩

lemma ind_isPathFT_iff (W : Finset V) (hW : W ⊆ P.verts) {l : List V} {x y : V} :
    (P.restrict (P.indData W hW)).IsPathFT l x y ↔ P.IsPathFT l x y ∧ ∀ z ∈ l, z ∈ W := by
  unfold IsPathFT
  rw [restrict_isPath_iff]
  constructor
  · rintro ⟨⟨hp, hW', -⟩, h1, h2⟩; exact ⟨⟨hp, h1, h2⟩, hW'⟩
  · rintro ⟨⟨hp, h1, h2⟩, hW'⟩
    refine ⟨⟨hp, hW', fun a b hab => ⟨?_, hW' a (hab.subset (by simp)),
      hW' b (hab.subset (by simp))⟩⟩, h1, h2⟩
    exact List.isChain_pair.1 (hp.isChain.subsegment hab)

 

lemma comp_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') (u : V) :
    P.comp S u = P.comp S' u := by
  have e : P.verts \ S = P.verts \ S' := by
    ext z; simp only [Finset.mem_sdiff]; constructor
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h z hz).2 h')⟩
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h z hz).1 h')⟩
  unfold comp; rw [e]

lemma att_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') (u : V) :
    P.att S u = P.att S' u := by
  ext p
  rw [mem_att, mem_att, P.comp_congr h u]
  constructor
  · rintro ⟨hp, w, hw, hwp⟩; exact ⟨(h p (P.adj_mem' hwp)).1 hp, w, hw, hwp⟩
  · rintro ⟨hp, w, hw, hwp⟩; exact ⟨(h p (P.adj_mem' hwp)).2 hp, w, hw, hwp⟩

lemma isTutte_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') :
    P.IsTutte S ↔ P.IsTutte S' := by
  have e : ∀ u, u ∈ P.verts \ S ↔ u ∈ P.verts \ S' := by
    intro u; simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).2 h')⟩
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).1 h')⟩
  unfold IsTutte
  constructor
  · intro hT u hu; rw [← P.att_congr h u]; exact hT u ((e u).2 hu)
  · intro hT u hu; rw [P.att_congr h u]; exact hT u ((e u).1 hu)

lemma controls_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') (X : Set V) :
    P.Controls S X ↔ P.Controls S' X := by
  have e : ∀ u, u ∈ P.verts \ S ↔ u ∈ P.verts \ S' := by
    intro u; simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).2 h')⟩
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).1 h')⟩
  unfold Controls
  constructor
  · intro hT u hu hX
    rw [← P.att_congr h u]; rw [← P.comp_congr h u] at hX; exact hT u ((e u).2 hu) hX
  · intro hT u hu hX
    rw [P.att_congr h u]; rw [P.comp_congr h u] at hX; exact hT u ((e u).1 hu) hX

lemma tutte_controls_of_verts_subset {S : Finset V} (h : P.verts ⊆ S) (X : Set V) :
    P.IsTutte S ∧ P.Controls S X := by
  have hn : ∀ u, u ∉ P.verts \ S := fun u hu =>
    (Finset.mem_sdiff.1 hu).2 (h (Finset.mem_sdiff.1 hu).1)
  exact ⟨fun u hu => absurd hu (hn u), fun u hu => absurd hu (hn u)⟩

lemma tutte_controls_of_forall {S : Finset V} {X : Set V}
    (h : ∀ u ∈ P.verts \ S, (P.att S u).card ≤ 3 ∧
      ((∃ w ∈ P.comp S u, w ∈ X) → (P.att S u).card ≤ 2)) :
    P.IsTutte S ∧ P.Controls S X :=
  ⟨fun u hu => (h u hu).1, fun u hu hX => (h u hu).2 hX⟩

 

section Bdry

variable {P}

 
lemma sep_reach {W : Finset V} {v : V} (hbd : P.Bdry W v) {S : Finset V} {u w : V}
    (hu : u ∈ W) (h : P.ReachIn ↑(P.verts \ S) u w) :
    (w ∈ W ∧ P.ReachIn ↑(W \ S) u w) ∨ (w ∉ W ∧ v ∈ W ∧ v ∉ S ∧ P.ReachIn ↑(W \ S) u v) := by
  unfold ReachIn at h
  induction h with
  | refl => exact Or.inl ⟨hu, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    have hbS : b ∉ S := (Finset.mem_sdiff.1 hbc.2.1).2
    have hcS : c ∉ S := (Finset.mem_sdiff.1 hbc.2.2).2
    rcases ih with ⟨hb, hr⟩ | ⟨hb, hv, hvS, hr⟩
    · by_cases hc : c ∈ W
      · exact Or.inl ⟨hc, hr.tail ⟨hbc.1, Finset.mem_sdiff.2 ⟨hb, hbS⟩,
          Finset.mem_sdiff.2 ⟨hc, hcS⟩⟩⟩
      · have hbv := hbd hbc.1 hb hc
        subst hbv
        exact Or.inr ⟨hc, hb, hbS, hr⟩
    · by_cases hc : c ∈ W
      · have hcv := hbd (P.adj_symm hbc.1) hc hb
        subst hcv
        exact Or.inl ⟨hc, hr⟩
      · exact Or.inr ⟨hc, hv, hvS, hr⟩

lemma sep_comp {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {S : Finset V}
    {u w : V} (hu : u ∈ W \ S) (hw : w ∈ P.comp S u) :
    w ∈ (P.restrict (P.indData W hW)).comp S u ∨
      (w ∉ W ∧ v ∈ (P.restrict (P.indData W hW)).comp S u) := by
  obtain ⟨huW, huS⟩ := Finset.mem_sdiff.1 hu
  have hsub : (↑(W \ S) : Set V) ⊆ ↑W := Finset.coe_subset.2 Finset.sdiff_subset
  rcases sep_reach hbd huW (P.mem_comp.1 hw).2 with ⟨hwW, hr⟩ | ⟨hwW, hv, hvS, hr⟩
  · left
    rw [mem_comp, restrict_verts, indData_W, P.ind_reachIn W hW hsub]
    exact ⟨Finset.mem_sdiff.2 ⟨hwW, P.not_mem_of_mem_comp hw⟩, hr⟩
  · right
    refine ⟨hwW, ?_⟩
    rw [mem_comp, restrict_verts, indData_W, P.ind_reachIn W hW hsub]
    exact ⟨Finset.mem_sdiff.2 ⟨hv, hvS⟩, hr⟩

lemma sep_att {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {S : Finset V} {u : V}
    (hu : u ∈ W \ S) (hvS : v ∈ S ∨ S ⊆ W) :
    P.att S u = (P.restrict (P.indData W hW)).att S u := by
  ext p
  rw [mem_att, mem_att]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    refine ⟨hpS, ?_⟩
    rcases sep_comp hW hbd hu hw with hw' | ⟨hwW, hv⟩
    · have hwW : w ∈ W := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset S u hw')).1
      have hpW : p ∈ W := by
        by_contra hpW
        have hwv := hbd hwp hwW hpW
        subst hwv
        rcases hvS with h | h
        · exact ((P.restrict _).not_mem_of_mem_comp hw') h
        · exact hpW (h hpS)
      exact ⟨w, hw', hwp, hwW, hpW⟩
    · exfalso
      have hvS' : v ∉ S := (P.restrict _).not_mem_of_mem_comp hv
      rcases hvS with h | h
      · exact hvS' h
      · have hpv := hbd (P.adj_symm hwp) (h hpS) hwW
        subst hpv; exact hvS' hpS
  · rintro ⟨hpS, w, hw, hwp⟩
    refine ⟨hpS, w, ?_, hwp.1⟩
    rw [mem_comp] at hw ⊢
    obtain ⟨hw1, hw2⟩ := hw
    have hsub : (↑((P.restrict (P.indData W hW)).verts \ S) : Set V) ⊆ ↑(P.verts \ S) :=
      Finset.coe_subset.2 (Finset.sdiff_subset_sdiff hW (subset_refl _))
    exact ⟨hsub hw1, P.reachIn_mono hsub (P.reachIn_of_restrict _ hw2)⟩

 
lemma outside_att {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {S : Finset V}
    (hS : S ⊆ W) {u : V} (huW : u ∉ W) :
    (v ∈ W \ S ∧ v ∈ P.comp S u) ∨ P.att S u ⊆ {v} := by
  by_cases h : ∃ w ∈ P.comp S u, w ∈ W
  · obtain ⟨w, hw, hwW⟩ := h
    have hwS : w ∉ S := P.not_mem_of_mem_comp hw
    have hr : P.ReachIn ↑(P.verts \ S) w u := P.reachIn_symm (P.mem_comp.1 hw).2
    rcases sep_reach hbd hwW hr with ⟨h, -⟩ | ⟨-, hv, hvS, hr'⟩
    · exact absurd h huW
    · left
      refine ⟨Finset.mem_sdiff.2 ⟨hv, hvS⟩, ?_⟩
      have hsub : (↑(W \ S) : Set V) ⊆ ↑(P.verts \ S) :=
        Finset.coe_subset.2 (Finset.sdiff_subset_sdiff hW (subset_refl _))
      have hvw : v ∈ P.comp S w :=
        P.mem_comp.2 ⟨Finset.mem_sdiff.2 ⟨hW hv, hvS⟩, P.reachIn_mono hsub hr'⟩
      rw [← P.comp_eq_of_mem hw]; exact hvw
  · right
    push_neg at h
    intro p hp
    obtain ⟨hpS, w, hw, hwp⟩ := P.mem_att.1 hp
    have := hbd (P.adj_symm hwp) (hS hpS) (h w hw)
    rw [this]; exact Finset.mem_singleton_self v

 
lemma chain_mem_W {W : Finset V} {v : V} (hbd : P.Bdry W v) (L : List V) :
    ∀ x, (x :: L).IsChain P.adj → x ∈ W → (∀ z ∈ (x :: L).dropLast, z ≠ v) →
      ∀ z ∈ x :: L, z ∈ W := by
  induction L with
  | nil => intro x _ hx _ z hz; rw [List.mem_singleton.1 hz]; exact hx
  | cons b L ih =>
    intro x hc hx hv z hz
    rw [List.isChain_cons_cons] at hc
    have hxv : x ≠ v := hv x (by simp)
    have hb : b ∈ W := by
      by_contra hb; exact hxv (hbd hc.1 hx hb)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · exact ih b hc.2 hb (fun z hz => hv z (by
        rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hz)) z hz

lemma pathFT_mem_W {W : Finset V} {v : V} (hbd : P.Bdry W v) {l : List V} {x y : V}
    (hl : P.IsPathFT l x y) (hx : x ∈ W) (hv : ∀ z ∈ l.dropLast, z ≠ v) : ∀ z ∈ l, z ∈ W := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
  exact chain_mem_W hbd t x hl.1.isChain hx hv

lemma mem_of_mem_dropLast' {l : List V} {z : V} (h : z ∈ l.dropLast) : z ∈ l :=
  (List.dropLast_prefix l).subset h

 
lemma path_mem_W {W : Finset V} {v : V} (hbd : P.Bdry W v) {l : List V} {x y : V}
    (hl : P.IsPathFT l x y) (hx : x ∈ W) (hy : y ∈ W) : ∀ z ∈ l, z ∈ W := by
  by_cases hvl : v ∈ l
  · obtain ⟨l₁, l₂, rfl, h1, h2⟩ := hl.exists_split hvl
    have hnd := hl.isPath.nodup
    have hv1 : v ∉ l₁ := by
      intro h
      have := List.disjoint_of_nodup_append hnd h (List.mem_cons_self)
      exact this
    have hv2 : v ∉ l₂ := (List.nodup_cons.1 (hnd.sublist (List.sublist_append_right _ _))).1
    have hA := pathFT_mem_W hbd h1 hx (by
      rw [List.dropLast_concat]; intro z hz hzv; exact hv1 (hzv ▸ hz))
    have hB := pathFT_mem_W hbd h2.reverse hy (by
      rw [List.reverse_cons, List.dropLast_concat]
      intro z hz hzv; exact hv2 (hzv ▸ List.mem_reverse.1 hz))
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hA z (List.mem_append_left _ hz)
    · exact hB z (List.mem_reverse.2 hz)
  · exact pathFT_mem_W hbd hl hx (fun z hz hzv => hvl (hzv ▸ mem_of_mem_dropLast' hz))

end Bdry

 

 
lemma merged_around' (D : P.SubData) {u0 v0 a w z : V} (h0 : P.adj u0 v0)
    (hm : P.Merged D u0 v0 a w) (hw : w ∉ D.W) (hz : P.adj w z) : P.Merged D u0 v0 w z := by
  have haw : P.adj a w := P.merged_adj D h0 hm
  have key : ∀ n, P.Merged D u0 v0 w ((P.rot w)^[n + 1] a) := by
    intro n
    induction n with
    | zero => simpa using Merged.step hm
    | succ n ih =>
      have hnK : ¬ D.K w ((P.rot w)^[n + 1] a) := fun h => hw (D.K_mem h)
      have := Merged.step (Merged.cross ih hnK)
      rw [Function.iterate_succ_apply' (P.rot w) (n + 1) a]
      exact this
  obtain ⟨m, hm'⟩ := P.rot_orbit (P.adj_symm haw) hz
  obtain ⟨p, hp, hpa⟩ := P.rot_period (P.adj_symm haw)
  have e : (P.rot w)^[m + p - 1 + 1] a = z := by
    rw [Nat.sub_add_cancel (by omega), Function.iterate_add_apply, hpa, hm']
  rw [← e]; exact key _

 
lemma merged_exit (D : P.SubData) {u0 v0 v : V} (h0 : P.adj u0 v0)
    (hbd : P.Bdry D.W v) {A : Set V} {w u : V} (hr : P.ReachIn A w u) (hu : u ∈ D.W) :
    ∀ a, P.Merged D u0 v0 a w → w ∉ D.W → ∃ b, P.Merged D u0 v0 b v := by
  unfold ReachIn at hr
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => intro a _ hw; exact absurd hu hw
  | @head w c hwc _ ih =>
    intro a ha hw
    have hm := P.merged_around' D h0 ha hw hwc.1
    by_cases hc : c ∈ D.W
    · have hcv := hbd (P.adj_symm hwc.1) hc hw
      subst hcv; exact ⟨w, hm⟩
    · exact ih w hm hc

 
lemma exists_kept_merged (D : P.SubData) {u0 v0 u x : V} (h0 : P.adj u0 v0)
    (hx : P.Merged D u0 v0 u x) (hdeg : ∃ w, D.K x w) :
    ∃ x', D.K x x' ∧ P.Merged D u0 v0 x x' := by
  have hux : P.adj u x := P.merged_adj D h0 hx
  obtain ⟨w, hw⟩ := hdeg
  have hex : ∃ k, 0 < k ∧ D.K x ((P.rot x)^[k] u) := by
    obtain ⟨n, hn⟩ := P.rot_orbit (P.adj_symm hux) (D.K_adj hw)
    obtain ⟨p, hp, hpu⟩ := P.rot_period (P.adj_symm hux)
    refine ⟨n + p, by omega, ?_⟩
    rw [Function.iterate_add_apply, hpu, hn]; exact hw
  exact ⟨_, (Nat.find_spec hex).2, P.merged_subRot D hx hex⟩

 

section Side

variable {P}

 
lemma side_setup {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {u0 v0 z0 t : V}
    (h0 : P.adj u0 v0) (hz0 : z0 ∈ W) (ht : t ∈ W) (hzt : z0 ≠ t)
    (hreach : ∀ z ∈ W, P.ReachIn ↑P.verts z0 z)
    (hM : ∃ p, P.Merged (P.indData W hW) u0 v0 p z0) :
    ∃ z1, (P.indData W hW).K z0 z1 ∧ P.Merged (P.indData W hW) u0 v0 z0 z1 ∧
      (∀ z ∈ W, (P.restrict (P.indData W hW)).ReachIn ↑W z0 z) ∧
      (∀ z ∈ W, ∃ w, (P.indData W hW).K z w) := by
  have hconn : ∀ z ∈ W, (P.restrict (P.indData W hW)).ReachIn ↑W z0 z := by
    intro z hz
    have hr : P.ReachIn ↑(P.verts \ ∅) z0 z := by simpa using hreach z hz
    rcases sep_reach hbd hz0 hr with ⟨-, h⟩ | ⟨h, -⟩
    · rw [P.ind_reachIn W hW subset_rfl]; simpa using h
    · exact absurd hz h
  have hnbr : ∀ z ∈ W, ∃ w, (P.indData W hW).K z w := by
    intro z hz
    have : ∃ t', z ≠ t' ∧ (P.restrict (P.indData W hW)).ReachIn ↑W z t' := by
      by_cases hzz : z = z0
      · subst hzz; exact ⟨t, hzt, hconn t ht⟩
      · exact ⟨z0, hzz, (P.restrict _).reachIn_symm (hconn z hz)⟩
    obtain ⟨t', hne, hr⟩ := this
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hc, -⟩
    · exact absurd h hne
    · exact ⟨c, hc.1⟩
  obtain ⟨p, hp⟩ := hM
  obtain ⟨z1, hK, hM'⟩ := P.exists_kept_merged (P.indData W hW) h0 hp (hnbr z0 hz0)
  exact ⟨z1, hK, hM', hconn, hnbr⟩

variable {W : Finset V} (hW : W ⊆ P.verts) {u0 v0 z0 z1 : V} (h0 : P.adj u0 v0)
  (hK : (P.indData W hW).K z0 z1) (hM : P.Merged (P.indData W hW) u0 v0 z0 z1)
  (hconn : ∀ z ∈ W, (P.restrict (P.indData W hW)).ReachIn ↑W z0 z)
  (hnbr : ∀ z ∈ W, ∃ w, (P.indData W hW).K z w)
include hW h0 hK hM hconn hnbr

 
lemma side_onFace {z : V} (hz : z ∈ W) (hMz : ∃ p, P.Merged (P.indData W hW) u0 v0 p z) :
    (P.restrict (P.indData W hW)).OnFace z0 z1 z := by
  obtain ⟨p, hp⟩ := hMz
  exact P.merged_onFace (P.indData W hW) h0 hK hM hp hz (hnbr z hz) (hconn z hz)

 
lemma side_req {r : OzReq V} {l : List V} (hr : P.ReqOn u0 v0 r) (hl : P.IsPath l)
    (hlW : ∀ z ∈ l, z ∈ W) (hrl : r.holds l) : (P.restrict (P.indData W hW)).ReqOn z0 z1 r := by
  cases r with
  | none => trivial
  | edge a b =>
    have hrl' : UsesEdge l a b := hrl
    have hab : P.adj a b := hl.adj_of_usesEdge hrl'
    have hKab : (P.indData W hW).K a b := ⟨hab, hlW a hrl'.mem_left, hlW b hrl'.mem_right⟩
    have hr' : P.DartOnFace u0 v0 a b := hr
    obtain ⟨n, hn⟩ := hr'
    have hMab : P.Merged (P.indData W hW) u0 v0 a b := by
      have := P.merged_dartSeq (P.indData W hW) u0 v0 n
      rw [hn] at this; exact this
    exact P.merged_sameFace (P.indData W hW) h0 hK hKab hM hMab (hconn a (hlW a hrl'.mem_left))
  | vert w =>
    have hrl' : w ∈ l := hrl
    have hr' : P.OnFace u0 v0 w := hr
    exact side_onFace hW h0 hK hM hconn hnbr (hlW w hrl') (P.onFace_merged _ h0 hr')

 
lemma lift_side {v : V} (hbd : P.Bdry W v) {S : Finset V} (hvS : v ∈ S ∨ S ⊆ W)
    (hT : (P.restrict (P.indData W hW)).IsTutte S)
    (hC : (P.restrict (P.indData W hW)).Controls S
      {z | (P.restrict (P.indData W hW)).OnFace z0 z1 z})
    {u : V} (hu : u ∈ W \ S) :
    (P.att S u).card ≤ 3 ∧ ((∃ w ∈ P.comp S u, P.OnFace u0 v0 w) → (P.att S u).card ≤ 2) := by
  rw [sep_att hW hbd hu hvS]
  refine ⟨hT u hu, ?_⟩
  rintro ⟨w, hw, hwC⟩
  rcases sep_comp hW hbd hu hw with hw' | ⟨hwW, hv⟩
  · have hwW : w ∈ W := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset S u hw')).1
    exact hC u hu ⟨w, hw', side_onFace hW h0 hK hM hconn hnbr hwW (P.onFace_merged _ h0 hwC)⟩
  · have hvW : v ∈ W := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset S u hv)).1
    obtain ⟨p, hp⟩ := P.onFace_merged (P.indData W hW) h0 hwC
    have hr : P.ReachIn ↑(P.verts \ S) w u := P.reachIn_symm (P.mem_comp.1 hw).2
    obtain ⟨b, hb⟩ := P.merged_exit (P.indData W hW) h0 hbd hr (Finset.mem_sdiff.1 hu).1 p hp hwW
    exact hC u hu ⟨v, hv, side_onFace hW h0 hK hM hconn hnbr hvW ⟨b, hb⟩⟩

 
lemma lift_case1 {v : V} (hbd : P.Bdry W v) {S : Finset V} (hS : S ⊆ W)
    (hT : (P.restrict (P.indData W hW)).IsTutte S)
    (hC : (P.restrict (P.indData W hW)).Controls S
      {z | (P.restrict (P.indData W hW)).OnFace z0 z1 z}) :
    P.IsTutte S ∧ P.Controls S {z | P.OnFace u0 v0 z} := by
  apply P.tutte_controls_of_forall
  intro u hu
  by_cases huW : u ∈ W
  · exact lift_side hW h0 hK hM hconn hnbr hbd (Or.inr hS) hT hC
      (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
  · rcases outside_att hW hbd hS huW with ⟨hv, hvc⟩ | hsub
    · have h := lift_side hW h0 hK hM hconn hnbr hbd (Or.inr hS) hT hC hv
      rw [← P.att_eq_of_mem hvc]
      refine ⟨h.1, fun ⟨w, hw, hwC⟩ => h.2 ⟨w, ?_, hwC⟩⟩
      rw [P.comp_eq_of_mem hvc]; exact hw
    · have : (P.att S u).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      exact ⟨by omega, fun _ => by omega⟩

end Side

 

 

lemma exists_split {x y : V} (hnot : ¬ P.TwoConnected) (h3 : 3 ≤ P.verts.card)
    (hx : x ∈ P.verts) (hy : y ∈ P.verts) (hxy : x ≠ y) (hr : P.ReachIn ↑P.verts x y) :
    ∃ W v, W ⊆ P.verts ∧ x ∈ W ∧ v ∈ W ∧ W.card < P.verts.card ∧ P.Bdry W v ∧
      (∀ z ∈ W, P.ReachIn ↑P.verts x z) ∧ (y ∈ W ∨ (x ≠ v ∧ y ∉ W ∧ P.Connected)) := by
  by_cases hc : P.Connected
  · have hcut : ∃ z ∈ P.verts, ¬ (P.deleteVerts {z}).Connected := by
      by_contra h; push_neg at h; exact hnot ⟨h3, hc, h⟩
    obtain ⟨z, hz, hzc⟩ := hcut
    rw [deleteVerts_connected_iff] at hzc
    push_neg at hzc
    obtain ⟨p, hp, q, hq, hpq⟩ := hzc
    obtain ⟨t, ht, htz, hxt⟩ : ∃ t ∈ P.verts, t ≠ z ∧ (x = t ∨ (x = z ∧ y = t)) := by
      by_cases hxz : x = z
      · exact ⟨y, hy, fun h => hxy (hxz.trans h.symm), Or.inr ⟨hxz, rfl⟩⟩
      · exact ⟨x, hx, hxz, Or.inl rfl⟩
    have htv : t ∈ P.verts \ {z} := Finset.mem_sdiff.2 ⟨ht, by simpa using htz⟩
    have hWsub : insert z (P.comp {z} t) ⊆ P.verts :=
      Finset.insert_subset hz (fun w hw => P.mem_verts_of_mem_comp hw)
    have hbd : P.Bdry (insert z (P.comp {z} t)) z := by
      intro a b hab ha hb
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rfl
      · exfalso; apply hb
        apply Finset.mem_insert_of_mem
        refine P.mem_comp_of_adj ha hab ?_
        rw [Finset.mem_singleton]; rintro rfl; exact hb (Finset.mem_insert_self _ _)
    have htW : t ∈ insert z (P.comp {z} t) := Finset.mem_insert_of_mem (P.mem_comp_self htv)
    have hxW : x ∈ insert z (P.comp {z} t) := by
      rcases hxt with rfl | ⟨rfl, -⟩
      · exact htW
      · exact Finset.mem_insert_self _ _
    refine ⟨insert z (P.comp {z} t), z, hWsub, hxW, Finset.mem_insert_self _ _, ?_, hbd,
      fun w hw => hc x hx w (hWsub hw), ?_⟩
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hWsub]
      by_contra hall
      push_neg at hall
      have hpz : p ≠ z := by simpa using (Finset.mem_sdiff.1 hp).2
      have hqz : q ≠ z := by simpa using (Finset.mem_sdiff.1 hq).2
      have hpc : p ∈ P.comp {z} t := by
        rcases Finset.mem_insert.1 (hall p (Finset.mem_sdiff.1 hp).1) with h | h
        · exact absurd h hpz
        · exact h
      have hqc : q ∈ P.comp {z} t := by
        rcases Finset.mem_insert.1 (hall q (Finset.mem_sdiff.1 hq).1) with h | h
        · exact absurd h hqz
        · exact h
      exact hpq (P.reachIn_trans (P.reachIn_symm (P.mem_comp.1 hpc).2) (P.mem_comp.1 hqc).2)
    · rcases hxt with rfl | ⟨rfl, rfl⟩
      · by_cases hyW : y ∈ insert z (P.comp {z} x)
        · exact Or.inl hyW
        · exact Or.inr ⟨htz, hyW, hc⟩
      · exact Or.inl htW
  · have hWsub : P.verts.filter (P.ReachIn ↑P.verts x) ⊆ P.verts := Finset.filter_subset _ _
    have hxW : x ∈ P.verts.filter (P.ReachIn ↑P.verts x) :=
      Finset.mem_filter.2 ⟨hx, P.reachIn_refl _ x⟩
    refine ⟨P.verts.filter (P.ReachIn ↑P.verts x), x, hWsub, hxW, hxW, ?_, ?_,
      fun w hw => (Finset.mem_filter.1 hw).2, Or.inl (Finset.mem_filter.2 ⟨hy, hr⟩)⟩
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hWsub]
      by_contra hall
      push_neg at hall
      apply hc
      intro a ha b hb
      exact P.reachIn_trans (P.reachIn_symm (Finset.mem_filter.1 (hall a ha)).2)
        (Finset.mem_filter.1 (hall b hb)).2
    · intro a b hab ha hb
      exfalso; apply hb
      exact Finset.mem_filter.2 ⟨P.adj_mem' hab,
        P.reachIn_trans (Finset.mem_filter.1 ha).2 (P.reachIn_of_adj hab (P.adj_mem hab) (P.adj_mem' hab))⟩

 

section FaceCycle

variable {P}

lemma faceCycle_period {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (m : ℕ) :
    P.faceSeq u0 v0 (n + m) = P.faceSeq u0 v0 m := by
  unfold faceSeq
  rw [P.dartSeq_shift, hC.2.2.1]

lemma faceCycle_mod {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (m : ℕ) :
    P.faceSeq u0 v0 m = P.faceSeq u0 v0 (m % n) := by
  have key : ∀ q r, P.faceSeq u0 v0 (n * q + r) = P.faceSeq u0 v0 r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm n, ← Nat.add_assoc,
        Nat.add_comm (n * q + r) n, faceCycle_period hC, ih]
  conv_lhs => rw [← Nat.div_add_mod m n]
  exact key _ _

lemma faceCycle_idx {u0 v0 z : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (hz : P.OnFace u0 v0 z) : ∃ j, j < n ∧ P.faceSeq u0 v0 j = z := by
  obtain ⟨m, hm⟩ := hz
  exact ⟨m % n, Nat.mod_lt _ (by have := hC.2.1; omega), by rw [← faceCycle_mod hC]; exact hm⟩

lemma faceCycle_win {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {s t : ℕ} (hst : s ≤ t)
    (htn : t < s + n) (he : P.faceSeq u0 v0 s = P.faceSeq u0 v0 t) : s = t := by
  have hn : 0 < n := by have := hC.2.1; omega
  rw [faceCycle_mod hC s, faceCycle_mod hC t] at he
  have hmod := hC.2.2.2 _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) he
  have hdvd : n ∣ t - s := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm |> Nat.dvd_of_mod_eq_zero
  have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

 
lemma faceCycle_arc_path {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {p k : ℕ}
    (hk : k < n) : P.IsPathFT (seqArc (P.faceSeq u0 v0) p k) (P.faceSeq u0 v0 p)
      (P.faceSeq u0 v0 (p + k)) := by
  have hadj : ∀ m, P.adj (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) := P.adj_faceSeq hC.1
  refine ⟨⟨seqArc_ne_nil _ _ _, seqArc_isChain _ hadj p k, ?_, ?_⟩, seqArc_head? _ _ _, seqArc_getLast? _ _ _⟩
  · apply seqArc_nodup
    intro s t h1 h2 h3 h4 he
    rcases le_total s t with hst | hts
    · exact faceCycle_win hC hst (by omega) he
    · exact (faceCycle_win hC hts (by omega) he.symm).symm
  · intro z hz
    obtain ⟨t, -, -, rfl⟩ := (mem_seqArc _).1 hz
    exact P.adj_mem (hadj t)

lemma onFace_faceSeq (u0 v0 : V) (m : ℕ) : P.OnFace u0 v0 (P.faceSeq u0 v0 m) := ⟨m, rfl⟩

 
lemma faceCycle_arc_through {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k : ℕ} (hi : i < n)
    (hj : j < n) (hk : k < n) (hij : i ≠ j) (hik : i ≠ k) :
    ∃ A, P.IsPathFT A (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 k) ∧ (∀ z ∈ A, P.OnFace u0 v0 z) ∧
      ∃ m, UsesEdge A (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) ∧
        (P.faceSeq u0 v0 m = P.faceSeq u0 v0 j ∨ P.faceSeq u0 v0 (m + 1) = P.faceSeq u0 v0 j) := by
  obtain ⟨j', hj1, hj2, hcj⟩ : ∃ j', i < j' ∧ j' < i + n ∧ P.faceSeq u0 v0 j' = P.faceSeq u0 v0 j := by
    by_cases h : i < j
    · exact ⟨j, h, by omega, rfl⟩
    · exact ⟨n + j, by omega, by omega, faceCycle_period hC j⟩
  obtain ⟨k', hk1, hk2, hck⟩ : ∃ k', i < k' ∧ k' < i + n ∧ P.faceSeq u0 v0 k' = P.faceSeq u0 v0 k := by
    by_cases h : i < k
    · exact ⟨k, h, by omega, rfl⟩
    · exact ⟨n + k, by omega, by omega, faceCycle_period hC k⟩
  have hAC : ∀ p q, ∀ z ∈ seqArc (P.faceSeq u0 v0) p q, P.OnFace u0 v0 z := by
    intro p q z hz
    obtain ⟨t, -, -, rfl⟩ := (mem_seqArc _).1 hz
    exact onFace_faceSeq u0 v0 t
  by_cases hjk : j' ≤ k'
  · have hA := faceCycle_arc_path hC (p := i) (k := k' - i) (by omega)
    rw [show i + (k' - i) = k' by omega, hck] at hA
    refine ⟨_, hA, hAC _ _, j' - 1, seqArc_usesEdge _ (by omega) (by omega), Or.inr ?_⟩
    rw [show j' - 1 + 1 = j' by omega, hcj]
  · have hA := faceCycle_arc_path hC (p := k') (k := i + n - k') (by omega)
    rw [show k' + (i + n - k') = n + i by omega, faceCycle_period hC, hck] at hA
    refine ⟨_, hA.reverse, fun z hz => hAC _ _ z (List.mem_reverse.1 hz), j',
      (seqArc_usesEdge _ (by omega) (by omega)).reverse, Or.inl hcj⟩

end FaceCycle

 
lemma twoConn_none_edge (h2 : P.TwoConnected) {u0 v0 x y : V} (h0 : P.adj u0 v0)
    (hx : P.OnFace u0 v0 x) (hy : y ∈ P.verts) (hxy : x ≠ y) :
    ∃ a b, P.DartOnFace u0 v0 a b ∧ ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b := by
  obtain ⟨i, rfl⟩ := hx
  have hab : P.adj (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 (i + 1)) := P.adj_faceSeq h0 i
  refine ⟨P.faceSeq u0 v0 i, P.faceSeq u0 v0 (i + 1), ⟨i, (P.dartSeq_eq u0 v0 i)⟩, ?_⟩
  have hxv : P.faceSeq u0 v0 i ∈ P.verts := P.adj_mem hab
  by_cases hby : P.faceSeq u0 v0 (i + 1) = y
  · rw [← hby]
    refine ⟨[P.faceSeq u0 v0 i, P.faceSeq u0 v0 (i + 1)], ?_, Or.inl (List.subsegment_refl _)⟩
    exact (P.isPathFT_singleton (P.adj_mem' hab)).cons hab (by simpa using P.adj_ne hab)
  · have hconn := (P.deleteVerts_connected_iff {P.faceSeq u0 v0 i}).1 (h2.2.2 _ hxv)
    have hb' : P.faceSeq u0 v0 (i + 1) ∈ P.verts \ {P.faceSeq u0 v0 i} :=
      Finset.mem_sdiff.2 ⟨P.adj_mem' hab, by simpa using (P.adj_ne hab).symm⟩
    have hy' : y ∈ P.verts \ {P.faceSeq u0 v0 i} :=
      Finset.mem_sdiff.2 ⟨hy, by simpa using (Ne.symm hxy)⟩
    obtain ⟨R, hR, hRx⟩ := P.exists_isPathFT_of_reachIn (hconn _ hb' y hy') (P.adj_mem' hab) hb'
    have hxR : P.faceSeq u0 v0 i ∉ R := fun h => by simpa using (Finset.mem_sdiff.1 (hRx _ h)).2
    refine ⟨_, hR.cons hab hxR, ?_⟩
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hR.2.1
    rw [ht]
    exact Or.inl (List.prefix_append [P.faceSeq u0 v0 i, P.faceSeq u0 v0 (i + 1)] t).isInfix

 
lemma twoConn_vert_edge (h2 : P.TwoConnected) {u0 v0 x y w : V} (h0 : P.adj u0 v0)
    (hx : P.OnFace u0 v0 x) (hy : y ∈ P.verts) (hxy : x ≠ y) (hw : P.OnFace u0 v0 w)
    (hwx : w ≠ x) :
    ∃ a b, P.DartOnFace u0 v0 a b ∧ (a = w ∨ b = w) ∧ ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b := by
  obtain ⟨n, hC⟩ := P.twoConnected_faceCycle h2 h0
  have hCv : ∀ z, P.OnFace u0 v0 z → z ∈ P.verts := by
    rintro z ⟨m, rfl⟩; exact P.adj_mem (P.adj_faceSeq h0 m)
  obtain ⟨s, Y, hsC, hsx, hY, hYC⟩ : ∃ s Y, P.OnFace u0 v0 s ∧ s ≠ x ∧ P.IsPathFT Y s y ∧
      ∀ z ∈ Y, P.OnFace u0 v0 z → z = s := by
    by_cases hyC : P.OnFace u0 v0 y
    · refine ⟨y, [y], hyC, Ne.symm hxy, P.isPathFT_singleton hy, ?_⟩
      intro z hz _; simpa using hz
    · have hconn := (P.deleteVerts_connected_iff {x}).1 (h2.2.2 x (hCv x hx))
      have hy' : y ∈ P.verts \ {x} := Finset.mem_sdiff.2 ⟨hy, by simpa using (Ne.symm hxy)⟩
      have hw' : w ∈ P.verts \ {x} := Finset.mem_sdiff.2 ⟨hCv w hw, by simpa using hwx⟩
      obtain ⟨R, hR, hRx⟩ := P.exists_isPathFT_of_reachIn (hconn y hy' w hw') hy hy'
      obtain ⟨l₁, s, l₂, hRe, hs, hl₁⟩ :=
        list_exists_first (P.OnFace u0 v0) R ⟨w, hR.last_mem, hw⟩
      have hsR : s ∈ R := by rw [hRe]; simp
      rw [hRe] at hR
      refine ⟨s, (l₁ ++ [s]).reverse, hs, ?_, hR.split.1.reverse, ?_⟩
      · intro h; subst h; simpa using (Finset.mem_sdiff.1 (hRx s hsR)).2
      · intro z hz hzC
        rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | hz
        · exact absurd hzC (hl₁ z hz)
        · exact hz
  obtain ⟨i, hi, rfl⟩ := faceCycle_idx hC hx
  obtain ⟨j, hj, rfl⟩ := faceCycle_idx hC hw
  obtain ⟨k, hk, rfl⟩ := faceCycle_idx hC hsC
  have hij : i ≠ j := fun h => hwx (by rw [h])
  have hik : i ≠ k := fun h => hsx (by rw [h])
  obtain ⟨A, hA, hAC, m, hAm, hm⟩ := faceCycle_arc_through hC hi hj hk hij hik
  refine ⟨P.faceSeq u0 v0 m, P.faceSeq u0 v0 (m + 1), ⟨m, P.dartSeq_eq u0 v0 m⟩, hm,
    A ++ Y.tail, ?_, hAm.append_right _⟩
  refine P.isPathFT_append hA hY ?_
  intro z hz1 hz2
  exact hYC z hz2 (hAC z hz1)

end PGraph

end GNW
end Source_PlanarOzekiSplit

section Source_PlanarBridgeCross
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 
lemma comp_disjoint_of_not_mem {S : Finset V} {u w : V} (hw : w ∉ P.comp S u) :
    Disjoint (P.comp S u) (P.comp S w) := by
  rcases P.comp_eq_or_disjoint S u w with h | h
  · by_cases hwS : w ∈ P.verts \ S
    · exact absurd (by rw [h]; exact P.mem_comp_self hwS) hw
    · rw [P.comp_eq_empty hwS]; exact Finset.disjoint_empty_right _
  · exact h

 
lemma exists_adj_of_mem_comp_union_att {S : Finset V} {u x : V}
    (hx : x ∈ P.comp S u ∪ P.att S u) : ∃ x' ∈ P.comp S u, x' = x ∨ P.adj x' x := by
  rcases Finset.mem_union.1 hx with h | h
  · exact ⟨x, h, Or.inl rfl⟩
  · obtain ⟨-, w, hw, hwx⟩ := P.mem_att.1 h
    exact ⟨w, hw, Or.inr hwx⟩

lemma mem_verts_of_mem_comp_union_att {S : Finset V} {u x : V}
    (hx : x ∈ P.comp S u ∪ P.att S u) : x ∈ P.verts := by
  obtain ⟨x', hx', h⟩ := P.exists_adj_of_mem_comp_union_att hx
  rcases h with rfl | h
  · exact P.mem_verts_of_mem_comp hx'
  · exact P.adj_mem' h

 
private lemma not_touch_of_mem_comp {S : Finset V} {a b x : V}
    (ht : x ∈ P.comp S a ∪ P.att S a) (hx : x ∈ P.comp S b)
    (hd : Disjoint (P.comp S a) (P.comp S b)) : False := by
  rcases Finset.mem_union.1 ht with h | h
  · exact Finset.disjoint_left.1 hd h hx
  · exact P.not_mem_of_mem_comp hx (P.att_subset S a h)

 
theorem exists_path_via_comp {S : Finset V} {u x y : V} (hx : x ∈ P.comp S u ∪ P.att S u)
    (hy : y ∈ P.comp S u ∪ P.att S u) :
    ∃ l, P.IsPathFT l x y ∧ ∀ z ∈ l, z = x ∨ z = y ∨ z ∈ P.comp S u := by
  set A : Set V := ↑(P.comp S u) ∪ {x, y} with hA
  have hxA : x ∈ A := by simp [hA]
  have hyA : y ∈ A := by simp [hA]
  have hcA : ∀ z ∈ P.comp S u, z ∈ A := fun z hz => by simp [hA, hz]
  obtain ⟨x', hx', hxx'⟩ := P.exists_adj_of_mem_comp_union_att hx
  obtain ⟨y', hy', hyy'⟩ := P.exists_adj_of_mem_comp_union_att hy
  have h1 : P.ReachIn A x x' := by
    rcases hxx' with rfl | h
    · exact P.reachIn_refl A _
    · exact P.reachIn_of_adj (P.adj_symm h) hxA (hcA _ hx')
  have h2 : P.ReachIn A x' y' :=
    P.reachIn_mono (fun z hz => hcA z hz) (P.reachIn_of_mem_comp hx' hy')
  have h3 : P.ReachIn A y' y := by
    rcases hyy' with rfl | h
    · exact P.reachIn_refl A _
    · exact P.reachIn_of_adj h (hcA _ hy') hyA
  obtain ⟨l, hl, hlA⟩ := P.exists_isPathFT_of_reachIn
    (P.reachIn_trans (P.reachIn_trans h1 h2) h3) (P.mem_verts_of_mem_comp_union_att hx) hxA
  refine ⟨l, hl, fun z hz => ?_⟩
  have := hlA z hz
  simp only [hA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at this
  tauto

 
lemma faceCycle_bridge_noCross_of_disjoint {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hd : Disjoint (P.comp S u) (P.comp S w)) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (hi : P.faceSeq u0 v0 i ∈ P.comp S u ∪ P.att S u)
    (hk : P.faceSeq u0 v0 k ∈ P.comp S u ∪ P.att S u)
    (hj : P.faceSeq u0 v0 j ∈ P.comp S w ∪ P.att S w)
    (hl' : P.faceSeq u0 v0 l ∈ P.comp S w ∪ P.att S w) : False := by
  have hinj := hC.2.2.2
  obtain ⟨p, hp, hpz⟩ := P.exists_path_via_comp hi hk
  obtain ⟨q, hq, hqz⟩ := P.exists_path_via_comp hj hl'
  obtain ⟨z, hzp, hzq⟩ := P.faceCycle_noCross hC hij hjk hkl hl hp hq
  rcases hpz z hzp with rfl | rfl | hz1 <;> rcases hqz _ hzq with h2 | h2 | h2
  · have := hinj i j (by omega) (by omega) h2; omega
  · have := hinj i l (by omega) (by omega) h2; omega
  · exact P.not_touch_of_mem_comp hi h2 hd
  · have := hinj k j (by omega) (by omega) h2; omega
  · have := hinj k l (by omega) (by omega) h2; omega
  · exact P.not_touch_of_mem_comp hk h2 hd
  · exact P.not_touch_of_mem_comp hj (h2 ▸ hz1) hd.symm
  · exact P.not_touch_of_mem_comp hl' (h2 ▸ hz1) hd.symm
  · exact Finset.disjoint_left.1 hd hz1 h2

 

theorem faceCycle_bridge_noCross {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (hi : P.faceSeq u0 v0 i ∈ P.comp S u ∪ P.att S u)
    (hk : P.faceSeq u0 v0 k ∈ P.comp S u ∪ P.att S u)
    (hj : P.faceSeq u0 v0 j ∈ P.comp S w ∪ P.att S w)
    (hl' : P.faceSeq u0 v0 l ∈ P.comp S w ∪ P.att S w) : False :=
  P.faceCycle_bridge_noCross_of_disjoint hC S (P.comp_disjoint_of_not_mem hw) hij hjk hkl hl
    hi hk hj hl'

 

theorem faceCycle_bridge_nested {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {a b a' b' : ℕ}
    (hbn : b < n) (hb'n : b' < n)
    (ha : P.faceSeq u0 v0 a ∈ P.comp S u ∪ P.att S u)
    (hb : P.faceSeq u0 v0 b ∈ P.comp S u ∪ P.att S u)
    (ha' : P.faceSeq u0 v0 a' ∈ P.comp S w ∪ P.att S w)
    (hb' : P.faceSeq u0 v0 b' ∈ P.comp S w ∪ P.att S w) :
    (a ≤ a' ∧ b' ≤ b) ∨ (a' ≤ a ∧ b ≤ b') ∨ b ≤ a' ∨ b' ≤ a := by
  have hd := P.comp_disjoint_of_not_mem hw
  by_contra hcon
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · exact P.faceCycle_bridge_noCross_of_disjoint hC S hd h1 (by omega) (by omega) hb'n
      ha hb ha' hb'
  · omega
  · exact P.faceCycle_bridge_noCross_of_disjoint hC S hd.symm h1 (by omega) (by omega) hbn
      ha' hb' ha hb

 
theorem faceCycle_bridge_inside {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {a b m t : ℕ}
    (ham : a < m) (hmb : m < b) (hbn : b < n) (htn : t < n)
    (ha : P.faceSeq u0 v0 a ∈ P.comp S u ∪ P.att S u)
    (hb : P.faceSeq u0 v0 b ∈ P.comp S u ∪ P.att S u)
    (hm : P.faceSeq u0 v0 m ∈ P.comp S w ∪ P.att S w)
    (ht : P.faceSeq u0 v0 t ∈ P.comp S w ∪ P.att S w) : a ≤ t ∧ t ≤ b := by
  have hd := P.comp_disjoint_of_not_mem hw
  by_contra hcon
  rcases Nat.lt_or_ge t a with h1 | h1
  · exact P.faceCycle_bridge_noCross_of_disjoint hC S hd.symm h1 ham hmb hbn ht hm ha hb
  · have h2 : b < t := by omega
    exact P.faceCycle_bridge_noCross_of_disjoint hC S hd ham hmb h2 htn ha hb hm ht

 

theorem faceCycle_bridge_enclosed {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u : V} {a m b o : ℕ} (ham : a < m) (hmb : m < b) (hbn : b < n)
    (ho : o < a ∨ (b < o ∧ o < n))
    (ha : P.faceSeq u0 v0 a ∈ P.comp S u ∪ P.att S u)
    (hb : P.faceSeq u0 v0 b ∈ P.comp S u ∪ P.att S u)
    {q : List V} (hq : P.IsPathFT q (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 o))
    (hqB : ∀ z ∈ q, z ∉ P.comp S u) (hqa : P.faceSeq u0 v0 a ∉ q)
    (hqb : P.faceSeq u0 v0 b ∉ q) : False := by
  obtain ⟨p, hp, hpz⟩ := P.exists_path_via_comp ha hb
  have hdisj : ∀ z, z ∈ p → z ∈ q → False := by
    intro z hzp hzq
    rcases hpz z hzp with rfl | rfl | h
    · exact hqa hzq
    · exact hqb hzq
    · exact hqB z hzq h
  rcases ho with ho | ⟨ho, hon⟩
  · obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross hC ho ham hmb hbn hq.reverse hp
    exact hdisj z hz2 (List.mem_reverse.1 hz1)
  · obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross hC ham hmb ho hon hp hq
    exact hdisj z hz1 hz2

 

 
noncomputable def segTouch (u0 v0 : V) (S : Finset V) (u : V) (s e : ℕ) : Finset ℕ :=
  (Finset.Icc s e).filter (fun t => P.faceSeq u0 v0 t ∈ P.comp S u ∪ P.att S u)

lemma mem_segTouch {u0 v0 : V} {S : Finset V} {u : V} {s e t : ℕ} :
    t ∈ P.segTouch u0 v0 S u s e ↔
      s ≤ t ∧ t ≤ e ∧ P.faceSeq u0 v0 t ∈ P.comp S u ∪ P.att S u := by
  unfold segTouch
  rw [Finset.mem_filter, Finset.mem_Icc, and_assoc]

 
theorem segTouch_nested {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {s e : ℕ} (he : e < n)
    (hB : (P.segTouch u0 v0 S u s e).Nonempty) (hD : (P.segTouch u0 v0 S w s e).Nonempty) :
    ((P.segTouch u0 v0 S u s e).min' hB ≤ (P.segTouch u0 v0 S w s e).min' hD ∧
        (P.segTouch u0 v0 S w s e).max' hD ≤ (P.segTouch u0 v0 S u s e).max' hB) ∨
      ((P.segTouch u0 v0 S w s e).min' hD ≤ (P.segTouch u0 v0 S u s e).min' hB ∧
        (P.segTouch u0 v0 S u s e).max' hB ≤ (P.segTouch u0 v0 S w s e).max' hD) ∨
      (P.segTouch u0 v0 S u s e).max' hB ≤ (P.segTouch u0 v0 S w s e).min' hD ∨
      (P.segTouch u0 v0 S w s e).max' hD ≤ (P.segTouch u0 v0 S u s e).min' hB := by
  have m1 := P.mem_segTouch.1 (Finset.min'_mem _ hB)
  have m2 := P.mem_segTouch.1 (Finset.max'_mem _ hB)
  have m3 := P.mem_segTouch.1 (Finset.min'_mem _ hD)
  have m4 := P.mem_segTouch.1 (Finset.max'_mem _ hD)
  exact P.faceCycle_bridge_nested hC S hw (by omega) (by omega) m1.2.2 m2.2.2 m3.2.2 m4.2.2

end PGraph

end GNW
end Source_PlanarBridgeCross
