import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part006
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part007

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscBridgeList
open Classical

namespace GNW

namespace PathList

variable {V : Type*}

 
noncomputable def nbr (l : List V) (v : V) : Finset V := l.toFinset.filter fun w => UsesEdge l v w

theorem mem_nbr {l : List V} {v w : V} : w ∈ nbr l v ↔ UsesEdge l v w := by
  unfold nbr
  rw [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.mem_right, h⟩⟩

theorem usesEdge_rel {R : V → V → Prop} {l : List V} (hl : l.IsChain R) {v w : V}
    (h : UsesEdge l v w) : R v w ∨ R w v := by
  rcases h with h | h
  · exact Or.inl (List.isChain_pair.1 (hl.subsegment h))
  · exact Or.inr (List.isChain_pair.1 (hl.subsegment h))

theorem not_usesEdge_singleton {a v w : V} : ¬ UsesEdge [a] v w := by
  rintro (h | h) <;> simpa using h.length_le

theorem segment_pair_cons_cons {a b x y : V} {l : List V} :
    [x, y] <:+: a :: b :: l ↔ (x = a ∧ y = b) ∨ [x, y] <:+: b :: l := by
  rw [List.subsegment_cons_iff]
  simp [List.cons_prefix_cons]

theorem usesEdge_cons_cons {a b v w : V} {l : List V} :
    UsesEdge (a :: b :: l) v w ↔ (v = a ∧ w = b) ∨ (v = b ∧ w = a) ∨ UsesEdge (b :: l) v w := by
  unfold UsesEdge
  rw [segment_pair_cons_cons, segment_pair_cons_cons]
  tauto

 
theorem card_nbr : ∀ {l : List V}, l.Nodup → ∀ {v : V}, v ∈ l →
    (nbr l v).card =
      (if l.head? = some v then 0 else 1) + (if l.getLast? = some v then 0 else 1)
  | [], _, v, hv => by simp at hv
  | [a], _, v, hv => by
    rw [List.mem_singleton] at hv
    subst hv
    have : nbr [v] v = ∅ := by
      ext w
      rw [mem_nbr]
      simp only [Finset.notMem_empty, iff_false]
      exact not_usesEdge_singleton
    simp [this]
  | a :: b :: l, hnd, v, hv => by
    have ha : a ∉ b :: l := (List.nodup_cons.1 hnd).1
    have hnd' : (b :: l).Nodup := (List.nodup_cons.1 hnd).2
    have hlast : (a :: b :: l).getLast? = (b :: l).getLast? := List.getLast?_cons_cons
    by_cases hva : v = a
    · subst hva
      have : nbr (v :: b :: l) v = {b} := by
        ext w
        rw [mem_nbr, Finset.mem_singleton, usesEdge_cons_cons]
        constructor
        · rintro (⟨-, h⟩ | ⟨h1, -⟩ | h)
          · exact h
          · exact absurd (h1 ▸ (by simp : b ∈ b :: l)) ha
          · exact absurd h.mem_left ha
        · rintro rfl
          exact Or.inl ⟨rfl, rfl⟩
      rw [this, Finset.card_singleton, hlast]
      have hl2 : (b :: l).getLast? ≠ some v := fun h => ha (List.mem_of_getLast? h)
      simp [hl2]
    · have hv' : v ∈ b :: l := (List.mem_cons.1 hv).resolve_left hva
      have ih := card_nbr hnd' hv'
      have hav : ¬ (a :: b :: l).head? = some v := by
        simp only [List.head?_cons, Option.some.injEq]
        exact Ne.symm hva
      by_cases hvb : v = b
      · subst hvb
        have : nbr (a :: v :: l) v = insert a (nbr (v :: l) v) := by
          ext w
          rw [Finset.mem_insert, mem_nbr, mem_nbr, usesEdge_cons_cons]
          constructor
          · rintro (⟨h, -⟩ | ⟨-, h⟩ | h)
            · exact absurd h hva
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inr (Or.inl ⟨rfl, h⟩)
            · exact Or.inr (Or.inr h)
        have han : a ∉ nbr (v :: l) v := fun h => ha (mem_nbr.1 h).mem_right
        rw [this, Finset.card_insert_of_notMem han, ih, hlast, if_neg hav]
        simp only [List.head?_cons, if_true]
        omega
      · have : nbr (a :: b :: l) v = nbr (b :: l) v := by
          ext w
          rw [mem_nbr, mem_nbr, usesEdge_cons_cons]
          constructor
          · rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
            · exact absurd h hva
            · exact absurd h hvb
            · exact h
          · intro h
            exact Or.inr (Or.inr h)
        have hbv : ¬ (b :: l).head? = some v := by
          simp only [List.head?_cons, Option.some.injEq]
          exact Ne.symm hvb
        rw [this, ih, hlast, if_neg hav, if_neg hbv]

theorem eq_singleton {l : List V} (hl : l.Nodup) {x : V} (h1 : l.head? = some x)
    (h2 : l.getLast? = some x) : l = [x] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h1
  cases t with
  | nil => rfl
  | cons b t =>
    exfalso
    rw [List.getLast?_cons_cons] at h2
    exact (List.nodup_cons.1 hl).1 (List.mem_of_getLast? h2)

 
theorem reach_of_mem {R : V → V → Prop} : ∀ {l : List V}, l.IsChain R → ∀ {x y : V},
    l.head? = some x → y ∈ l → Relation.ReflTransGen R x y
  | [], _, _, _, hx, _ => by simp at hx
  | [a], _, x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    rw [List.mem_singleton] at hy
    subst hx hy
    exact Relation.ReflTransGen.refl
  | a :: b :: l, hl, x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.isChain_cons_cons] at hl
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hl.1 (reach_of_mem hl.2 rfl hy)

 
theorem mem_of_closed {R : V → V → Prop} (hR : ∀ {a b}, R a b → R b a) {A : Set V}
    (hA : ∀ {a b}, a ∈ A → R a b → b ∈ A) : ∀ {l : List V}, l.IsChain R → ∀ {x : V},
    x ∈ l → x ∈ A → ∀ y ∈ l, y ∈ A
  | [], _, _, hx, _, _, _ => by simp at hx
  | [a], _, x, hx, hxA, y, hy => by
    rw [List.mem_singleton] at hx hy
    rw [hy, ← hx]
    exact hxA
  | a :: b :: l, hl, x, hx, hxA, y, hy => by
    rw [List.isChain_cons_cons] at hl
    have hb : b ∈ A := by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hA hxA hl.1
      · exact mem_of_closed hR hA hl.2 hx hxA b (by simp)
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hA hb (hR hl.1)
    · exact mem_of_closed hR hA hl.2 (by simp) hb y hy

end PathList

end GNW
end Source_DiscBridgeList

section Source_DiscFourFace
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (Γ : PGraph V)

 
noncomputable def attData (C X : Finset V) (hC : C ⊆ Γ.verts) (hX : X ⊆ Γ.verts)
    (hN : ∀ c ∈ C, ∀ w, Γ.adj c w → w ∈ C ∪ X) : Γ.SubData where
  W := C ∪ X
  K u v := Γ.adj u v ∧ (u ∈ C ∨ v ∈ C)
  K_symm := fun ⟨h, h'⟩ => ⟨Γ.adj_symm h, h'.symm⟩
  K_adj := fun h => h.1
  K_mem := by
    rintro u v ⟨h, hu | hv⟩
    · exact Finset.mem_union_left _ hu
    · exact hN v hv u (Γ.adj_symm h)
  W_sub := Finset.union_subset hC hX


 

 
lemma attF_merged_dartSeq (D : Γ.SubData) {u0 v0 a b : V} (h : Γ.Merged D u0 v0 a b) (n : ℕ) :
    Γ.Merged D u0 v0 (Γ.dartSeq a b n).1 (Γ.dartSeq a b n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact Merged.step ih

 
lemma attF_merged_unstep (D : Γ.SubData) {u0 v0 a b : V} (hab : Γ.adj a b)
    (h : Γ.Merged D u0 v0 b (Γ.rot b a)) : Γ.Merged D u0 v0 a b := by
  obtain ⟨p, hp, hpe⟩ := Γ.dartSeq_periodic hab
  have h1 := Γ.attF_merged_dartSeq D h (p - 1)
  have he : Γ.dartSeq b (Γ.rot b a) (p - 1) = (a, b) := by
    have := Γ.dartSeq_shift a b 1 (p - 1)
    rw [show 1 + (p - 1) = p by omega, hpe] at this
    exact this.symm
  rw [he] at h1
  exact h1

 

lemma attF_merged_fwd (D : Γ.SubData) {u0 v0 z u : V} (hu : Γ.Merged D u0 v0 u z) :
    ∀ j, 0 < j → (∀ i, 0 < i → i < j → ¬ D.K z ((Γ.rot z)^[i] u)) →
      Γ.Merged D u0 v0 z ((Γ.rot z)^[j] u) := by
  intro j
  induction j with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ j ih =>
    intro _ hK
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; exact Merged.step hu
    · have h1 := ih hj (fun i hi _ => hK i hi (by omega))
      have h2 := Merged.cross h1 (hK j hj (by omega))
      rw [Function.iterate_succ_apply']
      exact Merged.step h2

 

lemma attF_merged_bwd (D : Γ.SubData) {u0 v0 z u : V} (hzu : Γ.adj z u) :
    ∀ j, 0 < j → (∀ i, 0 < i → i < j → ¬ D.K z ((Γ.rot z)^[i] u)) →
      Γ.Merged D u0 v0 z ((Γ.rot z)^[j] u) → Γ.Merged D u0 v0 u z := by
  intro j
  induction j with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ j ih =>
    intro _ hK hm
    rw [Function.iterate_succ_apply'] at hm
    have hw : Γ.adj z ((Γ.rot z)^[j] u) := Γ.rot_iterate_adj hzu j
    have h1 := Γ.attF_merged_unstep D (Γ.adj_symm hw) hm
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; exact h1
    · have hnK : ¬ D.K ((Γ.rot z)^[j] u) z := fun h => hK j hj (by omega) (D.K_symm h)
      exact ih hj (fun i hi _ => hK i hi (by omega)) (Merged.cross h1 hnK)

 

lemma attF_merged_free (D : Γ.SubData) {u0 v0 z u : V} (hu : Γ.Merged D u0 v0 u z)
    (huz : Γ.adj u z) (hfree : ∀ w, ¬ D.K z w) {w : V} (hw : Γ.adj z w) :
    Γ.Merged D u0 v0 z w := by
  obtain ⟨n, hn⟩ := Γ.rot_orbit (Γ.adj_symm huz) hw
  obtain ⟨p, hp, hpu⟩ := Γ.rot_period (Γ.adj_symm huz)
  have := Γ.attF_merged_fwd D hu (n + p) (by omega) (fun i _ _ => hfree _)
  rwa [Function.iterate_add_apply, hpu, hn] at this

 
lemma attF_reachIn_lift (Q : PGraph V) {A B : Set V} (hstep : ∀ a b, Γ.adjIn A a b → Q.adjIn B a b)
    {u v : V} (h : Γ.ReachIn A u v) : Q.ReachIn B u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hstep _ _ hbc)

 

private lemma attF_bool_absurd {a : Bool} (h : a = !a) : False := by
  revert h; cases a <;> decide

private lemma attF_bool_eq {a b c : Bool} (h1 : a ≠ c) (h2 : a = !b) : b = c := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> decide

section attFside

variable {Γ} {E : V → V → Prop} {s : V → V → Bool}
  (hface : ∀ {u v}, Γ.adj u v → s v (Γ.rot v u) = s u v)
  (hflip : ∀ {u v}, Γ.adj u v → (s u v ≠ s v u ↔ E u v))

include hflip in
 
lemma attF_side_symm {x y : V} (h : Γ.adj x y) (hE : ¬ E x y) : s y x = s x y := by
  by_contra hne; exact hE ((hflip h).1 (Ne.symm hne))

include hflip in
 
lemma attF_side_neg {x y : V} (h : Γ.adj x y) (hE : E x y) : s y x = !s x y := by
  have h1 := (hflip h).2 hE
  revert h1; cases s x y <;> cases s y x <;> decide

include hface hflip in
 
lemma attF_side_const {x y w : V} (hy : Γ.adj x y) (hw : Γ.adj x w)
    (hx : ∀ w, Γ.adj x w → ¬ E x w) : s x w = s x y := by
  obtain ⟨n, rfl⟩ := Γ.rot_orbit hy hw
  clear hw
  induction n with
  | zero => rfl
  | succ n ih =>
    have hadj := Γ.rot_iterate_adj hy n
    rw [Function.iterate_succ_apply', hface (Γ.adj_symm hadj),
      attF_side_symm hflip hadj (hx _ hadj)]
    exact ih

include hface hflip in
 

lemma attF_side_arc {z y y' : V} (hzy : Γ.adj z y) (hzy' : Γ.adj z y') (hne : y ≠ y')
    (hE : ∀ w, E z w ↔ (w = y ∨ w = y')) :
    ∃ n, 0 < n ∧ (Γ.rot z)^[n] y = y' ∧ (∀ j, 0 < j → j < n → ¬ E z ((Γ.rot z)^[j] y)) ∧
      ∀ j, 0 < j → j ≤ n → s z ((Γ.rot z)^[j] y) = !s z y := by
  obtain ⟨p, hp, hpy⟩ := Γ.rot_period hzy
  have hex : ∃ n, 0 < n ∧ E z ((Γ.rot z)^[n] y) :=
    ⟨p, hp, by rw [hpy]; exact (hE y).2 (Or.inl rfl)⟩
  have hn : 0 < Nat.find hex ∧ E z ((Γ.rot z)^[Nat.find hex] y) := Nat.find_spec hex
  have hmin : ∀ j, 0 < j → j < Nat.find hex → ¬ E z ((Γ.rot z)^[j] y) :=
    fun j hj hjn hEj => Nat.find_min hex hjn ⟨hj, hEj⟩
  have hval : ∀ j, 0 < j → j ≤ Nat.find hex → s z ((Γ.rot z)^[j] y) = !s z y := by
    intro j
    induction j with
    | zero => intro h; exact absurd h (lt_irrefl 0)
    | succ j ih =>
      intro _ hjn
      have hadj := Γ.rot_iterate_adj hzy j
      rw [Function.iterate_succ_apply', hface (Γ.adj_symm hadj)]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        exact attF_side_neg hflip hzy ((hE y).2 (Or.inl rfl))
      · rw [attF_side_symm hflip hadj (hmin j hj (by omega))]
        exact ih hj (by omega)
  refine ⟨Nat.find hex, hn.1, ?_, hmin, hval⟩
  rcases (hE _).1 hn.2 with h | h
  · exfalso
    obtain ⟨k, hk⟩ := Γ.rot_orbit hzy hzy'
    have hper : Function.IsPeriodicPt (Γ.rot z) (Nat.find hex) y := h
    have hk' : (Γ.rot z)^[k % Nat.find hex] y = y' := by
      rw [hper.iterate_mod_apply]; exact hk
    rcases Nat.eq_zero_or_pos (k % Nat.find hex) with h0 | h0
    · rw [h0] at hk'; exact hne hk'
    · exact hmin _ h0 (Nat.mod_lt _ hn.1) ((hE _).2 (Or.inr hk'))
  · exact h

end attFside

 
theorem attach_sameFace (C X : Finset V) (hC : C ⊆ Γ.verts) (hX : X ⊆ Γ.verts)
    (hN : ∀ c ∈ C, ∀ w, Γ.adj c w → w ∈ C ∪ X) (hCX : Disjoint C X)
    (hCconn : ∀ c ∈ C, ∀ c' ∈ C, Γ.ReachIn ↑C c c')
    (hXC : ∀ x ∈ X, ∃ c ∈ C, Γ.adj x c) (hXne : X.Nonempty)
    (E : V → V → Prop) (hEs : ∀ {u v}, E u v → E v u) (hEadj : ∀ {u v}, E u v → Γ.adj u v)
    (hEv : ∀ v, Even (Γ.verts.filter (fun u => E v u)).card)
    (hEC : ∀ {u v}, E u v → u ∉ C)
    (r r0 : V) (hr0 : Γ.adj r r0) (hrC : r ∉ C) (hrN : ∀ w, Γ.adj r w → w ∉ C)
    (hdeg : ∀ z, Relation.ReflTransGen E r z → z ≠ r → (∃ w ∈ C, Γ.adj z w) →
      ∃ y1 y2, y1 ≠ y2 ∧ ∀ w, E z w ↔ (w = y1 ∨ w = y2))
    (hXr : ∀ x ∈ X, Relation.ReflTransGen E r x ∨ Γ.adj r x) :
    ∃ a b, (Γ.restrict (Γ.attData C X hC hX hN)).adj a b ∧
      ∀ x ∈ X, (Γ.restrict (Γ.attData C X hC hX hN)).OnFace a b x := by
  set D := Γ.attData C X hC hX hN with hD
  have hKD : ∀ a b, D.K a b ↔ (Γ.adj a b ∧ (a ∈ C ∨ b ∈ C)) := fun _ _ => Iff.rfl
  
  have hnK : ∀ {u v}, u ∉ C → v ∉ C → ¬ D.K u v := by
    intro u v hu hv hK
    rcases ((hKD u v).1 hK).2 with h | h
    · exact hu h
    · exact hv h
  have hEK : ∀ {u v}, E u v → ¬ D.K u v := fun h => hnK (hEC h) (hEC (hEs h))
  have hfreeK : ∀ z, z ∉ C → ¬ (∃ w ∈ C, Γ.adj z w) → ∀ w, ¬ D.K z w := by
    intro z hz hzw w hK
    obtain ⟨hadj, h | h⟩ := (hKD z w).1 hK
    · exact hz h
    · exact hzw ⟨w, h, hadj⟩
  
  obtain ⟨s, hface, hflip⟩ := Γ.jordan E hEs hEadj hEv
  obtain ⟨x0, hx0⟩ := hXne
  obtain ⟨c0, hc0, hx0c0⟩ := hXC x0 hx0
  have hnoE : ∀ c ∈ C, ∀ w, Γ.adj c w → ¬ E c w := fun c hc w _ h => hEC h hc
  have hσC' : ∀ c, Γ.ReachIn ↑C c0 c → ∀ w, Γ.adj c w → s c w = s c0 x0 := by
    intro c hr
    unfold ReachIn at hr
    induction hr with
    | refl =>
      intro w hw
      exact attF_side_const hface hflip (Γ.adj_symm hx0c0) hw (hnoE c0 hc0)
    | @tail b c' _ hbc ih =>
      intro w hw
      have hbC : b ∈ C := hbc.2.1
      have hc'C : c' ∈ C := hbc.2.2
      rw [attF_side_const hface hflip (Γ.adj_symm hbc.1) hw (hnoE c' hc'C),
        attF_side_symm hflip hbc.1 (hnoE b hbC c' hbc.1)]
      exact ih c' hbc.1
  have hσN : ∀ z w, w ∈ C → Γ.adj z w → s z w = s c0 x0 := by
    intro z w hw hzw
    rw [attF_side_symm hflip (Γ.adj_symm hzw) (hnoE w hw z (Γ.adj_symm hzw))]
    exact hσC' w (hCconn c0 hc0 w hw) z (Γ.adj_symm hzw)
  
  have key3 : ∀ z y1 y2, z ∉ C → y1 ≠ y2 → (∀ w, E z w ↔ (w = y1 ∨ w = y2)) →
      Γ.Merged D r r0 y1 z → Γ.Merged D r r0 z y2 := by
    intro z y1 y2 hz hne hE h1
    have hE1 : E z y1 := (hE y1).2 (Or.inl rfl)
    have hE2 : E z y2 := (hE y2).2 (Or.inr rfl)
    have ha1 := hEadj hE1
    have ha2 := hEadj hE2
    have hE' : ∀ w, E z w ↔ (w = y2 ∨ w = y1) := fun w => (hE w).trans Or.comm
    obtain ⟨n1, hn1, hy12, -, hv1⟩ := attF_side_arc hface hflip ha1 ha2 hne hE
    obtain ⟨n2, hn2, hy21, -, hv2⟩ := attF_side_arc hface hflip ha2 ha1 (Ne.symm hne) hE'
    have hKs : ∀ w, D.K z w → s z w = s c0 x0 := by
      intro w hK
      obtain ⟨hadj, h | h⟩ := (hKD z w).1 hK
      · exact absurd h hz
      · exact hσN z w h hadj
    by_cases hσ : s z y1 = s c0 x0
    · have := Γ.attF_merged_fwd D h1 n1 hn1 (fun i hi hin hK => by
        have h1' := hv1 i hi hin.le
        rw [hKs _ hK, ← hσ] at h1'
        exact attF_bool_absurd h1')
      rwa [hy12] at this
    · have h21 : s z y2 = s c0 x0 := by
        have h' := hv2 n2 hn2 le_rfl
        rw [hy21] at h'
        exact attF_bool_eq hσ h'
      have hm : Γ.Merged D r r0 z ((Γ.rot z)^[n2] y2) := by
        rw [hy21]; exact Merged.cross h1 (hEK (hEs hE1))
      have := Γ.attF_merged_bwd D ha2 n2 hn2 (fun i hi hin hK => by
        have h2' := hv2 i hi hin.le
        rw [hKs _ hK, ← h21] at h2'
        exact attF_bool_absurd h2') hm
      exact Merged.cross this (hEK (hEs hE2))
  
  have hr0' : Γ.Merged D r r0 r0 r := Merged.cross Merged.base (hnK hrC (hrN r0 hr0))
  have hfr : ∀ w, ¬ D.K r w := hfreeK r hrC (fun ⟨w, hw, hrw⟩ => hrN w hrw hw)
  have hreach : ∀ z, Relation.ReflTransGen E r z → ∀ y, E z y → Γ.Merged D r r0 y z := by
    intro z hz
    induction hz with
    | refl =>
      intro y hy
      exact Merged.cross (Γ.attF_merged_free D hr0' (Γ.adj_symm hr0) hfr (hEadj hy)) (hEK hy)
    | @tail z' z hz' hE ih =>
      intro y hy
      have hzz' : Γ.Merged D r r0 z' z := Merged.cross (ih z hE) (hEK (hEs hE))
      have hzC : z ∉ C := hEC (hEs hE)
      by_cases hc : ∃ w ∈ C, Γ.adj z w
      · have hzr : z ≠ r := by
          rintro rfl
          obtain ⟨w, hw, hrw⟩ := hc
          exact hrN w hrw hw
        obtain ⟨y1, y2, h12, hiff⟩ := hdeg z (Relation.ReflTransGen.tail hz' hE) hzr hc
        by_cases hyz : y = z'
        · rw [hyz]; exact hzz'
        · have hz'1 := (hiff z').1 (hEs hE)
          have hy1 := (hiff y).1 hy
          have hiff' : ∀ w, E z w ↔ (w = z' ∨ w = y) := by
            intro w
            rw [hiff w]
            rcases hz'1 with h1 | h1 <;> rcases hy1 with h2 | h2 <;> subst h1 <;> subst h2 <;>
              first | exact absurd rfl hyz | tauto
          exact Merged.cross (key3 z z' y hzC (Ne.symm hyz) hiff' hzz') (hEK hy)
      · exact Merged.cross
          (Γ.attF_merged_free D hzz' (hEadj hE) (hfreeK z hzC hc) (hEadj hy)) (hEK hy)
  
  have hhead : ∀ x ∈ X, ∃ u, Γ.Merged D r r0 u x := by
    intro x hx
    rcases hXr x hx with h | h
    · rcases Relation.ReflTransGen.cases_tail h with h' | ⟨z', -, hE⟩
      · exfalso
        obtain ⟨c, hc, hxc⟩ := hXC x hx
        rw [h'] at hxc
        exact hrN c hxc hc
      · exact ⟨z', hreach x h z' (hEs hE)⟩
    · exact ⟨r, Γ.attF_merged_free D hr0' (Γ.adj_symm hr0) hfr h⟩
  
  obtain ⟨u, hu⟩ := hhead x0 hx0
  have hux : Γ.adj u x0 := Γ.merged_adj D hr0 hu
  have hKx0 : D.K x0 c0 := (hKD x0 c0).2 ⟨hx0c0, Or.inr hc0⟩
  have hex : ∃ k, 0 < k ∧ D.K x0 ((Γ.rot x0)^[k] u) := by
    obtain ⟨n, hn⟩ := Γ.rot_orbit (Γ.adj_symm hux) hx0c0
    obtain ⟨p, hp, hpu⟩ := Γ.rot_period (Γ.adj_symm hux)
    refine ⟨n + p, by omega, ?_⟩
    rw [Function.iterate_add_apply, hpu, hn]; exact hKx0
  have hab : D.K x0 ((Γ.rot x0)^[Nat.find hex] u) := (Nat.find_spec hex).2
  have h1 := Γ.merged_subRot D hu hex
  refine ⟨x0, (Γ.rot x0)^[Nat.find hex] u, hab, ?_⟩
  intro x hx
  obtain ⟨u', hu'⟩ := hhead x hx
  obtain ⟨c, hc, hxc⟩ := hXC x hx
  have hW : ∀ y, y ∈ C ∪ X → y ∈ (↑D.W : Set V) := fun y hy => hy
  have hconn : (Γ.restrict D).ReachIn ↑D.W x0 x := by
    have h2 : (Γ.restrict D).ReachIn ↑D.W c0 c :=
      Γ.attF_reachIn_lift (Γ.restrict D) (fun a b ⟨hab, ha, hb⟩ =>
        ⟨(hKD a b).2 ⟨hab, Or.inl ha⟩, hW a (Finset.mem_union_left _ ha),
          hW b (Finset.mem_union_left _ hb)⟩) (hCconn c0 hc0 c hc)
    have h3 : (Γ.restrict D).adjIn ↑D.W x0 c0 :=
      ⟨hKx0, hW x0 (Finset.mem_union_right _ hx0), hW c0 (Finset.mem_union_left _ hc0)⟩
    have h4 : (Γ.restrict D).adjIn ↑D.W c x :=
      ⟨(hKD c x).2 ⟨Γ.adj_symm hxc, Or.inl hc⟩, hW c (Finset.mem_union_left _ hc),
        hW x (Finset.mem_union_right _ hx)⟩
    exact (Relation.ReflTransGen.head h3 h2).tail h4
  exact Γ.merged_onFace D hr0 hab h1 hu' (hW x (Finset.mem_union_right _ hx))
    ⟨c, (hKD x c).2 ⟨hxc, Or.inr hc⟩⟩ hconn

end PGraph

end GNW
end Source_DiscFourFace

section Source_PlanarOzekiII
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 
def OzekiIProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 x y a b : V⦄, Q.adj u0 v0 → Q.OnFace u0 v0 x → y ∈ Q.verts → Q.OnFace u0 v0 y →
    x ≠ y → Q.DartOnFace u0 v0 a b → (∃ l, Q.IsPathFT l x y ∧ UsesEdge l a b) →
    ∃ l, Q.IsPathFT l x y ∧ UsesEdge l a b ∧ Q.IsTutte l.toFinset ∧
      Q.Controls l.toFinset {z | Q.OnFace u0 v0 z}


 

 
noncomputable def oz2Ins (a b a' b' : V) (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a')
    (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) : PGraph V where
  verts := P.verts
  adj := P.insAdj a b
  adj_symm := fun h => insAdj_symm h
  adj_irrefl := insAdj_irrefl hab
  adj_mem := by
    rintro u v (h | ⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact P.adj_mem h
    · exact P.adj_mem ha
    · exact P.adj_mem hb
  rot := P.insRot a b a' b'
  rot_adj := fun h => insRot_adj hab ha hb h
  rot_inj := fun hu hw h => insRot_inj hab hnadj ha hb hu hw h
  rot_orbit := fun hu hw => insRot_orbit hab hnadj ha hb hu hw
  jordan := fun E hEs hEa hEv => insertEdge_jordan hab hnadj ha hb hface E hEs hEa hEv

 
lemma oz2_subRot_eq_rot {K : V → V → Prop} {v u : V} (h : K v (P.rot v u)) :
    P.subRot K v u = P.rot v u := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨1, Nat.one_pos, h⟩
  unfold subRot
  rw [dif_pos hex]
  have h1 : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨Nat.one_pos, h⟩
  have h0 : 0 < Nat.find hex := (Nat.find_spec hex).1
  have : Nat.find hex = 1 := by omega
  rw [this]; rfl

 
lemma oz2_rtg_mono {α : Type*} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b) {x y : α}
    (hr : Relation.ReflTransGen r x y) : Relation.ReflTransGen s x y := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

 

 
lemma oz2_comp_att {Q Q' : PGraph V} {Z S' : Finset V} (hv : Q'.verts = Q.verts \ Z)
    (hadj : ∀ a b, a ∉ S' ∪ Z → b ∉ Z → (Q.adj a b ↔ Q'.adj a b)) (u : V) :
    Q.comp (S' ∪ Z) u = Q'.comp S' u ∧
      ∀ p, p ∉ Z → (p ∈ Q.att (S' ∪ Z) u ↔ p ∈ Q'.att S' u) := by
  have hA : Q'.verts \ S' = Q.verts \ (S' ∪ Z) := by
    ext w
    simp only [hv, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hreach : ∀ w, Q.ReachIn ↑(Q.verts \ (S' ∪ Z)) u w ↔ Q'.ReachIn ↑(Q'.verts \ S') u w := by
    intro w
    rw [hA]
    unfold ReachIn
    constructor
    · intro h
      refine oz2_rtg_mono ?_ h
      rintro a b ⟨hab, ha, hb⟩
      have ha' := Finset.mem_sdiff.1 (Finset.mem_coe.1 ha)
      have hb' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hb)
      exact ⟨(hadj a b ha'.2 (fun h => hb'.2 (Finset.mem_union_right _ h))).1 hab, ha, hb⟩
    · intro h
      refine oz2_rtg_mono ?_ h
      rintro a b ⟨hab, ha, hb⟩
      have ha' := Finset.mem_sdiff.1 (Finset.mem_coe.1 ha)
      have hb' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hb)
      exact ⟨(hadj a b ha'.2 (fun h => hb'.2 (Finset.mem_union_right _ h))).2 hab, ha, hb⟩
  have hcomp : Q.comp (S' ∪ Z) u = Q'.comp S' u := by
    ext w
    rw [Q.mem_comp, Q'.mem_comp, hreach, hA]
  refine ⟨hcomp, fun p hp => ?_⟩
  rw [Q.mem_att, Q'.mem_att, hcomp]
  have hw0 : ∀ w ∈ Q'.comp S' u, w ∉ S' ∪ Z := by
    intro w hw
    have := Q'.comp_subset S' u hw
    rw [hA] at this
    exact (Finset.mem_sdiff.1 this).2
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    refine ⟨?_, w, hw, (hadj w p (hw0 w hw) hp).1 hwp⟩
    rcases Finset.mem_union.1 hpS with h | h
    · exact h
    · exact absurd h hp
  · rintro ⟨hpS, w, hw, hwp⟩
    exact ⟨Finset.mem_union_left _ hpS, w, hw, (hadj w p (hw0 w hw) hp).2 hwp⟩

 
lemma oz2_comp_att_same {Q Q' : PGraph V} {S : Finset V} (hv : Q'.verts = Q.verts)
    (hadj : ∀ a b, a ∉ S → (Q.adj a b ↔ Q'.adj a b)) (u : V) :
    Q.comp S u = Q'.comp S u ∧ Q.att S u = Q'.att S u := by
  have h := oz2_comp_att (Z := ∅) (S' := S) (Q := Q) (Q' := Q') (by rw [hv, Finset.sdiff_empty])
    (fun a b ha _ => hadj a b (by simpa using ha)) u
  rw [Finset.union_empty] at h
  refine ⟨h.1, ?_⟩
  ext p
  exact h.2 p (Finset.notMem_empty p)

lemma oz2_tutte_congr {Q Q' : PGraph V} {S : Finset V} (hv : Q'.verts = Q.verts)
    (hadj : ∀ a b, a ∉ S → (Q.adj a b ↔ Q'.adj a b)) : Q'.IsTutte S → Q.IsTutte S := by
  intro h u hu
  rw [(oz2_comp_att_same hv hadj u).2]
  exact h u (by rw [hv]; exact hu)

lemma oz2_controls_congr {Q Q' : PGraph V} {S : Finset V} (hv : Q'.verts = Q.verts)
    (hadj : ∀ a b, a ∉ S → (Q.adj a b ↔ Q'.adj a b)) {X : Set V} :
    Q'.Controls S X → Q.Controls S X := by
  intro h u hu hX
  rw [(oz2_comp_att_same hv hadj u).2]
  rw [(oz2_comp_att_same hv hadj u).1] at hX
  exact h u (by rw [hv]; exact hu) hX

 

 
def oz2Seg (g : ℕ → V) : ℕ → ℕ → List V
  | a, 0 => [g a]
  | a, n + 1 => g a :: oz2Seg g (a + 1) n

lemma oz2Seg_mem (g : ℕ → V) (a n : ℕ) (w : V) :
    w ∈ oz2Seg g a n ↔ ∃ r, a ≤ r ∧ r ≤ a + n ∧ g r = w := by
  induction n generalizing a with
  | zero =>
    simp only [oz2Seg, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨a, le_rfl, by omega, rfl⟩
    · rintro ⟨r, h1, h2, rfl⟩; rw [show r = a by omega]
  | succ n ih =>
    simp only [oz2Seg, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨r, h1, h2, rfl⟩)
      · exact ⟨a, le_rfl, by omega, rfl⟩
      · exact ⟨r, by omega, by omega, rfl⟩
    · rintro ⟨r, h1, h2, rfl⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · left; rw [h]
      · right; exact ⟨r, by omega, by omega, rfl⟩

lemma oz2Seg_head (g : ℕ → V) (a n : ℕ) : (oz2Seg g a n).head? = some (g a) := by
  cases n <;> rfl

lemma oz2Seg_isPathFT {Q : PGraph V} (g : ℕ → V) (a n : ℕ)
    (hadj : ∀ r, a ≤ r → r < a + n → Q.adj (g r) (g (r + 1)))
    (hinj : ∀ s t, a ≤ s → s ≤ a + n → a ≤ t → t ≤ a + n → g s = g t → s = t)
    (hmem : g a ∈ Q.verts) :
    Q.IsPathFT (oz2Seg g a n) (g a) (g (a + n)) := by
  induction n generalizing a with
  | zero => exact isPathFT_singleton hmem
  | succ n ih =>
    have h1 : Q.adj (g a) (g (a + 1)) := hadj a le_rfl (by omega)
    have ih' := ih (a + 1) (fun r h1 h2 => hadj r (by omega) (by omega))
      (fun s t h1 h2 h3 h4 e => hinj s t (by omega) (by omega) (by omega) (by omega) e)
      (Q.adj_mem' h1)
    have hnot : g a ∉ oz2Seg g (a + 1) n := by
      rw [oz2Seg_mem]
      rintro ⟨r, h1, h2, e⟩
      have := hinj r a (by omega) (by omega) le_rfl (by omega) e
      omega
    have := ih'.cons h1 hnot
    rw [show a + (n + 1) = a + 1 + n by omega]
    exact this

 
lemma oz2_isPathFT_mono {Q Q' : PGraph V} (hadj : ∀ u v, Q.adj u v → Q'.adj u v)
    (hv : Q.verts ⊆ Q'.verts) {l : List V} {x y : V} (h : Q.IsPathFT l x y) :
    Q'.IsPathFT l x y :=
  ⟨⟨h.1.1, h.1.2.1.imp (fun _ _ hab => hadj _ _ hab), h.1.2.2.1, fun z hz => hv (h.1.2.2.2 z hz)⟩,
    h.2.1, h.2.2⟩

lemma oz2_isChain_of {R S : V → V → Prop} {l : List V} (hl : l.IsChain R)
    (h : ∀ a b, a ∈ l → b ∈ l → R a b → S a b) : l.IsChain S := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => exact List.isChain_singleton x
    | cons y t' =>
      rw [List.isChain_cons_cons] at hl ⊢
      exact ⟨h x y (by simp) (by simp) hl.1, ih hl.2 (fun a b ha hb =>
        h a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))⟩

 
lemma oz2_second {z e : V} {L : List V} (hnd : (z :: L).Nodup) (h : UsesEdge (z :: L) z e) :
    L.head? = some e := by
  have hzL : z ∉ L := (List.nodup_cons.1 hnd).1
  rcases h with ⟨s, t, hst⟩ | ⟨s, t, hst⟩
  · cases s with
    | nil =>
      have : z :: e :: t = z :: L := by simpa using hst
      rw [← (List.cons.inj this).2]; rfl
    | cons c s =>
      have : c :: (s ++ z :: e :: t) = z :: L := by simpa using hst
      have hL := (List.cons.inj this).2
      exact absurd (by rw [← hL]; simp) hzL
  · cases s with
    | nil =>
      have : e :: z :: t = z :: L := by simpa using hst
      have hL := (List.cons.inj this).2
      exact absurd (by rw [← hL]; simp) hzL
    | cons c s =>
      have : c :: (s ++ e :: z :: t) = z :: L := by simpa using hst
      have hL := (List.cons.inj this).2
      exact absurd (by rw [← hL]; simp) hzL

 

variable {P}

lemma oz2_period {u0 v0 : V} (h0 : P.adj u0 v0) : ∃ p, 0 < p ∧
    (∀ n, P.dartSeq u0 v0 (n + p) = P.dartSeq u0 v0 n) ∧
    ∀ r₁ r₂, r₁ < r₂ → r₂ < r₁ + p → P.dartSeq u0 v0 r₁ ≠ P.dartSeq u0 v0 r₂ := by
  have hex := P.exists_period h0
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun n => ?_, fun r₁ r₂ h12 h2 e => ?_⟩
  · rw [Nat.add_comm, P.dartSeq_add, (Nat.find_spec hex).2]
  · have := P.dartSeq_cancel h0 h12.le e
    exact Nat.find_min hex (show r₂ - r₁ < Nat.find hex by omega) ⟨by omega, this⟩

lemma oz2_faceSeq_mul {u0 v0 : V} {p : ℕ} (hper : ∀ n, P.dartSeq u0 v0 (n + p) = P.dartSeq u0 v0 n)
    (n q : ℕ) : P.faceSeq u0 v0 (n + q * p) = P.faceSeq u0 v0 n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (congrArg Prod.fst (hper (n + q * p))).trans ih

 
lemma oz2_first_occ {u0 v0 : V} {p : ℕ} (hp0 : 0 < p)
    (hper : ∀ n, P.dartSeq u0 v0 (n + p) = P.dartSeq u0 v0 n) (i : ℕ) {Z : V → Prop}
    (hZ : ∃ n, Z (P.faceSeq u0 v0 n)) :
    ∃ s, i ≤ s ∧ s < i + p ∧ Z (P.faceSeq u0 v0 s) ∧
      ∀ r, i ≤ r → r < s → ¬ Z (P.faceSeq u0 v0 r) := by
  obtain ⟨n, hn⟩ := hZ
  have hex : ∃ s, i ≤ s ∧ Z (P.faceSeq u0 v0 s) :=
    ⟨n + i * p, le_trans (Nat.le_mul_of_pos_right i hp0) (Nat.le_add_left _ _),
      by rw [oz2_faceSeq_mul hper]; exact hn⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2,
    fun r h1 h2 hr => Nat.find_min hex h2 ⟨h1, hr⟩⟩
  by_contra hlt
  have hge : i ≤ Nat.find hex - p := by omega
  have e : P.faceSeq u0 v0 (Nat.find hex - p) = P.faceSeq u0 v0 (Nat.find hex) := by
    have := congrArg Prod.fst (hper (Nat.find hex - p))
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this.symm
  exact Nat.find_min hex (show Nat.find hex - p < Nat.find hex by omega)
    ⟨hge, by rw [e]; exact (Nat.find_spec hex).2⟩

variable (P)

 

 

theorem oz2_insert_seg {u0 v0 : V} (h0 : P.adj u0 v0) {i t : ℕ} (hit : i < t)
    (hne : P.faceSeq u0 v0 i ≠ P.faceSeq u0 v0 t)
    (hdinj : ∀ r₁ r₂, i ≤ r₁ → r₁ < t → i ≤ r₂ → r₂ < t →
      P.dartSeq u0 v0 r₁ = P.dartSeq u0 v0 r₂ → r₁ = r₂)
    (hnot : ∀ r, i ≤ r → r < t →
      ¬ ((P.faceSeq u0 v0 r = P.faceSeq u0 v0 t ∧ P.faceSeq u0 v0 (r + 1) = P.faceSeq u0 v0 i) ∨
        (P.faceSeq u0 v0 r = P.faceSeq u0 v0 i ∧ P.faceSeq u0 v0 (r + 1) = P.faceSeq u0 v0 t))) :
    ∃ G : PGraph V, G.verts = P.verts ∧
      (∀ u v, G.adj u v ↔ P.adj u v ∨ (u = P.faceSeq u0 v0 t ∧ v = P.faceSeq u0 v0 i) ∨
        (u = P.faceSeq u0 v0 i ∧ v = P.faceSeq u0 v0 t)) ∧
      ∀ r, r < t - i → G.dartSeq (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 i) (r + 1) =
        P.dartSeq u0 v0 (i + r) := by
  set f := P.faceSeq u0 v0 with hf
  set a := f t with ha_def
  set b := f i with hb_def
  set P' := P.deleteEdge a b with hP'
  have hP'adj : ∀ u v, P'.adj u v ↔ P.adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) :=
    fun _ _ => Iff.rfl
  have hP'rot : P'.rot = P.subRot (fun u v => P.adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) :=
    rfl
  have hF1 : ∀ r, i ≤ r → r < t → P'.adj (f r) (f (r + 1)) := by
    intro r h1 h2
    rw [hP'adj]
    exact ⟨P.adj_faceSeq h0 r, hnot r h1 h2⟩
  have hF2 : ∀ r, i ≤ r → r + 2 ≤ t → P'.rot (f (r + 1)) (f r) = f (r + 2) := by
    intro r h1 h2
    rw [hP'rot, oz2_subRot_eq_rot]
    · exact P.rot_faceSeq u0 v0 r
    · rw [P.rot_faceSeq u0 v0 r]; exact hF1 (r + 1) (by omega) (by omega)
  have hF3 : ∀ n, i + n < t → P'.dartSeq (f i) (f (i + 1)) n = P.dartSeq u0 v0 (i + n) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [P'.dartSeq_succ, ih (by omega)]
      show (f (i + n + 1), P'.rot (f (i + n + 1)) (f (i + n))) =
        (f (i + (n + 1)), f (i + (n + 1) + 1))
      rw [hF2 (i + n) (by omega) (by omega)]
      rfl
  set a' := f (t - 1) with ha'
  have hP'aa' : P'.adj a a' := by
    have := hF1 (t - 1) (by omega) (by omega)
    rw [show t - 1 + 1 = t by omega] at this
    exact P'.adj_symm this
  have hP'bi : P'.adj b (f (i + 1)) := hF1 i le_rfl hit
  set b' := P'.rotInv b (f (i + 1)) with hb'
  have hP'bb' : P'.adj b b' := P'.rotInv_adj hP'bi
  have hrotb : P'.rot b b' = f (i + 1) := P'.rot_rotInv hP'bi
  have hnadj : ¬ P'.adj a b := fun h => ((hP'adj a b).1 h).2 (Or.inl ⟨rfl, rfl⟩)
  have hab : a ≠ b := fun e => hne e.symm
  have hab' : a ≠ b' := by
    intro e; rw [← e] at hP'bb'; exact hnadj (P'.adj_symm hP'bb')
  have hface : P'.DartOnFace a' a b' b := by
    have h1 : P'.DartOnFace b' b a' a := by
      refine ⟨1 + (t - 1 - i), ?_⟩
      rw [P'.dartSeq_add]
      show P'.dartSeq b (P'.rot b b') (t - 1 - i) = (a', a)
      rw [hrotb, hF3 (t - 1 - i) (by omega)]
      show (f (i + (t - 1 - i)), f (i + (t - 1 - i) + 1)) = (f (t - 1), f t)
      rw [show i + (t - 1 - i) = t - 1 by omega, show t - 1 + 1 = t by omega]
    exact P'.dartOnFace_symm (P'.adj_symm hP'bb') h1
  refine ⟨P'.oz2Ins a b a' b' hab hnadj hP'aa' hP'bb' hface, rfl, ?_, ?_⟩
  · intro u v
    show P'.insAdj a b u v ↔ _
    unfold insAdj
    rw [hP'adj]
    constructor
    · rintro (⟨h, -⟩ | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro h
      by_cases hE : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · rcases hE with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
      · rcases h with h | h | h
        · exact Or.inl ⟨h, hE⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
  · intro r hr
    induction r with
    | zero =>
      show (b, P'.insRot a b a' b' b a) = P.dartSeq u0 v0 (i + 0)
      rw [insRot_b_a hab hab', hrotb]
      rfl
    | succ r ih =>
      rw [dartSeq_succ, ih (by omega)]
      show (f (i + r + 1), P'.insRot a b a' b' (f (i + r + 1)) (f (i + r))) =
        P.dartSeq u0 v0 (i + (r + 1))
      have hr1 : ¬ (f (i + r) = a' ∧ f (i + r + 1) = a) := by
        rintro ⟨e1, e2⟩
        have e : P.dartSeq u0 v0 (i + r) = P.dartSeq u0 v0 (t - 1) := by
          show (f (i + r), f (i + r + 1)) = (f (t - 1), f (t - 1 + 1))
          rw [e1, e2, show t - 1 + 1 = t by omega]
        have := hdinj _ _ (by omega) (by omega) (by omega) (by omega) e
        omega
      have hr2 : ¬ (f (i + r) = b' ∧ f (i + r + 1) = b) := by
        rintro ⟨e1, e2⟩
        have h3 := hF2 (i + r) (by omega) (by omega)
        rw [e1, e2, hrotb] at h3
        have e : P.dartSeq u0 v0 (i + r + 1) = P.dartSeq u0 v0 i := by
          show (f (i + r + 1), f (i + r + 1 + 1)) = (f i, f (i + 1))
          rw [e2, show i + r + 1 + 1 = i + r + 2 by omega, ← h3]
        have := hdinj _ _ (by omega) (by omega) le_rfl hit e
        omega
      rw [insRot_old hab hnadj (hF1 (i + r) (by omega) (by omega)) hr1 hr2,
        hF2 (i + r) (by omega) (by omega)]
      rfl

 

 

theorem oz2_core (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {G : PGraph V} (hv : G.verts = P.verts) {z e τ : V}
    (hadj : ∀ u v, G.adj u v ↔ P.adj u v ∨ (u = z ∧ v = e) ∨ (u = e ∧ v = z))
    {c₀ c₁ : V} (hc : G.adj c₀ c₁)
    (hze : G.DartOnFace c₀ c₁ z e ∨ G.DartOnFace c₀ c₁ e z)
    {X : Set V} (hX : ∀ w ∈ X, G.OnFace c₀ c₁ w) (hτf : G.OnFace c₀ c₁ τ) (hzτ : z ≠ τ)
    {l₀ : List V} (hl₀ : G.IsPathFT l₀ z τ) (hl₀e : UsesEdge l₀ z e) :
    ∃ L, P.IsPathFT L e τ ∧ z ∉ L ∧ P.IsTutte (insert z L.toFinset) ∧
      P.Controls (insert z L.toFinset) X := by
  have hzf : G.OnFace c₀ c₁ z := by
    rcases hze with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, congrArg Prod.fst hn⟩
    · exact ⟨n + 1, congrArg Prod.snd hn⟩
  have hτ : τ ∈ G.verts := hl₀.last_mem_verts
  have hab : ∃ a b, G.DartOnFace c₀ c₁ a b ∧ UsesEdge l₀ a b ∧
      ∀ l : List V, UsesEdge l a b → UsesEdge l z e := by
    rcases hze with h | h
    · exact ⟨z, e, h, hl₀e, fun _ h => h⟩
    · exact ⟨e, z, h, hl₀e.symm, fun _ h => h.symm⟩
  obtain ⟨a, b, hdab, hlab, hconv⟩ := hab
  have hcard : G.verts.card ≤ P.verts.card := by rw [hv]
  obtain ⟨T, hT, hTab, hTt, hTc⟩ := hI G hcard hc hzf hτ hτf hzτ hdab ⟨l₀, hl₀, hlab⟩
  obtain ⟨L, rfl⟩ : ∃ L, T = z :: L := List.head?_eq_some_iff.1 hT.2.1
  have hnd := hT.1.nodup
  have hzL : z ∉ L := (List.nodup_cons.1 hnd).1
  have hLe : L.head? = some e := oz2_second hnd (hconv _ hTab)
  have hLne : L ≠ [] := by rintro rfl; simp at hLe
  have hLG : G.IsPathFT L e τ := by
    refine ⟨hT.1.subsegment (List.suffix_cons z L).isInfix hLne, hLe, ?_⟩
    have := hT.2.2
    obtain ⟨c, L', rfl⟩ := List.exists_cons_of_ne_nil hLne
    rw [List.getLast?_cons_cons] at this
    exact this
  have hLP : P.IsPathFT L e τ := by
    refine ⟨⟨hLG.1.1, oz2_isChain_of hLG.1.2.1 ?_, hLG.1.2.2.1,
      fun w hw => hv ▸ hLG.1.2.2.2 w hw⟩, hLG.2.1, hLG.2.2⟩
    intro u v hu hv' huv
    rcases (hadj u v).1 huv with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd (h ▸ hu) hzL
    · exact absurd (h ▸ hv') hzL
  rw [List.toFinset_cons] at hTt hTc
  have hadjS : ∀ u v, u ∉ insert z L.toFinset → (P.adj u v ↔ G.adj u v) := by
    intro u v hu
    rw [hadj]
    have huz : u ≠ z := fun h => hu (h ▸ Finset.mem_insert_self _ _)
    have hue : u ≠ e := fun h =>
      hu (Finset.mem_insert_of_mem (List.mem_toFinset.2 (h ▸ hLG.first_mem)))
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h huz
      · exact absurd h hue
  exact ⟨L, hLP, hzL, oz2_tutte_congr hv hadjS hTt,
    oz2_controls_congr hv hadjS (hTc.mono fun w hw => hX w hw)⟩

 
theorem oz2_IIa (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 : V} (h0 : P.adj u0 v0) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hseg : P.SegInj u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 j) ∧ P.faceSeq u0 v0 i ∉ l ∧
      P.IsTutte (insert (P.faceSeq u0 v0 i) l.toFinset) ∧
      P.Controls (insert (P.faceSeq u0 v0 i) l.toFinset) (P.faceSeg u0 v0 i j) := by
  set f := P.faceSeq u0 v0 with hf
  have hinj : ∀ s t, i ≤ s → s ≤ j → i ≤ t → t ≤ j → f s = f t → s = t := hseg
  obtain ⟨G, hGv, hGadj, hGd⟩ := P.oz2_insert_seg h0 (i := i) (t := j) (by omega)
    (fun e => by have := hinj i j le_rfl (by omega) (by omega) le_rfl e; omega)
    (fun r₁ r₂ h1 h2 h3 h4 e => hinj r₁ r₂ h1 (by omega) h3 (by omega) (congrArg Prod.fst e))
    (fun r h1 h2 => by
      rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · have := hinj r j h1 (by omega) (by omega) le_rfl e1; omega
      · have := hinj r i h1 (by omega) le_rfl (by omega) e1
        have := hinj (r + 1) j (by omega) (by omega) (by omega) le_rfl e2
        omega)
  have hGadj' : ∀ u v, G.adj u v ↔ P.adj u v ∨ (u = f i ∧ v = f j) ∨ (u = f j ∧ v = f i) :=
    fun u v => (hGadj u v).trans (by tauto)
  have hc : G.adj (f j) (f i) := (hGadj _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hX : ∀ w ∈ P.faceSeg u0 v0 i j, G.OnFace (f j) (f i) w := by
    rintro w ⟨r, h1, h2, rfl⟩
    rcases Nat.lt_or_ge r j with hr | hr
    · refine ⟨r - i + 1, ?_⟩
      show (G.dartSeq (f j) (f i) (r - i + 1)).1 = f r
      rw [hGd (r - i) (by omega), show i + (r - i) = r by omega]
      rfl
    · exact ⟨0, by rw [show r = j by omega]; rfl⟩
  have hsegP : P.IsPathFT (oz2Seg f k (j - k)) (f k) (f j) := by
    have := oz2Seg_isPathFT (Q := P) f k (j - k) (fun r _ _ => P.adj_faceSeq h0 r)
      (fun s t h1 h2 h3 h4 e => hinj s t (by omega) (by omega) (by omega) (by omega) e)
      (P.adj_mem (P.adj_faceSeq h0 k))
    rwa [show k + (j - k) = j by omega] at this
  have hrev := (oz2_isPathFT_mono (fun u v h => (hGadj u v).2 (Or.inl h))
    (by rw [hGv]) hsegP).reverse
  have hnot : f i ∉ (oz2Seg f k (j - k)).reverse := by
    rw [List.mem_reverse, oz2Seg_mem]
    rintro ⟨r, h1, h2, e⟩
    have := hinj r i (by omega) (by omega) le_rfl (by omega) e
    omega
  have hl₀ := hrev.cons ((hGadj _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))) hnot
  have hl₀e : UsesEdge (f i :: (oz2Seg f k (j - k)).reverse) (f i) (f j) :=
    usesEdge_append_of_getLast_head (l₁ := [f i]) rfl hrev.2.1
  have hzτ : f i ≠ f k := fun e => by
    have := hinj i k le_rfl (by omega) (by omega) (by omega) e; omega
  obtain ⟨L, hL, hzL, hLt, hLc⟩ := P.oz2_core hI hGv hGadj' hc (Or.inr ⟨0, rfl⟩) hX
    (hX _ ⟨k, hik.le, hkj.le, rfl⟩) hzτ hl₀ hl₀e
  refine ⟨L.reverse, hL.reverse, by simpa using hzL, ?_, ?_⟩
  · rwa [List.toFinset_reverse]
  · rwa [List.toFinset_reverse]

 

variable {P}

 

theorem oz2_noCross {u0 v0 : V} (h0 : P.adj u0 v0) {a b k o : ℕ} (hak : a < k) (hkb : k < b)
    (hseg : P.SegInj u0 v0 a b)
    (hso : ∀ t, a ≤ t → t ≤ b → P.faceSeq u0 v0 t ≠ P.faceSeq u0 v0 o)
    {p q : List V} (hp : P.IsPathFT p (P.faceSeq u0 v0 o) (P.faceSeq u0 v0 k))
    (hq : P.IsPathFT q (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 b)) : ∃ z, z ∈ p ∧ z ∈ q := by
  classical
  by_contra hdisj
  push_neg at hdisj
  set c := P.faceSeq u0 v0 with hcdef
  have hinj : ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b → c x = c y → x = y := hseg
  have hcadj : ∀ m, P.adj (c m) (c (m + 1)) := P.adj_faceSeq h0
  obtain ⟨Wq, hWq, hWqs⟩ := P.exists_walk_of_isPathFT hq
  obtain ⟨Wp, -, hWps⟩ := P.exists_walk_of_isPathFT hp
  have hjl : a + (b - a) = b := by omega
  let WA : P.toSG.Walk (c a) (c b) := (P.seqWalk c hcadj a (b - a)).copy rfl (congrArg c hjl)
  have hWA : WA.IsPath := by
    simp only [WA, SimpleGraph.Walk.isPath_copy]
    exact P.isPath_seqWalk c hcadj a (b - a) (fun x y hx hy e => by
      have := hinj (a + x) (a + y) (by omega) (by omega) (by omega) (by omega) e; omega)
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
  let E : V → V → Prop := fun x y => ¬ (s(x, y) ∈ Wq.edges ↔ s(x, y) ∈ WA.edges)
  obtain ⟨s, hface, hflip⟩ := P.jordan E
    (fun {x y} h => by simp only [E] at h ⊢; rwa [Sym2.eq_swap (a := y)])
    (fun {x y} h => by
      simp only [E] at h
      by_cases hA : s(x, y) ∈ Wq.edges
      · exact Wq.adj_of_mem_edges hA
      · exact WA.adj_of_mem_edges (by tauto))
    (fun v => by convert P.even_xor Wq WA hWq.isTrail hWA.isTrail v)
  set σ := s u0 v0 with hσdef
  have hσ : ∀ m, s (c m) (c (m + 1)) = σ := fun m => side_dartSeq hface h0 m
  have hfree : ∀ x, x ∉ q → x ∉ WA.support → ∀ y, ¬ E x y := by
    intro x hxq hxA y hE
    simp only [E] at hE
    by_cases hA : s(x, y) ∈ Wq.edges
    · exact hxq (hWqs ▸ Wq.fst_mem_support_of_mem_edges hA)
    · exact hxA (WA.fst_mem_support_of_mem_edges (show s(x, y) ∈ WA.edges by tauto))
  have hcjq : c a ∈ q := hWqs ▸ Wq.start_mem_support
  have hclq : c b ∈ q := hWqs ▸ Wq.end_mem_support
  have hmid : ∀ t, a < t → t < b → c t ∉ q → ∀ y,
      (E (c t) y ↔ y = c (t - 1) ∨ y = c (t + 1)) := by
    intro t h1 h2 hq' y
    have hnq : s(c t, y) ∉ Wq.edges := fun hm => hq' (hWqs ▸ Wq.fst_mem_support_of_mem_edges hm)
    simp only [E, hnq, false_iff, not_not, edgeA]
    constructor
    · rintro ⟨m, hm1, hm2, hm⟩
      rcases Sym2.eq_iff.1 hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have := hinj t m (by omega) (by omega) (by omega) (by omega) e1
        subst this; exact Or.inr e2
      · have := hinj t (m + 1) (by omega) (by omega) (by omega) (by omega) e1
        subst this; exact Or.inl (by rw [e2]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨t - 1, by omega, by omega, by
          rw [show t - 1 + 1 = t by omega, Sym2.eq_swap]⟩
      · exact ⟨t, by omega, by omega, rfl⟩
  have claim : ∀ (L : List V) (x : V), (x :: L).IsChain P.adj → (∀ z ∈ x :: L, z ∉ q) →
      x ∉ WA.support → (∀ y, P.adj x y → s x y = σ) →
      (∃ z ∈ x :: L, ∃ t, a < t ∧ t < b ∧ z = c t) → False := by
    intro L
    induction L with
    | nil =>
      intro x _ _ hxA _ hz
      obtain ⟨z, hz, t, h1, h2, rfl⟩ := hz
      rw [List.mem_singleton] at hz
      subst hz
      exact hxA ((memA _).2 ⟨t, by omega, by omega, rfl⟩)
    | cons y L ih =>
      intro x hch hnq hxA hxs hz
      have hxy : P.adj x y := (List.isChain_cons_cons.1 hch).1
      have hyx : s y x = σ := by
        rw [side_symm_of_not hflip hxy (hfree x (hnq x (by simp)) hxA y)]; exact hxs y hxy
      have hyq : y ∉ q := hnq y (by simp)
      by_cases hyo : ∃ t, a < t ∧ t < b ∧ y = c t
      · obtain ⟨t, h1, h2, rfl⟩ := hyo
        have ht1 : P.adj (c t) (c (t - 1)) := by
          have := hcadj (t - 1); rw [show t - 1 + 1 = t by omega] at this; exact P.adj_symm this
        have hrot : P.rot (c t) (c (t - 1)) = c (t + 1) := by
          have := P.rot_faceSeq u0 v0 (t - 1)
          rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] at this
          exact this
        have hxne : x ≠ c (t + 1) := by
          rintro rfl; exact hxA ((memA _).2 ⟨t + 1, by omega, by omega, rfl⟩)
        have := side_two hface hflip ht1 (P.adj_symm hxy)
          (fun w _ => hmid t h1 h2 hyq w) hrot hxne
        rw [hyx, hσ t] at this
        cases σ <;> simp at this
      · have hyA : y ∉ WA.support := by
          intro hyA
          obtain ⟨t, h1, h2, rfl⟩ := (memA _).1 hyA
          rcases Nat.lt_or_ge a t with h1' | h1'
          · rcases Nat.lt_or_ge t b with h2' | h2'
            · exact hyo ⟨t, h1', h2', rfl⟩
            · exact hyq (by rw [show t = b by omega]; exact hclq)
          · exact hyq (by rw [show t = a by omega]; exact hcjq)
        refine ih y (List.isChain_cons_cons.1 hch).2 (fun z hz => hnq z (by simp [hz])) hyA
          (fun z hz => by
            rw [side_const hface hflip (P.adj_symm hxy) hz (fun w _ => hfree y hyq hyA w)]
            exact hyx) ?_
        obtain ⟨z, hz, hzo⟩ := hz
        rcases List.mem_cons.1 hz with rfl | hz
        · obtain ⟨t, h1, h2, rfl⟩ := hzo
          exact absurd ((memA _).2 ⟨t, by omega, by omega, rfl⟩) hxA
        · exact ⟨z, hz, hzo⟩
  obtain ⟨⟨hne, hch, -, -⟩, hh, -⟩ := hp
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hh
  have hxq : ∀ z ∈ x :: L, z ∉ q := fun z hz hzq => hdisj z hz hzq
  have hxA : x ∉ WA.support := by
    intro hm
    obtain ⟨t, h1, h2, e⟩ := (memA _).1 hm
    rw [hh] at e
    exact hso t h1 h2 e.symm
  have hxs : ∀ y, P.adj x y → s x y = σ := by
    intro y hy
    rw [hh] at hy ⊢
    rw [side_const hface hflip (hcadj o) hy
      (fun w _ => hfree _ (hh ▸ hxq _ (by simp)) (hh ▸ hxA) w)]
    exact hσ o
  refine claim L x hch hxq hxA hxs ⟨c k, ?_, k, hak, hkb, rfl⟩
  rw [← hWps]; exact Wp.end_mem_support

 
lemma oz2_merged_around (D : P.SubData) {u0 v0 w z : V} (h0 : P.adj u0 v0)
    (hw : P.Merged D u0 v0 w z) (hz : ∀ m, ¬ D.K z m) {n : V} (hn : P.adj z n) :
    P.Merged D u0 v0 z n := by
  have hwz := P.merged_adj D h0 hw
  have key : ∀ m, P.Merged D u0 v0 z ((P.rot z)^[m] (P.rot z w)) := by
    intro m
    induction m with
    | zero => exact Merged.step hw
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Merged.step (Merged.cross ih (hz _))
  obtain ⟨m, hm⟩ := P.rot_orbit (P.rot_adj (P.adj_symm hwz)) hn
  rw [← hm]; exact key m

lemma oz2_merged_of_dartOnFace (D : P.SubData) {u0 v0 a b : V} (h : P.DartOnFace u0 v0 a b) :
    P.Merged D u0 v0 a b := by
  obtain ⟨n, hn⟩ := h
  have := P.merged_dartSeq D u0 v0 n
  rw [hn] at this; exact this

 
lemma oz2_reach_on_path {l : List V} {x y w : V} (h : P.IsPathFT l x y) (hw : w ∈ l)
    {A : Set V} (hA : ∀ z ∈ l, z ∈ A) : P.ReachIn A x w := by
  obtain ⟨l₁, l₂, rfl, h1, -⟩ := h.exists_split hw
  exact h1.reachIn (fun z hz => hA z (by
    rcases List.mem_append.1 hz with hz | hz
    · exact List.mem_append_left _ hz
    · rw [List.mem_singleton.1 hz]; simp))

variable (P)

 

lemma oz2_plus {u0 v0 : V} (h0 : P.adj u0 v0) {p : ℕ}
    (hpinj : ∀ r₁ r₂, r₁ < r₂ → r₂ < r₁ + p → P.dartSeq u0 v0 r₁ ≠ P.dartSeq u0 v0 r₂)
    {i t : ℕ} (hit : i < t) (htp : t < i + p) (hne : P.faceSeq u0 v0 i ≠ P.faceSeq u0 v0 t)
    (hmin : ∀ r, i ≤ r → r < t → P.faceSeq u0 v0 r ≠ P.faceSeq u0 v0 t) :
    ∃ G : PGraph V, ∃ c₀ c₁ : V, G.verts = P.verts ∧
      (∀ u v, G.adj u v ↔ P.adj u v ∨ (u = P.faceSeq u0 v0 t ∧ v = P.faceSeq u0 v0 i) ∨
        (u = P.faceSeq u0 v0 i ∧ v = P.faceSeq u0 v0 t)) ∧ G.adj c₀ c₁ ∧
      (G.DartOnFace c₀ c₁ (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 i) ∨
        G.DartOnFace c₀ c₁ (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 t)) ∧
      ∀ r, i ≤ r → r < t → G.DartOnFace c₀ c₁ (P.faceSeq u0 v0 r) (P.faceSeq u0 v0 (r + 1)) := by
  set f := P.faceSeq u0 v0 with hf
  by_cases hlast : f (t - 1) = f i
  · have hit' : P.adj (f i) (f t) := by
      have := P.adj_faceSeq h0 (t - 1)
      rw [show t - 1 + 1 = t by omega] at this
      rw [← hlast]; exact this
    refine ⟨P, u0, v0, rfl, fun u v => ⟨Or.inl, ?_⟩, h0, Or.inr ⟨t - 1, ?_⟩,
      fun r _ _ => ⟨r, rfl⟩⟩
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact P.adj_symm hit'
      · exact hit'
    · show (f (t - 1), f (t - 1 + 1)) = (f i, f t)
      rw [hlast, show t - 1 + 1 = t by omega]
  · obtain ⟨G, hGv, hGadj, hGd⟩ := P.oz2_insert_seg h0 (i := i) (t := t) hit hne
      (fun r₁ r₂ h1 h2 h3 h4 e => by
        by_contra hne'
        rcases Nat.lt_or_gt_of_ne hne' with h | h
        · exact hpinj r₁ r₂ h (by omega) e
        · exact hpinj r₂ r₁ h (by omega) e.symm)
      (fun r h1 h2 => by
        rintro (⟨e1, -⟩ | ⟨e1, e2⟩)
        · exact hmin r h1 h2 e1
        · rcases Nat.lt_or_ge (r + 1) t with h3 | h3
          · exact hmin (r + 1) (by omega) h3 e2
          · exact hlast (by rw [show t - 1 = r by omega]; exact e1))
    refine ⟨G, f t, f i, hGv, hGadj, (hGadj _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      Or.inl ⟨0, rfl⟩, fun r h1 h2 => ⟨r - i + 1, ?_⟩⟩
    rw [hGd (r - i) (by omega), show i + (r - i) = r by omega]
    rfl

 
theorem oz2_IIb_eq (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 z : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz : P.OnFace u0 v0 z) (hzQ : z ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z ∉ l ∧
      P.IsTutte (insert z l.toFinset) ∧
      P.Controls (insert z l.toFinset) (P.faceSeg u0 v0 i j) := by
  set f := P.faceSeq u0 v0 with hf
  have hinj : ∀ s t, i ≤ s → s ≤ j → i ≤ t → t ≤ j → f s = f t → s = t := hseg
  obtain ⟨p, hp0, hper, hpinj⟩ := oz2_period h0
  obtain ⟨t, hit, htp, hzt, hmin⟩ := oz2_first_occ hp0 hper i (Z := fun w => w = z) hz
  have hzt' : f t = z := hzt
  have hjt : j < t := by
    by_contra h; exact hzQ ⟨t, hit, by omega, hzt'⟩
  have hzi : f i ≠ z := fun e => hzQ ⟨i, le_rfl, hij.le, e⟩
  obtain ⟨G, c₀, c₁, hGv, hGadj, hc, hze, hd⟩ := P.oz2_plus h0 hpinj (i := i) (t := t)
    (by omega) htp (fun e => hzi (e.trans hzt')) (fun r h1 h2 e => hmin r h1 h2 (e.trans hzt'))
  rw [← hf] at hGadj hze hd
  rw [hzt'] at hGadj hze
  have hsegP : P.IsPathFT (oz2Seg f i (j - i)) (f i) (f j) := by
    have := oz2Seg_isPathFT (Q := P) f i (j - i) (fun r _ _ => P.adj_faceSeq h0 r)
      (fun s t h1 h2 h3 h4 e => hinj s t (by omega) (by omega) (by omega) (by omega) e)
      (P.adj_mem (P.adj_faceSeq h0 i))
    rwa [show i + (j - i) = j by omega] at this
  have hsegG := oz2_isPathFT_mono (fun u v h => (hGadj u v).2 (Or.inl h)) (by rw [hGv]) hsegP
  have hnot : z ∉ oz2Seg f i (j - i) := by
    rw [oz2Seg_mem]
    rintro ⟨r, h1, h2, e⟩
    exact hzQ ⟨r, h1, by omega, e⟩
  have hl₀ := hsegG.cons ((hGadj _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) hnot
  have hl₀e : UsesEdge (z :: oz2Seg f i (j - i)) z (f i) :=
    usesEdge_append_of_getLast_head (l₁ := [z]) rfl (oz2Seg_head f i (j - i))
  have hX : ∀ w ∈ P.faceSeg u0 v0 i j, G.OnFace c₀ c₁ w := by
    rintro w ⟨r, h1, h2, rfl⟩
    obtain ⟨n, hn⟩ := hd r h1 (by omega)
    exact ⟨n, congrArg Prod.fst hn⟩
  have hzj : z ≠ f j := fun e => hzQ ⟨j, hij.le, le_rfl, e.symm⟩
  exact P.oz2_core hI hGv hGadj hc hze hX (hX _ ⟨j, hij.le, le_rfl, rfl⟩) hzj hl₀ hl₀e

lemma oz2_nbr_of_reach {Q : PGraph V} {A : Set V} {x n : V} (h : Q.ReachIn A x n) (hne : x ≠ n) :
    ∃ w, Q.adj n w := by
  unfold ReachIn at h
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, -, hc⟩
  · exact absurd rfl hne
  · exact ⟨c, Q.adj_symm hc.1⟩

 

theorem oz2_IIb_core (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j o : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (ho : P.faceSeq u0 v0 o = z₂) (hne : z₁ ≠ z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j)
    {G : PGraph V} {c₀ c₁ : V} (hGv : G.verts = P.verts)
    (hGadj : ∀ u v, G.adj u v ↔ P.adj u v ∨ (u = z₁ ∧ v = P.faceSeq u0 v0 i) ∨
      (u = P.faceSeq u0 v0 i ∧ v = z₁))
    (hc : G.adj c₀ c₁)
    (hze : G.DartOnFace c₀ c₁ z₁ (P.faceSeq u0 v0 i) ∨
      G.DartOnFace c₀ c₁ (P.faceSeq u0 v0 i) z₁)
    (hQd : ∀ r, i ≤ r → r < j →
      G.DartOnFace c₀ c₁ (P.faceSeq u0 v0 r) (P.faceSeq u0 v0 (r + 1)))
    (hz₂d : ∃ w, G.DartOnFace c₀ c₁ w z₂) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) := by
  set f := P.faceSeq u0 v0 with hf
  have hinj : ∀ s t, i ≤ s → s ≤ j → i ≤ t → t ≤ j → f s = f t → s = t := hseg
  have hQz₁ : ∀ r, i ≤ r → r ≤ j → f r ≠ z₁ := fun r h1 h2 e => hz₁Q ⟨r, h1, h2, e⟩
  have hQz₂ : ∀ r, i ≤ r → r ≤ j → f r ≠ z₂ := fun r h1 h2 e => hz₂Q ⟨r, h1, h2, e⟩
  
  let D : G.SubData :=
    { W := G.verts \ {z₂}
      K := fun u v => G.adj u v ∧ u ≠ z₂ ∧ v ≠ z₂
      K_symm := fun ⟨h, hu, hv⟩ => ⟨G.adj_symm h, hv, hu⟩
      K_adj := fun h => h.1
      K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨G.adj_mem h, by simpa using hu⟩
      W_sub := Finset.sdiff_subset }
  set G' := G.restrict D with hG'
  have hG'adj : ∀ u v, G'.adj u v ↔ G.adj u v ∧ u ≠ z₂ ∧ v ≠ z₂ := fun _ _ => Iff.rfl
  have hG'v : G'.verts = P.verts \ {z₂} := by rw [← hGv]; rfl
  have hPG : ∀ u v, P.adj u v → G.adj u v := fun u v h => (hGadj u v).2 (Or.inl h)
  have hmemW : ∀ w, w ∈ P.verts → w ≠ z₂ → w ∈ D.W := fun w h1 h2 => by
    show w ∈ G.verts \ {z₂}
    rw [hGv]; simp [h1, h2]
  have hQadj : ∀ r, i ≤ r → r < j → G'.adj (f r) (f (r + 1)) := fun r h1 h2 =>
    ⟨hPG _ _ (P.adj_faceSeq h0 r), hQz₂ r h1 (by omega), hQz₂ (r + 1) (by omega) (by omega)⟩
  have hfiW : f i ∈ D.W := hmemW _ (P.adj_mem (P.adj_faceSeq h0 i)) (hQz₂ i le_rfl hij.le)
  have hQpath : ∀ r, i ≤ r → r ≤ j → G'.IsPathFT (oz2Seg f i (r - i)) (f i) (f r) := by
    intro r h1 h2
    have := oz2Seg_isPathFT (Q := G') f i (r - i) (fun m hm1 hm2 => hQadj m hm1 (by omega))
      (fun s t h1' h2' h3 h4 e => hinj s t (by omega) (by omega) (by omega) (by omega) e) hfiW
    rwa [show i + (r - i) = r by omega] at this
  have hK0 : D.K (f i) (f (i + 1)) := hQadj i le_rfl hij
  have hM0 : G.Merged D c₀ c₁ (f i) (f (i + 1)) := oz2_merged_of_dartOnFace D (hQd i le_rfl hij)
  have hGz₁ : G.adj z₁ (f i) := (hGadj _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hz₁W : z₁ ∈ D.W := Finset.mem_sdiff.2 ⟨G.adj_mem hGz₁, by simpa using hne⟩
  have hKz : G'.adj z₁ (f i) := ⟨hGz₁, hne, hQz₂ i le_rfl hij.le⟩
  
  obtain ⟨a, b, hdab, hKab, hab_conv, hreach_a, hz₁ab⟩ : ∃ a b, G.DartOnFace c₀ c₁ a b ∧
      D.K a b ∧ (∀ l : List V, UsesEdge l a b ↔ UsesEdge l z₁ (f i)) ∧
      G'.ReachIn ↑D.W (f i) a ∧ (a = z₁ ∨ b = z₁) := by
    rcases hze with h | h
    · exact ⟨z₁, f i, h, hKz, fun _ => Iff.rfl,
        G'.reachIn_of_adj (G'.adj_symm hKz) hfiW hz₁W, Or.inl rfl⟩
    · exact ⟨f i, z₁, h, G'.adj_symm hKz, fun _ => usesEdge_comm, G'.reachIn_refl _ _,
        Or.inr rfl⟩
  have hdab' : G'.DartOnFace (f i) (f (i + 1)) a b :=
    G.merged_sameFace D hc hK0 hKab hM0 (oz2_merged_of_dartOnFace D hdab) hreach_a
  have hz₁on : G'.OnFace (f i) (f (i + 1)) z₁ := by
    obtain ⟨n, hn⟩ := hdab'
    rcases hz₁ab with rfl | rfl
    · exact ⟨n, congrArg Prod.fst hn⟩
    · exact ⟨n + 1, congrArg Prod.snd hn⟩
  
  have hnot : z₁ ∉ oz2Seg f i (j - i) := by
    rw [oz2Seg_mem]; rintro ⟨r, h1, h2, e⟩; exact hQz₁ r h1 (by omega) e
  have hl₀ : G'.IsPathFT (z₁ :: oz2Seg f i (j - i)) z₁ (f j) :=
    (hQpath j hij.le le_rfl).cons hKz hnot
  have hl₀e : UsesEdge (z₁ :: oz2Seg f i (j - i)) z₁ (f i) :=
    usesEdge_append_of_getLast_head (l₁ := [z₁]) rfl (oz2Seg_head f i (j - i))
  have hcard : G'.verts.card ≤ P.verts.card := by
    rw [hG'v]; exact Finset.card_le_card Finset.sdiff_subset
  have hz₁j : z₁ ≠ f j := fun e => hQz₁ j hij.le le_rfl e.symm
  
  have hfjon : G'.OnFace (f i) (f (i + 1)) (f j) := by
    have hj1 : i ≤ j - 1 := by omega
    have hKj : D.K (f (j - 1)) (f j) := by
      have := hQadj (j - 1) hj1 (by omega); rwa [show j - 1 + 1 = j by omega] at this
    have hdj := hQd (j - 1) hj1 (by omega)
    rw [show j - 1 + 1 = j by omega] at hdj
    have hrj : G'.ReachIn ↑D.W (f i) (f (j - 1)) :=
      (hQpath (j - 1) hj1 (by omega)).reachIn (fun w hw => (hQpath (j - 1) hj1 (by omega)).1.2.2.2 w hw)
    obtain ⟨n, hn⟩ := G.merged_sameFace D hc hK0 hKj hM0 (oz2_merged_of_dartOnFace D hdj) hrj
    exact ⟨n + 1, congrArg Prod.snd hn⟩
  obtain ⟨T, hT, hTab, hTt, hTc⟩ := hI G' hcard hK0 hz₁on hl₀.last_mem_verts hfjon hz₁j hdab'
    ⟨_, hl₀, (hab_conv _).2 hl₀e⟩
  obtain ⟨L, rfl⟩ : ∃ L, T = z₁ :: L := List.head?_eq_some_iff.1 hT.2.1
  have hnd := hT.1.nodup
  have hz₁L : z₁ ∉ L := (List.nodup_cons.1 hnd).1
  have hLe : L.head? = some (f i) := oz2_second hnd ((hab_conv _).1 hTab)
  have hLne : L ≠ [] := by rintro rfl; simp at hLe
  have hLG : G'.IsPathFT L (f i) (f j) := by
    refine ⟨hT.1.subsegment (List.suffix_cons z₁ L).isInfix hLne, hLe, ?_⟩
    have := hT.2.2
    obtain ⟨c, L', rfl⟩ := List.exists_cons_of_ne_nil hLne
    rw [List.getLast?_cons_cons] at this
    exact this
  have hz₂L : z₂ ∉ L := fun h => by
    have := hLG.mem_verts h
    rw [hG'v] at this
    exact (Finset.mem_sdiff.1 this).2 (Finset.mem_singleton_self _)
  have hLP : P.IsPathFT L (f i) (f j) := by
    refine ⟨⟨hLG.1.1, oz2_isChain_of hLG.1.2.1 ?_, hLG.1.2.2.1, fun w hw => ?_⟩, hLG.2.1, hLG.2.2⟩
    · intro u v hu hv huv
      rcases (hGadj u v).1 huv.1 with h | ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd (h ▸ hu) hz₁L
      · exact absurd (h ▸ hv) hz₁L
    · have := hLG.1.2.2.2 w hw
      rw [hG'v] at this
      exact (Finset.mem_sdiff.1 this).1
  
  have hSeq : L.toFinset ∪ {z₁, z₂} = (z₁ :: L).toFinset ∪ {z₂} := by
    ext w
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset]
    tauto
  refine ⟨L, hLP, hz₁L, hz₂L, ?_⟩
  rw [hSeq]
  set S' := (z₁ :: L).toFinset with hS'
  have hfiS : f i ∈ S' := by
    rw [hS', List.toFinset_cons]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hLG.first_mem)
  have hfjS : f j ∈ S' := by
    rw [hS', List.toFinset_cons]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hLG.last_mem)
  have hLS : ∀ w ∈ L, w ∈ S' := fun w hw => by
    rw [hS', List.toFinset_cons]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hw)
  have hadjC : ∀ a b, a ∉ S' ∪ {z₂} → b ∉ ({z₂} : Finset V) → (P.adj a b ↔ G'.adj a b) := by
    intro a b ha hb
    have haz₁ : a ≠ z₁ := fun e => ha (Finset.mem_union_left _ (by
      rw [hS', List.toFinset_cons, e]; exact Finset.mem_insert_self _ _))
    have hafi : a ≠ f i := fun e => ha (Finset.mem_union_left _ (by rw [e]; exact hfiS))
    have haz₂ : a ≠ z₂ := fun e => ha (Finset.mem_union_right _ (by
      rw [e]; exact Finset.mem_singleton_self _))
    have hbz₂ : b ≠ z₂ := fun e => hb (by rw [e]; exact Finset.mem_singleton_self _)
    rw [hG'adj, hGadj]
    constructor
    · intro h; exact ⟨Or.inl h, haz₂, hbz₂⟩
    · rintro ⟨h | ⟨e, -⟩ | ⟨e, -⟩, -, -⟩
      · exact h
      · exact absurd e haz₁
      · exact absurd e hafi
  have hreachT : ∀ w ∈ z₁ :: L, G'.ReachIn ↑D.W (f i) w := by
    intro w hw
    have h1 := oz2_reach_on_path hT hw (A := ↑D.W) (fun z hz => hT.mem_verts hz)
    have h2 := oz2_reach_on_path hT (List.mem_cons_of_mem _ hLG.first_mem) (A := ↑D.W)
      (fun z hz => hT.mem_verts hz)
    exact G'.reachIn_trans (G'.reachIn_symm h2) h1
  have hMz₂ : ∀ n, G.adj z₂ n → G.Merged D c₀ c₁ z₂ n := by
    obtain ⟨w₂, hw₂⟩ := hz₂d
    intro n hn
    exact oz2_merged_around D hc (oz2_merged_of_dartOnFace D hw₂) (fun m hK => hK.2.1 rfl) hn
  
  have hon : ∀ u, ∀ n ∈ G'.comp S' u, (G'.att S' u).Nonempty → P.adj n z₂ →
      G'.OnFace (f i) (f (i + 1)) n := by
    intro u n hn hatt hnz
    obtain ⟨p, hp⟩ := hatt
    obtain ⟨hpS, w', hw', hw'p⟩ := G'.mem_att.1 hp
    have hsubW : ∀ x ∈ G'.comp S' u, x ∈ D.W := fun x hx =>
      (Finset.mem_sdiff.1 (G'.comp_subset S' u hx)).1
    have h1 : G'.ReachIn ↑D.W n w' :=
      G'.reachIn_mono (fun x hx => hsubW x hx) (G'.reachIn_of_mem_comp hn hw')
    have hpW : p ∈ D.W := hT.mem_verts (List.mem_toFinset.1 hpS)
    have h2 : G'.ReachIn ↑D.W n p := G'.reachIn_trans h1
      (G'.reachIn_of_adj hw'p (hsubW w' hw') hpW)
    have h3 : G'.ReachIn ↑D.W (f i) n :=
      G'.reachIn_trans (hreachT p (List.mem_toFinset.1 hpS)) (G'.reachIn_symm h2)
    have hnS : n ∉ S' := (Finset.mem_sdiff.1 (G'.comp_subset S' u hn)).2
    have hfin : f i ≠ n := fun e => hnS (e ▸ hfiS)
    exact G.merged_onFace D hc hK0 hM0 (hMz₂ n (G.adj_symm (hPG _ _ hnz))) (hsubW n hn)
      (oz2_nbr_of_reach h3 hfin) h3
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨hcomp, hatt⟩ := oz2_comp_att hG'v hadjC u
    have huG' : u ∈ G'.verts \ S' := by
      rw [hG'v]
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hu ⊢
      tauto
    have hsub : P.att (S' ∪ {z₂}) u ⊆ insert z₂ (G'.att S' u) := by
      intro p hp
      by_cases hpz : p = z₂
      · rw [hpz]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((hatt p (by simpa using hpz)).1 hp)
    by_cases hz₂A : z₂ ∈ P.att (S' ∪ {z₂}) u
    · have h2 : (G'.att S' u).card ≤ 2 := by
        rcases Finset.eq_empty_or_nonempty (G'.att S' u) with he | hne'
        · rw [he]; simp
        · obtain ⟨-, n, hn, hnz⟩ := P.mem_att.1 hz₂A
          rw [hcomp] at hn
          exact hTc u huG' ⟨n, hn, hon u n hn hne' hnz⟩
      calc (P.att (S' ∪ {z₂}) u).card ≤ (insert z₂ (G'.att S' u)).card :=
            Finset.card_le_card hsub
        _ ≤ (G'.att S' u).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := by omega
    · have hsub' : P.att (S' ∪ {z₂}) u ⊆ G'.att S' u := by
        intro p hp
        have hpz : p ≠ z₂ := fun e => hz₂A (e ▸ hp)
        exact (hatt p (by simpa using hpz)).1 hp
      exact (Finset.card_le_card hsub').trans (hTt u huG')
  · rintro u hu ⟨w, hwc, hwX⟩
    obtain ⟨hcomp, hatt⟩ := oz2_comp_att hG'v hadjC u
    have huG' : u ∈ G'.verts \ S' := by
      rw [hG'v]
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hu ⊢
      tauto
    obtain ⟨r, hr1, hr2, rfl⟩ := hwX
    have hwS : f r ∉ S' ∪ {z₂} := (Finset.mem_sdiff.1 (P.comp_subset _ u hwc)).2
    have hri : i < r := by
      rcases Nat.lt_or_ge i r with h | h
      · exact h
      · exfalso; apply hwS; rw [show r = i by omega]; exact Finset.mem_union_left _ hfiS
    have hrj : r < j := by
      rcases Nat.lt_or_ge r j with h | h
      · exact h
      · exfalso; apply hwS; rw [show r = j by omega]; exact Finset.mem_union_left _ hfjS
    have hwcG : f r ∈ G'.comp S' u := hcomp ▸ hwc
    have hwon : G'.OnFace (f i) (f (i + 1)) (f r) := by
      have hM : G.Merged D c₀ c₁ (f (r - 1)) (f r) := by
        have := oz2_merged_of_dartOnFace D (hQd (r - 1) (by omega) (by omega))
        rwa [show r - 1 + 1 = r by omega] at this
      exact G.merged_onFace D hc hK0 hM0 hM
        (hmemW _ (P.adj_mem (P.adj_faceSeq h0 r)) (hQz₂ r hr1 hr2))
        ⟨f (r + 1), hQadj r (by omega) hrj⟩
        ((hQpath r hr1 hr2).reachIn (fun z hz => (hQpath r hr1 hr2).mem_verts hz))
    have h2 := hTc u huG' ⟨f r, hwcG, hwon⟩
    by_cases hz₂A : z₂ ∈ P.att (S' ∪ {z₂}) u
    · exfalso
      obtain ⟨-, n, hn, hnz⟩ := P.mem_att.1 hz₂A
      have hnv : n ∈ P.verts := P.mem_verts_of_mem_comp hn
      obtain ⟨pth, hpth, hpthA⟩ :=
        P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hn hwc) hnv hn
      have hnotS : ∀ z ∈ pth, z ∉ S' ∪ {z₂} := fun z hz =>
        (Finset.mem_sdiff.1 (P.comp_subset _ u (hpthA z hz))).2
      have hz₂p : z₂ ∉ pth := fun h =>
        hnotS z₂ h (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      have hp' := hpth.cons (P.adj_symm hnz) hz₂p
      obtain ⟨z, hz1, hz2⟩ := oz2_noCross (p := z₂ :: pth) h0 hri hrj hseg
        (fun t h1 h2 e => hQz₂ t h1 h2 (e.trans ho))
        (show P.IsPathFT (z₂ :: pth) (f o) (f r) by rw [ho]; exact hp') hLP
      rcases List.mem_cons.1 hz1 with rfl | hz1
      · exact hz₂L hz2
      · exact hnotS z hz1 (Finset.mem_union_left _ (hLS z hz2))
    · have hsub' : P.att (S' ∪ {z₂}) u ⊆ G'.att S' u := by
        intro p hp
        have hpz : p ≠ z₂ := fun e => hz₂A (e ▸ hp)
        exact (hatt p (by simpa using hpz)).1 hp
      exact (Finset.card_le_card hsub').trans h2

 
theorem oz2_IIb_ne (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) (hne : z₁ ≠ z₂)
    {o : ℕ} (hio : i ≤ o) (ho : P.faceSeq u0 v0 o = z₂)
    (hbefore : ∀ r, i ≤ r → r < o → P.faceSeq u0 v0 r ≠ z₁) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) := by
  set f := P.faceSeq u0 v0 with hf
  obtain ⟨p, hp0, hper, hpinj⟩ := oz2_period h0
  have hjo : j < o := by
    by_contra h; exact hz₂Q ⟨o, hio, by omega, ho⟩
  obtain ⟨t, hot, htp', hzt, hmin⟩ := oz2_first_occ hp0 hper (o + 1) (Z := fun w => w = z₁) hz₁
  obtain ⟨r₁, hir₁, hr₁p, hzr₁, -⟩ := oz2_first_occ hp0 hper i (Z := fun w => w = z₁) hz₁
  have hzt' : f t = z₁ := hzt
  have hzr₁' : f r₁ = z₁ := hzr₁
  have hor₁ : o < r₁ := by
    rcases Nat.lt_or_ge r₁ o with h | h
    · exact absurd hzr₁' (hbefore r₁ hir₁ h)
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · exfalso; apply hne; rw [← hzr₁', ← h', ho]
      · exact h'
  have htr₁ : t ≤ r₁ := by
    by_contra h
    exact hmin r₁ (by omega) (by omega) hzr₁'
  have hmin' : ∀ r, i ≤ r → r < t → f r ≠ f t := by
    intro r h1 h2 e
    rw [hzt'] at e
    rcases Nat.lt_or_ge r o with h | h
    · exact hbefore r h1 h e
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · apply hne; rw [← e, ← h', ho]
      · exact hmin r (by omega) h2 e
  obtain ⟨G, c₀, c₁, hGv, hGadj, hc, hze, hd⟩ := P.oz2_plus h0 hpinj (i := i) (t := t)
    (by omega) (by omega) (fun e => hz₁Q ⟨i, le_rfl, hij.le, e.trans hzt'⟩) hmin'
  rw [← hf] at hGadj hze hd
  rw [hzt'] at hGadj hze
  exact P.oz2_IIb_core hI h0 hij hseg ho hne hz₁Q hz₂Q hGv hGadj hc hze
    (fun r h1 h2 => hd r h1 (by omega))
    ⟨f (o - 1), by
      have := hd (o - 1) (by omega) (by omega)
      rwa [show o - 1 + 1 = o by omega, ho] at this⟩

 
theorem oz2_IIb (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁) (hz₂ : P.OnFace u0 v0 z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) := by
  by_cases hne : z₁ = z₂
  · subst hne
    obtain ⟨L, hL, hzL, ht, hc⟩ := P.oz2_IIb_eq hI h0 hij hseg hz₁ hz₁Q
    have e : L.toFinset ∪ {z₁, z₁} = insert z₁ L.toFinset := by
      ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact ⟨L, hL, hzL, hzL, e ▸ ht, e ▸ hc⟩
  · obtain ⟨p, hp0, hper, -⟩ := oz2_period h0
    obtain ⟨o, hio, -, hoZ, hmin⟩ := oz2_first_occ hp0 hper i
      (Z := fun w => w = z₁ ∨ w = z₂) (by obtain ⟨n, hn⟩ := hz₁; exact ⟨n, Or.inl hn⟩)
    rcases hoZ with h1 | h2
    · obtain ⟨l, hl, h₂, h₁, ht, hc⟩ := P.oz2_IIb_ne hI h0 hij hseg hz₂ hz₂Q hz₁Q
        (Ne.symm hne) hio h1 (fun r h1' h2' e => hmin r h1' h2' (Or.inr e))
      have e : l.toFinset ∪ {z₂, z₁} = l.toFinset ∪ {z₁, z₂} := by rw [Finset.pair_comm]
      exact ⟨l, hl, h₁, h₂, e ▸ ht, e ▸ hc⟩
    · exact P.oz2_IIb_ne hI h0 hij hseg hz₁ hz₁Q hz₂Q hne hio h2
        (fun r h1' h2' e => hmin r h1' h2' (Or.inl e))

 
theorem ozeki_IIa_of_I (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 : V} (h0 : P.adj u0 v0) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hseg : P.SegInj u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 j) ∧ P.faceSeq u0 v0 i ∉ l ∧
      P.IsTutte (insert (P.faceSeq u0 v0 i) l.toFinset) ∧
      P.Controls (insert (P.faceSeq u0 v0 i) l.toFinset) (P.faceSeg u0 v0 i j) :=
  P.oz2_IIa hI h0 hik hkj hseg

 
theorem ozeki_IIb_of_I (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁) (hz₂ : P.OnFace u0 v0 z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) :=
  P.oz2_IIb hI h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q

end PGraph

end GNW
end Source_PlanarOzekiII
