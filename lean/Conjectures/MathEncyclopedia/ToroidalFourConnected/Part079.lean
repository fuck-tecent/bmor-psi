import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part044
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part069
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part072
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part075
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part076
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.NormNum

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscL2GeoB
open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

 

lemma gb_mem_C {n : ℕ} {M : List V} {x : V} (h : x ∈ E.sepC1 n M) :
    x = E.D.ω ∨ (∃ j ≤ n, x = E.qi j) ∨ x ∈ M := by
  unfold sepC1 at h
  rcases List.mem_cons.1 h with rfl | h
  · exact Or.inl rfl
  rcases List.mem_append.1 h with h | h
  · obtain ⟨j, -, hj, rfl⟩ := E.mem_qseg.1 (List.mem_reverse.1 h)
    exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
  · exact Or.inr (Or.inr h)

lemma gb_qi_mem_C {n j : ℕ} (hj : j ≤ n) (M : List V) : E.qi j ∈ E.sepC1 n M := by
  unfold sepC1
  exact List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_reverse.2 (E.mem_qseg.2 ⟨j, Nat.zero_le _, hj, rfl⟩)))

lemma gb_ω_mem_C (n : ℕ) (M : List V) : E.D.ω ∈ E.sepC1 n M := by
  unfold sepC1
  exact List.mem_cons_self

lemma gb_prev_mem_C {n k : ℕ} (hk : k ≤ n) (M : List V) : E.prev k ∈ E.sepC1 n M := by
  rcases E.sep_prev_cases k with h | ⟨-, h⟩ <;> rw [h]
  · exact E.gb_ω_mem_C n M
  · exact E.gb_qi_mem_C (by omega) M

lemma gb_spos_prev {n : ℕ} {M : List V} (h : E.sepC1 n M ≠ []) {k : ℕ} (hk : k ≤ n) :
    PGraph.cycAt _ h (k + 1 + (E.sepC1 n M).length - 1) = E.prev k := by
  rw [sep_cycAt_back h (q := k + 1) (by omega) rfl, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [E.sep_spos_ω' h]
    simp [ExtData.prev]
  · rw [E.sep_prev_eq hk0]
    exact E.sep_spos_qi h (by omega) (by omega)

lemma gb_spos_last {n : ℕ} {M : List V} (h : E.sepC1 n M ≠ []) {y b : V}
    (hM : E.D.Γ.IsPathFT M y b) : PGraph.cycAt _ h (0 + (E.sepC1 n M).length - 1) = b := by
  apply sep_cycAt_of_getElem?
  have hpos : 0 < (E.sepC1 n M).length := List.length_pos_of_ne_nil h
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), ← List.getLast?_eq_getElem?]
  unfold sepC1
  rw [← List.cons_append, List.getLast?_append, hM.2.2]
  rfl

 
lemma gb_inArc_ω (i : Fin (m + 2)) (hi1 : (i : ℕ) ≠ m - 1) (hi2 : (i : ℕ) ≠ m) :
    E.D.Γ.InArc E.D.ω (E.D.t ⟨m, by omega⟩) (E.D.t ⟨m - 1, by omega⟩) (E.D.t i) := by
  have hm := E.hm
  have hn : 0 < m + 2 := by omega
  have hi := i.isLt
  have key : ∀ j, (E.D.Γ.rot E.D.ω)^[j] (E.D.t ⟨m, by omega⟩) = E.D.tN hn (m + j) := by
    intro j
    rw [← E.D.tN_of_lt hn (j := m) (by omega), E.D.rot_iterate_tN]
  obtain ⟨d, hd0, hdm, hdi⟩ : ∃ d, 0 < d ∧ d ≤ m ∧ (m + d) % (m + 2) = (i : ℕ) := by
    by_cases h : (i : ℕ) = m + 1
    · exact ⟨1, by omega, by omega, by rw [h]; exact Nat.mod_eq_of_lt (by omega)⟩
    · refine ⟨(i : ℕ) + 2, by omega, by omega, ?_⟩
      rw [show m + ((i : ℕ) + 2) = (i : ℕ) + (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
  refine ⟨d, hd0, ?_, ?_⟩
  · rw [key, ← E.D.tN_val hn i]
    exact E.D.tN_eq_of_mod hn (by rw [hdi, Nat.mod_eq_of_lt hi])
  · intro j' hj' he
    rw [key, ← E.D.tN_of_lt hn (j := m - 1) (by omega)] at he
    unfold PDisc.tN at he
    have h2 := congrArg Fin.val (E.D.t_inj he)
    simp only at h2
    rw [Nat.mod_eq_of_lt (show m - 1 < m + 2 by omega)] at h2
    rcases Nat.lt_or_ge j' 2 with h3 | h3
    · rw [Nat.mod_eq_of_lt (by omega)] at h2
      omega
    · rw [show m + j' = (j' - 2) + (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h2
      omega

 


theorem gb_sides {n : ℕ} (hn : n < E.Q.length) {M : List V} {y : V}
    (hM : E.D.Γ.IsPathFT M y (E.D.t ⟨m - 1, by omega⟩)) (hMQ : ∀ x ∈ M, x ∉ E.Q)
    (hMω : E.D.ω ∉ M) (hy : E.D.Γ.adj (E.qi n) y) :
    ∃ side : V → Prop,
      (∀ u v, E.D.Γ.adj u v → u ∉ E.sepC1 n M → v ∉ E.sepC1 n M → (side u ↔ side v)) ∧
      (∀ i : Fin (m + 2), (i : ℕ) ≠ m - 1 → (i : ℕ) ≠ m → E.D.t i ∉ E.sepC1 n M →
        side (E.D.t i)) ∧
      (∀ k < n, ∀ w, E.D.Γ.adj (E.qi k) w → w ∉ E.sepC1 n M → ¬ side w) ∧
      (∀ w, E.D.Γ.adj (E.qi n) w → w ∉ E.sepC1 n M → E.aIdx n w < E.aIdx n y → ¬ side w) := by
  have hm := E.hm
  have hQ := (E.sep_qseg_isPathFT (Nat.zero_le n) hn).reverse
  have hN := sep_append_adj hQ hM hy (fun x hx hxM =>
    hMQ x hxM (E.sep_qseg_mem_Q hn (List.mem_reverse.1 hx)))
  have hωN : E.D.ω ∉ (E.qseg 0 n).reverse ++ M := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact E.hQω (E.sep_qseg_mem_Q hn (List.mem_reverse.1 h))
    · exact hMω h
  have hMlen : 0 < M.length := List.length_pos_of_ne_nil hM.1.ne_nil
  have hC : E.D.Γ.IsCycle (E.sepC1 n M) := by
    refine E.sep_ωcons_isCycle hN hωN (by rw [E.qi_zero]; exact E.D.t_adj _)
      (E.D.Γ.adj_symm (E.D.t_adj _)) ?_
    rw [List.length_append, List.length_reverse, E.sep_qseg_length]
    omega
  have hne := hC.1.1
  obtain ⟨side, hs1, hs2, -, -⟩ := E.D.Γ.cycle_sides hC
  refine ⟨side, hs1, ?_, ?_, ?_⟩
  · intro i hi1 hi2 hiC
    have hω0 : PGraph.cycAt _ hne 0 = E.D.ω := E.sep_spos_ω' hne
    have h1 : PGraph.cycAt _ hne (0 + 1) = E.D.t ⟨m, by omega⟩ := by
      rw [E.sep_spos_qi hne (p := 0 + 1) (j := 0) rfl (Nat.zero_le _), E.qi_zero]
    have hL : PGraph.cycAt _ hne (0 + (E.sepC1 n M).length - 1) = E.D.t ⟨m - 1, by omega⟩ :=
      E.gb_spos_last hne hM
    have hadj : E.D.Γ.adj (PGraph.cycAt _ hne 0) (E.D.t i) := by rw [hω0]; exact E.D.t_adj i
    have h := (hs2 0 (E.D.t i) hadj hiC).1
    rw [hω0, h1, hL] at h
    exact h (E.gb_inArc_ω i hi1 hi2)
  · intro k hk w hw hwC
    have hkq : k < E.Q.length := by omega
    have hpos := E.sep_spos_qi hne (p := k + 1) (j := k) rfl (by omega)
    have hadj : E.D.Γ.adj (PGraph.cycAt _ hne (k + 1)) w := by rw [hpos]; exact hw
    have h := (hs2 (k + 1) w hadj hwC).2
    rw [hpos, E.gb_spos_prev hne (k := k) (by omega),
      E.sep_spos_qi hne (p := k + 1 + 1) (j := k + 1) rfl (by omega),
      ← E.sep_nxt_eq (by omega)] at h
    apply h
    have hprevC := E.gb_prev_mem_C (n := n) (k := k) (by omega) M
    have hnxtC : E.nxt k ∈ E.sepC1 n M := by
      rw [E.sep_nxt_eq (by omega)]; exact E.gb_qi_mem_C (by omega) M
    have hO : E.OutEdge k w :=
      ⟨hkq, hw, fun e => hwC (by rw [e]; exact hprevC), fun e => hwC (by rw [e]; exact hnxtC)⟩
    exact ExtRot.inArc_of_idx (E.adj_prev hkq) (E.adj_prev hkq) (E.adj_nxt hkq) hw
      (by show E.aIdx k (E.prev k) < E.aIdx k w; rw [E.aIdx_prev]; exact E.aIdx_pos hO)
      (E.aIdx_lt_nxt hO)
  · intro w hw hwC hlt
    have hpos := E.sep_spos_qi hne (p := n + 1) (j := n) rfl le_rfl
    have hadj : E.D.Γ.adj (PGraph.cycAt _ hne (n + 1)) w := by rw [hpos]; exact hw
    have h := (hs2 (n + 1) w hadj hwC).2
    rw [hpos, E.gb_spos_prev hne (k := n) le_rfl, E.sep_spos_w hM.2.1 hne rfl] at h
    apply h
    have hb := E.adj_prev hn
    have hprevC := E.gb_prev_mem_C (n := n) (k := n) le_rfl M
    have h0 : 0 < E.aIdx n w := by
      rcases Nat.eq_zero_or_pos (E.aIdx n w) with h0 | h0
      · exfalso
        have hs := ExtRot.idx_spec hb hw
        rw [← E.sep_aIdx_eq, h0, Function.iterate_zero, id_eq] at hs
        exact hwC (by rw [← hs]; exact hprevC)
      · exact h0
    exact ExtRot.inArc_of_idx hb hb hy hw
      (by show E.aIdx n (E.prev n) < E.aIdx n w; rw [E.aIdx_prev]; exact h0) hlt

 

theorem gb_order (hm2 : 2 ≤ m) {iz : ℕ} (hiz : iz < E.Q.length) {M : List V} {u0 : V}
    (hM : E.D.Γ.IsPathFT M u0 (E.D.t ⟨m - 1, by omega⟩)) (hMQ : ∀ x ∈ M, x ∉ E.Q)
    (hMω : E.D.ω ∉ M) (hu0 : E.D.Γ.adj (E.qi iz) u0) (hu0L : u0 ∈ E.Lset)
    {k0 ku : ℕ} {u : V} (hF : E.First k0 ku u) (hk0 : k0 ≤ iz)
    {T : Set V} (hT : ∀ x ∈ T, x ∉ M ∧ x ∈ E.Lset) (hu : u ∈ T)
    (ht0 : E.D.t ⟨0, by omega⟩ ∈ T) (hr : E.D.Γ.ReachIn T u (E.D.t ⟨0, by omega⟩)) : False := by
  obtain ⟨side, hs1, hs2, hs3, hs4⟩ := E.gb_sides hiz hM hMQ hMω hu0
  have hTC : ∀ x ∈ T, x ∉ E.sepC1 iz M := by
    intro x hx hxC
    obtain ⟨hxM, hxL⟩ := hT x hx
    rcases E.gb_mem_C hxC with h | ⟨k, hk, h⟩ | h
    · exact E.Lset_ne_ω hxL h
    · exact E.Lset_not_Q hxL (by rw [h]; exact E.qi_mem (by omega))
    · exact hxM h
  have hst : side (E.D.t ⟨0, by omega⟩) :=
    hs2 ⟨0, by omega⟩ (by show 0 ≠ m - 1; omega) (by show 0 ≠ m; omega) (hTC _ ht0)
  have hsu : ¬ side u := by
    obtain ⟨⟨hku, huL, hadj⟩, -, hfirst⟩ := hF
    have hnot := hfirst iz u0 ⟨hiz, hu0L, hu0⟩ hk0
    have huC := hTC u hu
    rcases Nat.lt_or_ge ku iz with hlt | hge
    · exact hs3 ku hlt u hadj huC
    · have e : ku = iz := by
        by_contra hne
        exact hnot (Or.inl (by omega))
      rw [e] at hadj hku
      refine hs4 u hadj huC ?_
      rcases Nat.lt_trichotomy (E.aIdx iz u) (E.aIdx iz u0) with h | h | h
      · exact h
      · exact absurd (E.aIdx_inj hiz hadj hu0 h)
          (fun e' => (hT u hu).1 (by rw [e']; exact hM.first_mem))
      · exact (hnot (Or.inr ⟨e.symm, by rw [e]; exact h⟩)).elim
  exact hsu ((sep_side_iff hs1 hr hTC).2 hst)

end ExtData

namespace PDisc

variable {V : Type*}

 

lemma gb_tail {G : PGraph V} {l : List V} {a b : V} (h : G.IsPathFT l a b) (hab : a ≠ b) :
    ∃ y M, l = a :: M ∧ G.adj a y ∧ G.IsPathFT M y b := by
  obtain ⟨M, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  cases M with
  | nil => exact absurd (by simpa using h.2.2) hab
  | cons y M' =>
    refine ⟨y, y :: M', rfl, (List.isChain_cons_cons.1 h.1.isChain).1, ?_, rfl, ?_⟩
    · simpa using h.1.drop (n := 1) (by simp)
    · have h2 := h.2.2
      rwa [List.getLast?_cons_cons] at h2

 
lemma gb_exit {G : PGraph V} {X A : Set V} {x v : V} (hx : x ∈ X) (hr : G.ReachIn A x v)
    (hv : v ∉ X) : ∃ y w, G.ReachIn (A ∩ X) x y ∧ G.adj y w ∧ y ∈ X ∧ w ∉ X := by
  have key : ∀ c, G.ReachIn A x c → (c ∈ X ∧ G.ReachIn (A ∩ X) x c) ∨
      ∃ y w, G.ReachIn (A ∩ X) x y ∧ G.adj y w ∧ y ∈ X ∧ w ∉ X := by
    intro c hc
    unfold PGraph.ReachIn at hc
    induction hc with
    | refl => exact Or.inl ⟨hx, PGraph.reachIn_refl _ _ _⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hbX, hb⟩ | h
      · by_cases hcX : c ∈ X
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hb ⟨hbc.1, ⟨hbc.2.1, hbX⟩, ⟨hbc.2.2, hcX⟩⟩⟩
        · exact Or.inr ⟨b, c, hb, hbc.1, hbX, hcX⟩
      · exact Or.inr h
  rcases key v hr with ⟨hvX, -⟩ | h
  · exact absurd hvX hv
  · exact h

section outer

variable {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}

lemma gb_induced (hO : OuterSpec D Pd E) : E.D.Γ.InducedIn D.Γ := by
  rw [hO.hΓ]
  exact D.Γ.inducedIn_restrict _ (fun u v h hu hv => ⟨h, hu, hv⟩)

lemma gb_vert (hO : OuterSpec D Pd E) {x : V} : x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts ∧ x ∉ Pd := by
  rw [hO.hΓ]
  exact Finset.mem_sdiff

 
theorem gb_avoid_Pd (hO : OuterSpec D Pd E) {l : List V} {a b : V} (hl : D.Γ.IsPathFT l a b)
    (hlω : D.ω ∉ l) (ha : a ∉ Pd) (hlQ : ∀ x ∈ l, x ∈ E.Q → x = b) : ∀ x ∈ l, x ∉ Pd := by
  intro x hx hxP
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := hl.exists_split hx
  have hxQ : x ∉ E.Q := (hO.hPd x hxP).2.2
  have hbl : b ∈ x :: l₂ := h2.last_mem
  have hnd := hl.1.nodup
  have hpre : ∀ w ∈ l₁ ++ [x], w ∉ E.Q := by
    intro w hw hwQ
    have hwl : w ∈ l₁ ++ x :: l₂ := by
      rcases List.mem_append.1 hw with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
    have hwb := hlQ w hwl hwQ
    rcases List.mem_append.1 hw with hw | hw
    · rw [hwb] at hw
      exact List.disjoint_of_nodup_append hnd hw hbl
    · rw [List.mem_singleton.1 hw] at hwQ
      exact hxQ hwQ
  have hr : D.ReachOff {z | z ∈ E.Q} x a := by
    refine D.Γ.reachIn_symm (h1.reachIn ?_)
    intro w hw
    refine ⟨h1.mem_verts hw, fun e => hlω ?_, hpre w hw⟩
    rw [← e]
    rcases List.mem_append.1 hw with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨r, -, hroot⟩ := hO.hroot x hxP
  exact ha (hroot a hr).1

lemma gb_pos_of_seg (hO : OuterSpec D Pd E) {x : V} (hx : x ∈ D.seg ⟨m, by omega⟩) :
    ∃ p, PosOf D Pd E x p := by
  rcases hO.hseg x hx with h | h
  · obtain ⟨k, hk, rfl⟩ := E.mem_Q.1 h
    exact ⟨k, hk, Or.inl rfl⟩
  · obtain ⟨r, hr, hprop⟩ := hO.hroot x h
    obtain ⟨k, hk, rfl⟩ := E.mem_Q.1 hr
    exact ⟨k, hk, Or.inr ⟨h, hprop⟩⟩

lemma gb_pos_mem (hO : OuterSpec D Pd E) {y : V} {p : ℕ} (h : PosOf D Pd E y p) :
    y ∈ D.Γ.verts ∧ y ≠ D.ω := by
  obtain ⟨hp, h | ⟨hyP, -⟩⟩ := h
  · rw [← h]
    exact ⟨(gb_induced hO).1 (E.qi_verts hp), fun e => E.qi_ne_ω hp (e.trans hO.hω.symm)⟩
  · exact ⟨(hO.hPd y hyP).1, (hO.hPd y hyP).2.1⟩

 
theorem gb_route (hO : OuterSpec D Pd E) (hfree : D.NoFree) {x : V} {p : ℕ}
    (hx : PosOf D Pd E x p) {T : Set V} (hT : ∀ y p', p ≤ p' → PosOf D Pd E y p' → y ∈ T) :
    D.Γ.ReachIn T x (E.qi (E.Q.length - 1)) := by
  have hind := gb_induced hO
  obtain ⟨hp, hx'⟩ := hx
  have hQr : D.Γ.ReachIn T (E.qi p) (E.qi (E.Q.length - 1)) :=
    hind.reachIn (E.sep_qi_reach (A := T) (a := p) (b := E.Q.length - 1) (by omega) (by omega)
      (fun j h1 h2 => hT _ j h1 ⟨by omega, Or.inl rfl⟩))
  rcases hx' with h | ⟨hxP, hprop⟩
  · rw [← h]; exact hQr
  · obtain ⟨hxv, hxω, -⟩ := hO.hPd x hxP
    obtain ⟨i, hi⟩ := hfree x hxv hxω
    obtain ⟨y, w, hry, hyw, hyP, hwP⟩ :=
      gb_exit (X := (Pd : Set V)) hxP (D.Γ.reachIn_symm hi) (hO.hPdt i)
    have hoff : ∀ y', D.Γ.ReachIn ({z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} ∩ ↑Pd) x y' →
        D.ReachOff {z | z ∈ E.Q} x y' := by
      intro y' h
      refine D.Γ.reachIn_mono ?_ h
      rintro v ⟨⟨hv, hvω, -⟩, hvP⟩
      exact ⟨hv, hvω, (hO.hPd v hvP).2.2⟩
    have hw : w = E.qi p := ((hprop y (hoff y hry)).2 w hyw).resolve_left hwP
    have hpos : ∀ y', D.Γ.ReachIn ({z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} ∩ ↑Pd) x y' →
        y' ∈ T := by
      intro y' hy'
      refine hT y' p le_rfl ⟨hp, Or.inr ⟨(hprop y' (hoff y' hy')).1, fun y'' h'' =>
        hprop y'' (D.Γ.reachIn_trans (hoff y' hy') h'')⟩⟩
    have h1 : D.Γ.ReachIn T x y := PGraph.peel_reachIn_of_forall hry hpos
    have hwT : E.qi p ∈ T := hT _ p le_rfl ⟨hp, Or.inl rfl⟩
    rw [hw] at hyw
    exact D.Γ.reachIn_trans h1
      (D.Γ.reachIn_trans (D.Γ.reachIn_of_adj hyw (hpos y hry) hwT) hQr)

 


theorem gb_reach_pos (hO : OuterSpec D Pd E) {q : ℕ} (hq : q < E.Q.length) (hq1 : 1 ≤ q)
    {A : List V} (hA : D.Γ.IsPathFT A (D.t ⟨m - 1, by omega⟩) (E.qi q)) (hAω : D.ω ∉ A)
    (hAQ : ∀ x ∈ A, x ∈ E.Q → x = E.qi q) (hAPd : ∀ x ∈ A, x ∉ Pd) {x : V}
    (hx : D.Γ.ReachIn {w | w ∈ D.Γ.verts ∧ w ≠ D.ω ∧ w ∉ A} (E.qi 0) x) {p : ℕ}
    (hp : PosOf D Pd E x p) : p ≤ q := by
  have hm := E.hm
  have hind := gb_induced hO
  have hvert : ∀ v, v ∈ E.D.Γ.verts ↔ v ∈ D.Γ.verts ∧ v ∉ Pd := fun v => gb_vert hO
  have hω : E.D.ω = D.ω := hO.hω
  have hAE : E.D.Γ.IsPathFT A (E.D.t ⟨m - 1, by omega⟩) (E.qi q) := by
    rw [hO.ht]
    exact hind.isPathFT_of hA (fun z hz => (hvert z).2 ⟨hA.mem_verts hz, hAPd z hz⟩)
  have htq : E.qi q ≠ E.D.t ⟨m - 1, by omega⟩ := by
    intro h
    exact E.hQt ⟨m - 1, by omega⟩ (by show m - 1 < m; omega) (h ▸ E.qi_mem hq)
  obtain ⟨y, M, hAr, hy, hM⟩ := gb_tail hAE.reverse htq
  have hMA : ∀ v ∈ M, v ∈ A := fun v hv =>
    List.mem_reverse.1 (by rw [hAr]; exact List.mem_cons_of_mem _ hv)
  have hqM : E.qi q ∉ M := by
    have hnd := hAE.reverse.1.nodup
    rw [hAr] at hnd
    exact (List.nodup_cons.1 hnd).1
  have hMQ : ∀ v ∈ M, v ∉ E.Q := by
    intro v hv hvQ
    have := hAQ v (hMA v hv) hvQ
    exact hqM (by rw [← this]; exact hv)
  have hMω : E.D.ω ∉ M := fun h => hAω (hω ▸ hMA _ h)
  obtain ⟨side, hs1, hs2, hs3, -⟩ := E.gb_sides hq hM hMQ hMω hy
  
  have hcC : ∀ c, c ≠ D.ω → c ∉ A → c ∈ E.sepC1 q M → ∃ k < q, c = E.qi k := by
    intro c hcω hcA hc
    rcases E.gb_mem_C hc with h | ⟨k, hk, h⟩ | h
    · exact absurd (h.trans hω) hcω
    · rcases hk.lt_or_eq with hk | hk
      · exact ⟨k, hk, h⟩
      · exact absurd (by rw [h, hk]; exact hA.last_mem) hcA
    · exact absurd (hMA c h) hcA
  have hqC : ∀ p', q < p' → p' < E.Q.length → E.qi p' ∉ E.sepC1 q M := by
    intro p' h1 h2 hmem
    rcases E.gb_mem_C hmem with h | ⟨k, hk, h⟩ | h
    · exact E.qi_ne_ω h2 h
    · have := E.qi_inj h2 (by omega) h
      omega
    · have h3 := hAQ _ (hMA _ h) (E.qi_mem h2)
      have := E.qi_inj h2 hq h3
      omega
  
  have hhigh : ∀ p', q < p' → p' < E.Q.length → side (E.qi p') := by
    intro p' h1 h2
    have hr := E.sep_qi_reach (A := {v | v ∉ E.sepC1 q M}) (a := p') (b := E.Q.length - 1)
      (by omega) (by omega) (fun j hj1 hj2 => hqC j (by omega) (by omega))
    have hlast := E.qi_last
    have hst : side (E.D.t ⟨m + 1, by omega⟩) :=
      hs2 ⟨m + 1, by omega⟩ (by show m + 1 ≠ m - 1; omega) (by show m + 1 ≠ m; omega)
        (by rw [← hlast]; exact hqC _ (by omega) (by omega))
    rw [← hlast] at hst
    exact (ExtData.sep_side_iff hs1 hr (fun v hv => hv)).2 hst
  have key : ∀ v, D.Γ.ReachIn {w | w ∈ D.Γ.verts ∧ w ≠ D.ω ∧ w ∉ A} (E.qi 0) v →
      (∃ k < q, v = E.qi k) ∨
      (v ∈ Pd ∧ ∃ k < q, ∃ y', D.ReachOff {z | z ∈ E.Q} v y' ∧ D.Γ.adj y' (E.qi k)) ∨
      (v ∈ E.D.Γ.verts ∧ v ∉ E.sepC1 q M ∧ ¬ side v) := by
    intro v hv
    unfold PGraph.ReachIn at hv
    induction hv with
    | refl => exact Or.inl ⟨0, by omega, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hadj, ⟨hbv, hbω, hbA⟩, ⟨hcv, hcω, hcA⟩⟩ := hbc
      rcases ih with ⟨k, hk, rfl⟩ | ⟨hbP, k, hk, y', hry, hya⟩ | ⟨hbE, hbC, hbs⟩
      · by_cases hcP : c ∈ Pd
        · exact Or.inr (Or.inl ⟨hcP, k, hk, c, D.Γ.reachIn_refl _ _, D.Γ.adj_symm hadj⟩)
        · have hcE : c ∈ E.D.Γ.verts := (hvert c).2 ⟨hcv, hcP⟩
          by_cases hcC' : c ∈ E.sepC1 q M
          · exact Or.inl (hcC c hcω hcA hcC')
          · refine Or.inr (Or.inr ⟨hcE, hcC', hs3 k hk c ?_ hcC'⟩)
            exact (hind.2 _ _).2 ⟨hadj, E.qi_verts (by omega), hcE⟩
      · obtain ⟨r, -, hroot⟩ := hO.hroot b hbP
        have hr : E.qi k = r := ((hroot y' hry).2 _ hya).resolve_left
          (fun h => (hO.hPd _ h).2.2 (E.qi_mem (by omega)))
        rcases (hroot b (D.Γ.reachIn_refl _ _)).2 c hadj with hcP | hcr
        · refine Or.inr (Or.inl ⟨hcP, k, hk, y', ?_, hya⟩)
          have hbQ := (hO.hPd b hbP).2.2
          have hcQ := (hO.hPd c hcP).2.2
          exact D.Γ.reachIn_trans
            (D.Γ.reachIn_of_adj (D.Γ.adj_symm hadj) ⟨hcv, hcω, hcQ⟩ ⟨hbv, hbω, hbQ⟩) hry
        · exact Or.inl ⟨k, hk, by rw [hcr, ← hr]⟩
      · by_cases hcP : c ∈ Pd
        · exfalso
          obtain ⟨r, hrQ, hroot⟩ := hO.hroot c hcP
          have hbr : b = r := ((hroot c (D.Γ.reachIn_refl _ _)).2 b (D.Γ.adj_symm hadj)).resolve_left
            (fun h => ((hvert b).1 hbE).2 h)
          obtain ⟨p', hp', hrp⟩ := E.mem_Q.1 hrQ
          have hbq : b = E.qi p' := hbr.trans hrp.symm
          have hqp : q < p' := by
            by_contra hle
            exact hbC (by rw [hbq]; exact E.gb_qi_mem_C (by omega) M)
          exact hbs (by rw [hbq]; exact hhigh p' hqp hp')
        · have hcE : c ∈ E.D.Γ.verts := (hvert c).2 ⟨hcv, hcP⟩
          by_cases hcC' : c ∈ E.sepC1 q M
          · exact Or.inl (hcC c hcω hcA hcC')
          · refine Or.inr (Or.inr ⟨hcE, hcC', fun hsc => hbs ((hs1 b c ?_ hbC hcC').2 hsc)⟩)
            exact (hind.2 _ _).2 ⟨hadj, hbE, hcE⟩
  by_contra hpq
  push Not at hpq
  obtain ⟨hplt, hp'⟩ := hp
  rcases key x hx with ⟨k, hk, rfl⟩ | ⟨hxP, k, hk, y', hry, hya⟩ | ⟨hxE, hxC, hxs⟩
  · rcases hp' with h | ⟨hxP, -⟩
    · have := E.qi_inj hplt (by omega) h
      omega
    · exact (hO.hPd _ hxP).2.2 (E.qi_mem (by omega))
  · rcases hp' with h | ⟨-, hprop⟩
    · exact (hO.hPd _ hxP).2.2 (by rw [← h]; exact E.qi_mem hplt)
    · rcases (hprop y' hry).2 _ hya with h | h
      · exact (hO.hPd _ h).2.2 (E.qi_mem (by omega))
      · have := E.qi_inj (by omega) hplt h
        omega
  · rcases hp' with h | ⟨hxP, -⟩
    · exact hxs (by rw [← h]; exact hhigh p hpq hplt)
    · exact ((hvert x).1 hxE).2 hxP

end outer

lemma gb_noFree_rot {m : ℕ} (E : ExtData V m) (k : Fin m) : (E.old.rotate k).NoFree := by
  intro x hx hxω
  obtain ⟨i, hi⟩ := E.peel_old_noFree x hx hxω
  refine ⟨(finRotate m ^ (k : ℕ)).symm i, ?_⟩
  show E.old.ReachOff ∅ (E.old.t ((finRotate m ^ (k : ℕ)) ((finRotate m ^ (k : ℕ)).symm i))) x
  rw [Equiv.apply_symm_apply]
  exact hi

 

theorem marker_transfer (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hfree : K.NoFree) (hO : OuterSpec K Pd E)
    (A : ℕ → List V) (z : V) (hA : AFam (j + 1) K A z)
    {k0 iz : ℕ} (hiz : iz < E.Q.length) (hz : E.qi iz = z) (hk0 : k0 ≤ iz)
    {ku : ℕ} {u : V} (hF : E.First k0 ku u)
    (Pd' : Finset V) (E' : ExtData V (2 * j + 2))
    (hO' : OuterSpec (E.old.rotate ⟨1, by omega⟩) Pd' E')
    (A'' : List V) (z'' : V) (hpre : A'' <+: A (j + 2))
    (hA'' : E.old.Γ.IsPathFT A'' (K.t ⟨2 * j + 2, by omega⟩) z'')
    (hz'' : z'' ∈ E.old.seg ⟨2 * j + 3, by omega⟩)
    (ht'' : ∀ x ∈ A'', x ∈ E.old.seg ⟨2 * j + 3, by omega⟩ → x = z'') :
    Marker (E.old.rotate ⟨1, by omega⟩) Pd' E' z'' u := by
  
  have hD1t : ∀ (x : ℕ) (hx : x < 2 * (j + 1) + 2) (b : ℕ) (hb : b < 2 * (j + 1) + 2 + 2),
      (x + 1) % (2 * (j + 1) + 2) = b → (E.old.rotate ⟨1, by omega⟩).t ⟨x, hx⟩ = K.t ⟨b, hb⟩ := by
    intro x hx b hb e
    show E.D.t (Fin.castLE _ ((finRotate _ ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ))
      ⟨x, hx⟩)) = K.t ⟨b, hb⟩
    rw [hO.ht]
    congr 1
    apply Fin.ext
    simp only [Fin.val_castLE]
    rw [Pairing.val_rot]
    exact e
  have hD1seg : (E.old.rotate ⟨1, by omega⟩).seg ⟨2 * j + 2, by omega⟩ =
      E.old.seg ⟨2 * j + 3, by omega⟩ := by
    show E.old.seg ((finRotate _ ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ))
      ⟨2 * j + 2, by omega⟩) = _
    congr 1
    apply Fin.ext
    rw [Pairing.val_rot]
    show (2 * j + 2 + 1) % (2 * (j + 1) + 2) = 2 * j + 3
    rw [Nat.mod_eq_of_lt (by omega)]
  have hEt : ∀ (b : ℕ) (hb : b < 2 * (j + 1) + 2 + 2), E.D.t ⟨b, hb⟩ = K.t ⟨b, hb⟩ := by
    intro b hb; rw [hO.ht]
  
  have hAi := hA.tight
  have hAiω : K.ω ∉ A (j + 1 + 2) := hA.avoid (j + 1 + 2) (by omega) (by omega)
  have hAiQ : ∀ x ∈ A (j + 1 + 2), x ∈ E.Q → x = z :=
    fun x hx hxQ => hA.tight' x hx (hO.hQ x hxQ)
  have hAiPd : ∀ x ∈ A (j + 1 + 2), x ∉ Pd := gb_avoid_Pd hO hAi hAiω (hO.hPdt _) hAiQ
  have hind := gb_induced hO
  have hvert : ∀ v, v ∈ E.D.Γ.verts ↔ v ∈ K.Γ.verts ∧ v ∉ Pd := fun v => gb_vert hO
  have htm1 : E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩ = K.t ⟨2 * (j + 1) + 1, by omega⟩ := by
    rw [hO.ht]; exact congrArg K.t (Fin.ext (by show 2 * (j + 1) + 2 - 1 = 2 * (j + 1) + 1; omega))
  have hAiE : E.D.Γ.IsPathFT (A (j + 1 + 2)) (E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩) (E.qi iz) := by
    rw [htm1, hz]
    exact hind.isPathFT_of hAi (fun x hx => (hvert x).2 ⟨hAi.mem_verts hx, hAiPd x hx⟩)
  have hzt : E.qi iz ≠ E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩ := by
    intro h
    exact E.hQt ⟨2 * (j + 1) + 2 - 1, by omega⟩ (by show 2 * (j + 1) + 2 - 1 < 2 * (j + 1) + 2; omega)
      (h ▸ E.qi_mem hiz)
  obtain ⟨u0, M, hAr, hzu0, hM⟩ := gb_tail hAiE.reverse hzt
  have hMA : ∀ x ∈ M, x ∈ A (j + 1 + 2) := fun x hx =>
    List.mem_reverse.1 (by rw [hAr]; exact List.mem_cons_of_mem _ hx)
  have hzM : E.qi iz ∉ M := by
    have hnd := hAiE.reverse.1.nodup
    rw [hAr] at hnd
    exact (List.nodup_cons.1 hnd).1
  have hMQ : ∀ x ∈ M, x ∉ E.Q := by
    intro x hx hxQ
    have := hAiQ x (hMA x hx) hxQ
    exact hzM (by rw [hz, ← this]; exact hx)
  have hω : E.D.ω = K.ω := hO.hω
  have hMω : E.D.ω ∉ M := fun h => hAiω (hω ▸ hMA _ h)
  have hML : ∀ x ∈ M, x ∈ E.Lset := by
    intro x hx
    have hr : E.D.Γ.ReachIn {w | w ∈ E.D.Γ.verts ∧ w ≠ E.D.ω ∧ w ∉ {z | z ∈ E.Q}}
        (E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩) x :=
      PGraph.peel_reach_prefix hM.reverse (List.mem_reverse.2 hx) (fun w hw =>
        ⟨hM.mem_verts (List.mem_reverse.1 hw),
          fun e => hMω (by rw [← e]; exact List.mem_reverse.1 hw),
          hMQ w (List.mem_reverse.1 hw)⟩)
    refine E.peel_mem_Lset.2 ⟨hM.mem_verts hx, fun e => hMω (by rw [← e]; exact hx), hMQ x hx,
      ⟨2 * (j + 1) + 2 - 1, by omega⟩, (by show 2 * (j + 1) + 2 - 1 < 2 * (j + 1) + 2; omega), hr⟩
  have hu0L : u0 ∈ E.Lset := hML u0 hM.first_mem
  
  have hA''A : ∀ x ∈ A'', x ∈ A (j + 2) := fun x hx => hpre.subset hx
  have hA''ω : E.D.ω ∉ A'' := fun h => hA.avoid (j + 2) (by omega) (by omega) (hω ▸ hA''A _ h)
  have hA''Ai : ∀ x ∈ A'', x ∉ A (j + 1 + 2) := fun x hx hx' =>
    hA.disj (j + 2) (j + 1 + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hA''A x hx) hx'
  have hA''Q : ∀ x ∈ A'', x ∈ E'.Q → x = z'' :=
    fun x hx hxQ => ht'' x hx (hD1seg ▸ hO'.hQ x hxQ)
  have ht1 : (E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 - 1, by omega⟩ = K.t ⟨2 * j + 2, by omega⟩ :=
    hD1t _ _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hA''D1 : (E.old.rotate ⟨1, by omega⟩).Γ.IsPathFT A''
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 - 1, by omega⟩) z'' := by
    rw [ht1]; exact hA''
  have hA''Pd : ∀ x ∈ A'', x ∉ Pd' :=
    gb_avoid_Pd hO' hA''D1 hA''ω (hO'.hPdt _) hA''Q
  have hz''1 : z'' ∈ (E.old.rotate ⟨1, by omega⟩).seg ⟨2 * j + 2, by omega⟩ := by
    rw [hD1seg]; exact hz''
  have hz''Q : z'' ∈ E'.Q :=
    ((hO'.hseg z'' hz''1).resolve_right (hA''Pd z'' hA''.last_mem))
  obtain ⟨q, hq, hqz⟩ := E'.mem_Q.1 hz''Q
  have hq0 : E'.qi 0 = E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩ := by
    rw [E'.qi_zero, hO'.ht, htm1]
    exact hD1t _ _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exfalso
      rw [h, hq0] at hqz
      exact hA''Ai z'' hA''.last_mem (by rw [← hqz, htm1]; exact hAi.first_mem)
    · exact h
  
  have hII : ∀ x ∈ M, ∀ p, PosOf (E.old.rotate ⟨1, by omega⟩) Pd' E' x p → p ≤ q := by
    intro x hx p hp
    have hr : E.D.Γ.ReachIn {w | w ∈ E.old.Γ.verts ∧ w ≠ E.D.ω ∧ w ∉ A''}
        (E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩) x :=
      PGraph.peel_reach_prefix hM.reverse (List.mem_reverse.2 hx) (fun w hw =>
        ⟨Finset.mem_insert_of_mem (hML w (List.mem_reverse.1 hw)),
          fun e => hMω (by rw [← e]; exact List.mem_reverse.1 hw),
          fun h => hA''Ai w h (hMA w (List.mem_reverse.1 hw))⟩)
    have hr' := E.peel_old_inducedIn.reachIn_of hr (fun w hw => hw.1)
    rw [← hq0] at hr'
    exact gb_reach_pos hO' hq hq1 (A := A'') (by rw [← hqz] at hA''D1; exact hA''D1) hA''ω
      (fun x hx hxQ => (hA''Q x hx hxQ).trans hqz.symm) hA''Pd hr' hp
  
  obtain ⟨⟨hku, huL, hadj⟩, -, -⟩ := id hF
  have hu_seg := E.mem_old_seg_of_adj huL hku hadj
  have hidx : (⟨2 * (j + 1) + 2 - 1, by omega⟩ : Fin (2 * (j + 1) + 2)) = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by show 2 * (j + 1) + 2 - 1 = 2 * j + 3; omega)
  rw [hidx, ← hD1seg] at hu_seg
  obtain ⟨p, hp⟩ := gb_pos_of_seg hO' hu_seg
  refine ⟨p, q, hq, hqz, ?_, hp⟩
  by_contra hpq
  push Not at hpq
  by_cases huM : u ∈ M
  · exact absurd (hII u huM p hp) (by omega)
  have hTmem : ∀ y p', PosOf (E.old.rotate ⟨1, by omega⟩) Pd' E' y p' → y ∈ E.Lset := by
    intro y p' h
    obtain ⟨hyv, hyω⟩ := gb_pos_mem hO' h
    exact (E.peel_mem_W.1 hyv).resolve_left hyω
  let T : Set V := {x | ∃ p', q < p' ∧ PosOf (E.old.rotate ⟨1, by omega⟩) Pd' E' x p'}
  have hT : ∀ x ∈ T, x ∉ M ∧ x ∈ E.Lset := by
    rintro x ⟨p', hp', hpos⟩
    exact ⟨fun hxM => absurd (hII x hxM p' hpos) (by omega), hTmem x p' hpos⟩
  have hlast : E'.qi (E'.Q.length - 1) = E.D.t ⟨0, by omega⟩ := by
    rw [E'.qi_last, hO'.ht, hEt]
    exact hD1t _ _ _ _ (by rw [show 2 * j + 2 + 1 + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self])
  have hplen := hp.1
  have ht0 : E.D.t ⟨0, by omega⟩ ∈ T :=
    ⟨E'.Q.length - 1, by omega, by omega, Or.inl hlast⟩
  have hroute := gb_route hO' (gb_noFree_rot E _) hp (T := T)
    (fun y p' hpp' hpos => ⟨p', by omega, hpos⟩)
  rw [hlast] at hroute
  exact E.gb_order (by omega) hiz hM hMQ hMω hzu0 hu0L hF hk0 hT ⟨p, hpq, hp⟩ ht0
    (E.peel_old_inducedIn.reachIn hroute)

end PDisc

end GNW
end Source_DiscL2GeoB

section Source_DiscL2GeoC
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

 

 
lemma gc_first_split (p : V → Prop) : ∀ (l : List V), (∃ x ∈ l, p x) →
    ∃ l1 a l2, l = l1 ++ a :: l2 ∧ p a ∧ ∀ x ∈ l1, ¬ p x
  | [], h => by simp at h
  | b :: t, h => by
    by_cases hb : p b
    · exact ⟨[], b, t, rfl, hb, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx hb
      · obtain ⟨l1, a, l2, rfl, ha, h1⟩ := gc_first_split p t ⟨x, hx, hpx⟩
        refine ⟨b :: l1, a, l2, rfl, ha, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact h1 y hy

 
lemma gc_chain_side (G : PGraph V) (Cm : V → Prop) (side : V → Prop)
    (h1 : ∀ u v, G.adj u v → ¬ Cm u → ¬ Cm v → (side u ↔ side v)) :
    ∀ (l : List V) (x y : V), (x :: l).IsChain G.adj → (x :: l).getLast? = some y →
      (∀ z ∈ x :: l, ¬ Cm z) → (side x ↔ side y)
  | [], x, y, _, hy, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hy; subst hy; rfl
  | b :: t, x, y, hc, hy, hC => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hy
    have := gc_chain_side G Cm side h1 t b y hc.2 hy (fun z hz => hC z (List.mem_cons_of_mem _ hz))
    exact (h1 x b hc.1 (hC x (by simp)) (hC b (by simp))).trans this

 
lemma gc_path_hit (G : PGraph V) (Cm : V → Prop) (side : V → Prop)
    (h1 : ∀ u v, G.adj u v → ¬ Cm u → ¬ Cm v → (side u ↔ side v)) {l : List V} {x y : V}
    (hl : G.IsPathFT l x y) (hx : side x) (hy : ¬ side y) : ∃ z ∈ l, Cm z := by
  by_contra hno
  push_neg at hno
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
  exact hy ((gc_chain_side G Cm side h1 t x y hl.1.isChain hl.2.2 hno).1 hx)

 

section Qfacts

variable {m : ℕ} (E : ExtData V m)

lemma gc_qi {k : ℕ} (hk : k < E.Q.length) : E.qi k = E.Q[k] :=
  List.getD_eq_getElem E.Q E.D.ω hk

lemma gc_qi_mem {k : ℕ} (hk : k < E.Q.length) : E.qi k ∈ E.Q := by
  rw [gc_qi E hk]; exact List.getElem_mem hk

lemma gc_qi_inj {j k : ℕ} (hj : j < E.Q.length) (hk : k < E.Q.length) (h : E.qi j = E.qi k) :
    j = k := by
  rw [gc_qi E hj, gc_qi E hk] at h
  exact (E.hQ.1.2.2.1.getElem_inj_iff).1 h

lemma gc_mem_Q {x : V} (hx : x ∈ E.Q) : ∃ k < E.Q.length, E.qi k = x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨k, hk, gc_qi E hk⟩

lemma gc_qi_ne_ω {k : ℕ} (hk : k < E.Q.length) : E.qi k ≠ E.D.ω :=
  fun h => E.hQω (h ▸ gc_qi_mem E hk)

lemma gc_Q_split {k : ℕ} (hk : k < E.Q.length) :
    E.Q = E.Q.take k ++ E.qi k :: E.Q.drop (k + 1) := by
  rw [gc_qi E hk, ← List.drop_eq_getElem_cons hk, List.take_append_drop]

lemma gc_pre {k : ℕ} (hk : k < E.Q.length) :
    E.D.Γ.IsPathFT (E.Q.take k ++ [E.qi k]) (E.D.t ⟨m, by omega⟩) (E.qi k) := by
  have h := E.hQ
  rw [gc_Q_split E hk] at h
  exact h.split.1

lemma gc_suf {k : ℕ} (hk : k < E.Q.length) :
    E.D.Γ.IsPathFT (E.qi k :: E.Q.drop (k + 1)) (E.qi k) (E.D.t ⟨m + 1, by omega⟩) := by
  have h := E.hQ
  rw [gc_Q_split E hk] at h
  exact h.split.2

lemma gc_mem_pre {k : ℕ} (hk : k < E.Q.length) {x : V} (hx : x ∈ E.Q.take k ++ [E.qi k]) :
    ∃ j, j ≤ k ∧ j < E.Q.length ∧ E.qi j = x := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_take] at hj
    refine ⟨j, by omega, by omega, ?_⟩
    rw [gc_qi E (by omega), List.getElem_take]
  · exact ⟨k, le_rfl, hk, (List.mem_singleton.1 hx).symm⟩

lemma gc_mem_suf {k : ℕ} (hk : k < E.Q.length) {x : V} (hx : x ∈ E.qi k :: E.Q.drop (k + 1)) :
    ∃ j, k ≤ j ∧ j < E.Q.length ∧ E.qi j = x := by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨k, le_rfl, hk, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_drop] at hj
    refine ⟨k + 1 + j, by omega, by omega, ?_⟩
    rw [gc_qi E (by omega), List.getElem_drop]

lemma gc_Lset_not_Q {x : V} (hx : x ∈ E.Lset) : x ∉ E.Q := (Finset.mem_filter.1 hx).2.2.1

lemma gc_Lset_ne_ω {x : V} (hx : x ∈ E.Lset) : x ≠ E.D.ω := (Finset.mem_filter.1 hx).2.1

lemma gc_Lset_verts {x : V} (hx : x ∈ E.Lset) : x ∈ E.D.Γ.verts := (Finset.mem_filter.1 hx).1

lemma gc_rot_ω_tm : E.D.Γ.rot E.D.ω (E.D.t ⟨m, by omega⟩) = E.D.t ⟨m + 1, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  rw [← E.D.tN_of_lt hn (j := m) (by omega), E.D.rot_tN hn, E.D.tN_of_lt hn (by omega)]

 
lemma gc_rot_iter_last {j : ℕ} (hj : j < m + 1) :
    (E.D.Γ.rot E.D.ω)^[j + 1] (E.D.t ⟨m + 1, by omega⟩) = E.D.t ⟨j, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  rw [← E.D.tN_of_lt hn (j := m + 1) (by omega), E.D.rot_iterate_tN hn,
    E.D.tN_eq_of_mod hn (j := j) (by rw [show m + 1 + (j + 1) = j + (m + 2) by omega,
      Nat.add_mod_right]), E.D.tN_of_lt hn]

 
lemma gc_onFace_qi {k : ℕ} (hk : k < E.Q.length) :
    E.D.Γ.OnFace E.D.ω (E.D.t ⟨m + 1, by omega⟩) (E.qi k) := by
  refine ⟨E.Q.length - 1 - k + 1, ?_⟩
  have h := E.facial.1 (E.Q.length - 1 - k) (by omega)
  rw [List.getD_reverse (l := E.Q) (E.Q.length - 1 - k) (by omega),
    show E.Q.length - 1 - (E.Q.length - 1 - k) = k by omega] at h
  have hs := E.D.Γ.dartSeq_shift (E.D.t ⟨m, by omega⟩) E.D.ω 1 (E.Q.length - 1 - k + 1)
  have h1 : E.D.Γ.dartSeq (E.D.t ⟨m, by omega⟩) E.D.ω 1 = (E.D.ω, E.D.t ⟨m + 1, by omega⟩) := by
    show (E.D.ω, E.D.Γ.rot E.D.ω (E.D.t ⟨m, by omega⟩)) = _
    rw [gc_rot_ω_tm]
  rw [h1] at hs
  unfold PGraph.faceSeq
  rw [← hs, show 1 + (E.Q.length - 1 - k + 1) = E.Q.length - 1 - k + 2 by omega]
  exact h

 
def gcNxt (k : ℕ) : V := if k + 1 < E.Q.length then E.qi (k + 1) else E.D.ω

lemma gc_faceSeq_qi {j : ℕ} (hj : j < E.Q.length) :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1 - j) = E.qi j := by
  have h := E.facial.1 (E.Q.length - 1 - j) (by omega)
  rw [show E.Q.length - 1 - j + 2 = E.Q.length + 1 - j by omega,
    List.getD_reverse (l := E.Q) (E.Q.length - 1 - j) (by omega),
    show E.Q.length - 1 - (E.Q.length - 1 - j) = j by omega] at h
  exact h

 
lemma gc_rot_nxt {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.rot (E.qi k) (gcNxt E k) = E.prev k := by
  have key : E.D.Γ.rot (E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 1))
      (E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k)) =
      E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 2) := rfl
  have h1 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 1) = E.qi k := by
    rw [show E.Q.length - k + 1 = E.Q.length + 1 - k by omega]; exact gc_faceSeq_qi E hk
  have h2 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k) = gcNxt E k := by
    unfold gcNxt
    split_ifs with h
    · rw [show E.Q.length - k = E.Q.length + 1 - (k + 1) by omega]; exact gc_faceSeq_qi E h
    · rw [show E.Q.length - k = 1 by omega]; rfl
  have h3 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 2) = E.prev k := by
    unfold ExtData.prev
    split_ifs with h
    · subst h
      rw [Nat.sub_zero]
      show (E.D.Γ.dartSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1)).2 = E.D.ω
      rw [E.facial.2]
    · rw [show E.Q.length - k + 2 = E.Q.length + 1 - (k - 1) by omega]
      exact gc_faceSeq_qi E (by omega)
  rw [h1, h2, h3] at key
  exact key

lemma gc_qi_zero : E.qi 0 = E.D.t ⟨m, by omega⟩ := by
  have h := E.hQ.2.1
  rw [List.head?_eq_getElem?] at h
  unfold ExtData.qi
  rw [List.getD_eq_getElem?_getD, h]
  rfl

lemma gc_adj_prev {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.adj (E.qi k) (E.prev k) := by
  unfold ExtData.prev
  split_ifs with h
  · subst h; rw [gc_qi_zero]; exact E.D.Γ.adj_symm (E.D.t_adj _)
  · have hc := List.isChain_iff_getElem.mp E.hQ.1.2.1 (k - 1) (by omega)
    rw [← gc_qi E (by omega), ← gc_qi E (by omega), show k - 1 + 1 = k by omega] at hc
    exact E.D.Γ.adj_symm hc

lemma gc_prev_not_Lset (k : ℕ) : E.prev k ∉ E.Lset := by
  intro h
  unfold ExtData.prev at h
  split_ifs at h with h0
  · exact gc_Lset_ne_ω E h rfl
  · by_cases hk : k - 1 < E.Q.length
    · exact gc_Lset_not_Q E h (gc_qi_mem E hk)
    · have : E.qi (k - 1) = E.D.ω := List.getD_eq_default _ _ (by omega)
      exact gc_Lset_ne_ω E h this

lemma gc_nxt_not_Lset (k : ℕ) : gcNxt E k ∉ E.Lset := by
  intro h
  unfold gcNxt at h
  split_ifs at h with h0
  · exact gc_Lset_not_Q E h (gc_qi_mem E h0)
  · exact gc_Lset_ne_ω E h rfl

end Qfacts

 

section Sides

variable {m : ℕ} (E : ExtData V m)

 



theorem gc_sides {e : Fin (m + 2)} (he : (e : ℕ) < m + 1) {P : List V}
    (hP : E.D.Γ.IsPathFT P (E.D.t ⟨m + 1, by omega⟩) (E.D.t e)) (hPω : E.D.ω ∉ P) :
    ∃ side : V → Prop,
      (∀ u v, E.D.Γ.adj u v → u ∉ E.D.ω :: P → v ∉ E.D.ω :: P → (side u ↔ side v)) ∧
      (∀ k < E.Q.length, E.qi k ∉ E.D.ω :: P → ¬ side (E.qi k)) ∧
      (∀ i : Fin (m + 2), (i : ℕ) < e → E.D.t i ∉ E.D.ω :: P → side (E.D.t i)) ∧
      (∀ l1 l2 p v n x, E.D.ω :: P = l1 ++ p :: v :: n :: l2 → E.D.Γ.adj v x →
        x ∉ E.D.ω :: P → E.D.Γ.InArc v p n x → ¬ side x) ∧
      (∀ l1 p x, E.D.ω :: P = l1 ++ [p, E.D.t e] → E.D.Γ.adj (E.D.t e) x →
        x ∉ E.D.ω :: P → E.D.Γ.InArc (E.D.t e) p E.D.ω x → ¬ side x) := by
  have hne : E.D.t ⟨m + 1, by omega⟩ ≠ E.D.t e := by
    intro h; have := congrArg Fin.val (E.D.t_inj h); simp at this; omega
  have hlen := hP.two_le_length hne
  have hC : E.D.Γ.IsCycle (E.D.ω :: P) := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hP.2.1
    refine ⟨⟨List.cons_ne_nil _ _, ?_, List.nodup_cons.2 ⟨hPω, hP.1.nodup⟩, ?_⟩, ?_,
      E.D.ω, E.D.t e, rfl, ?_, E.D.Γ.adj_symm (E.D.t_adj e)⟩
    · exact List.isChain_cons_cons.2 ⟨E.D.t_adj _, hP.1.isChain⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact E.D.ω_mem
      · exact hP.mem_verts hx
    · simp only [List.length_cons] at hlen ⊢; omega
    · rw [List.getLast?_cons_cons]; exact hP.2.2
  obtain ⟨side, h1, h2, -, h4⟩ := E.D.Γ.cycle_sides hC
  set C := E.D.ω :: P with hCdef
  have hCne : C ≠ [] := hC.1.1
  have hL : C.length = P.length + 1 := rfl
  have c0 : PGraph.cycAt C hC.1.1 0 = E.D.ω := by
    rw [PGraph.cycAt_of_lt _ (by rw [hL]; omega)]; rfl
  have c1 : PGraph.cycAt C hC.1.1 (0 + 1) = E.D.t ⟨m + 1, by omega⟩ := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hP.2.1
    rw [PGraph.cycAt_of_lt _ (by rw [hL]; omega)]
    simp only [hCdef, ht, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero]
  have cl : PGraph.cycAt C hC.1.1 (0 + C.length - 1) = E.D.t e := by
    rw [Nat.zero_add, PGraph.cycAt_of_lt _ (by omega)]
    have h2' : C[C.length - 1]? = some (E.D.t e) := by
      rw [← List.getLast?_eq_getElem?]
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hP.2.1
      rw [hCdef, ht, List.getLast?_cons_cons, ← ht]; exact hP.2.2
    rw [List.getElem?_eq_getElem (by omega)] at h2'
    exact Option.some.inj h2'
  refine ⟨side, fun u v huv hu hv => h1 u v huv hu hv, ?_, ?_, ?_, ?_⟩
  · intro k hk hkC
    have := h4 0 (E.qi k)
    rw [c0, c1] at this
    exact this (gc_onFace_qi E hk) hkC
  · intro i hi hiC
    have hadj : E.D.Γ.adj (PGraph.cycAt C hC.1.1 0) (E.D.t i) := by rw [c0]; exact E.D.t_adj i
    have := (h2 0 (E.D.t i) hadj hiC).1
    rw [c0, c1, cl] at this
    apply this
    refine ⟨(i : ℕ) + 1, by omega, ?_, ?_⟩
    · rw [gc_rot_iter_last E (by omega)]
    · intro j' hj' heq
      rcases Nat.eq_zero_or_pos j' with h0 | h0
      · subst h0
        have := congrArg Fin.val (E.D.t_inj heq); simp at this; omega
      · obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
        rw [gc_rot_iter_last E (by omega)] at heq
        have := congrArg Fin.val (E.D.t_inj heq); simp at this; omega
  · intro l1 l2 p v n x hdec hvx hxC harc
    have hlen' : C.length = l1.length + 3 + l2.length := by
      have := congrArg List.length hdec
      simp only [List.length_append, List.length_cons] at this; omega
    have hget : ∀ i (hi : i < C.length), C[i] = (l1 ++ p :: v :: n :: l2)[i]'(by
        rw [← hdec]; exact hi) := fun i hi => List.getElem_of_eq hdec hi
    have cv : PGraph.cycAt C hC.1.1 (l1.length + 1) = v := by
      rw [PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have cn : PGraph.cycAt C hC.1.1 (l1.length + 1 + 1) = n := by
      rw [PGraph.cycAt_of_lt _ (by omega), hget _ (by omega), List.getElem_append_right (by omega)]
      simp only [show l1.length + 1 + 1 - l1.length = 2 by omega]
      rfl
    have cp : PGraph.cycAt C hC.1.1 (l1.length + 1 + C.length - 1) = p := by
      rw [PGraph.cycAt_congr _ (k' := l1.length) (by
          rw [show l1.length + 1 + C.length - 1 = l1.length + C.length by omega,
            Nat.add_mod_right]),
        PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have hadj : E.D.Γ.adj (PGraph.cycAt C hC.1.1 (l1.length + 1)) x := by rw [cv]; exact hvx
    have := (h2 (l1.length + 1) x hadj hxC).2
    rw [cv, cn, cp] at this
    exact this harc
  · intro l1 p x hdec hvx hxC harc
    have hlen' : C.length = l1.length + 2 := by
      have := congrArg List.length hdec
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    have hget : ∀ i (hi : i < C.length), C[i] = (l1 ++ [p, E.D.t e])[i]'(by
        rw [← hdec]; exact hi) := fun i hi => List.getElem_of_eq hdec hi
    have cv : PGraph.cycAt C hC.1.1 (l1.length + 1) = E.D.t e := by
      rw [PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have cn : PGraph.cycAt C hC.1.1 (l1.length + 1 + 1) = E.D.ω := by
      rw [PGraph.cycAt_congr _ (k' := 0) (by rw [show l1.length + 1 + 1 = C.length by omega,
        Nat.mod_self, Nat.zero_mod]), c0]
    have cp : PGraph.cycAt C hC.1.1 (l1.length + 1 + C.length - 1) = p := by
      rw [PGraph.cycAt_congr _ (k' := l1.length) (by
          rw [show l1.length + 1 + C.length - 1 = l1.length + C.length by omega,
            Nat.add_mod_right]),
        PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have hadj : E.D.Γ.adj (PGraph.cycAt C hC.1.1 (l1.length + 1)) x := by rw [cv]; exact hvx
    have := (h2 (l1.length + 1) x hadj hxC).2
    rw [cv, cn, cp] at this
    exact this harc

end Sides

 

section Anchor

variable {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')

lemma gc_old_inducedIn : E.old.Γ.InducedIn E.D.Γ :=
  PDisc.sub_inducedIn _ _ _ _ _ _ _

lemma gc_anchors_sel {w : V} (h : w ∈ P'.sel) : E.anchors P' w = {w} := by
  unfold ExtData.anchors; rw [if_pos h]

lemma gc_anchors_nsel {w : V} (h : w ∉ P'.sel) : E.anchors P' w = E.old.Γ.att P'.S w := by
  unfold ExtData.anchors; rw [if_neg h]

lemma gc_W_Lset {y : V} (hy : y ∈ E.old.Γ.verts) (hyω : y ≠ E.D.ω) : y ∈ E.Lset := by
  have hy' : y ∈ insert E.D.ω E.Lset := hy
  rcases Finset.mem_insert.1 hy' with h | h
  · exact absurd h hyω
  · exact h

lemma gc_not_S {y : V} (hys : y ∉ P'.sel) (hyω : y ≠ E.D.ω) : y ∉ P'.S := by
  intro h
  rcases Finset.mem_insert.1 h with h | h
  · exact hyω h
  · exact hys h

 
lemma gc_anchor_mem {y r : V} (hy : E.anchors P' y = {r}) : y ∈ E.old.Γ.verts ∧ y ≠ E.D.ω := by
  by_cases hys : y ∈ P'.sel
  · exact ⟨P'.sel_verts hys, fun h => P'.ω_not_mem_sel (show E.D.ω ∈ P'.sel by rw [← h]; exact hys)⟩
  · rw [gc_anchors_nsel E P' hys] at hy
    have hr : r ∈ E.old.Γ.att P'.S y := by rw [hy]; exact Finset.mem_singleton_self r
    obtain ⟨-, w, hw, -⟩ := E.old.Γ.mem_att.1 hr
    have hy' := E.old.Γ.mem_of_mem_comp hw
    refine ⟨(Finset.mem_sdiff.1 hy').1, fun h => (Finset.mem_sdiff.1 hy').2 ?_⟩
    rw [h]; exact P'.ω_mem_S

 
lemma gc_thru {y r s0 : V} (hy : E.anchors P' y = {r}) {c : List V}
    (hc : E.old.Γ.IsPathFT c s0 y) (hs0 : s0 ∈ P'.S) : r ∈ c := by
  by_cases hys : y ∈ P'.sel
  · rw [gc_anchors_sel E P' hys, Finset.singleton_inj] at hy
    rw [← hy]; exact hc.last_mem
  obtain ⟨hyv, hyω⟩ := gc_anchor_mem E P' hy
  rw [gc_anchors_nsel E P' hys] at hy
  have hyS := gc_not_S E P' hys hyω
  have key : ∀ (l : List V) (x : V), (x :: l).IsChain E.old.Γ.adj →
      (∀ z ∈ x :: l, z ∈ E.old.Γ.verts) → (x :: l).getLast? = some y →
      (∀ z ∈ x :: l, z ∈ E.old.Γ.comp P'.S y) ∨ ∃ p ∈ x :: l, p ∈ E.old.Γ.att P'.S y := by
    intro l
    induction l with
    | nil =>
      intro x _ _ hx
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      subst hx
      left; intro z hz
      rw [List.mem_singleton.1 hz]
      exact E.old.Γ.mem_comp_self (Finset.mem_sdiff.2 ⟨hyv, hyS⟩)
    | cons b t ih =>
      intro x hch hv hx
      rw [List.isChain_cons_cons] at hch
      rw [List.getLast?_cons_cons] at hx
      rcases ih b hch.2 (fun z hz => hv z (List.mem_cons_of_mem _ hz)) hx with hall | ⟨p, hp, hpa⟩
      · have hb := hall b (by simp)
        by_cases hxS : x ∈ P'.S
        · right
          exact ⟨x, by simp, E.old.Γ.mem_att_of_adj hb (E.old.Γ.adj_symm hch.1) hxS⟩
        · left
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact E.old.Γ.mem_comp_of_adj hb (E.old.Γ.adj_symm hch.1) hxS
          · exact hall z hz
      · right; exact ⟨p, List.mem_cons_of_mem _ hp, hpa⟩
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hc.2.1
  rcases key t s0 hc.1.isChain (fun z hz => hc.mem_verts hz) hc.2.2 with hall | ⟨p, hp, hpa⟩
  · exact absurd (hall s0 (by simp)) (E.old.Γ.not_mem_comp_of_mem hs0)
  · rw [hy] at hpa; rw [← Finset.mem_singleton.1 hpa]; exact hp

 
lemma gc_reach_anchor {w r : V} (hw : E.anchors P' w = {r}) :
    E.old.Γ.ReachIn {z | z ∈ E.old.Γ.verts ∧ E.anchors P' z = {r}} w r := by
  by_cases hws : w ∈ P'.sel
  · rw [gc_anchors_sel E P' hws, Finset.singleton_inj] at hw
    rw [hw]; exact Relation.ReflTransGen.refl
  obtain ⟨hwv, hwω⟩ := gc_anchor_mem E P' hw
  have hw' := hw
  rw [gc_anchors_nsel E P' hws] at hw'
  have hwS := gc_not_S E P' hws hwω
  have hr : r ∈ E.old.Γ.att P'.S w := by rw [hw']; exact Finset.mem_singleton_self r
  obtain ⟨hrS, u, hu, hur⟩ := E.old.Γ.mem_att.1 hr
  have hrsel : r ∈ P'.sel := by
    rcases Finset.mem_insert.1 hrS with h | h
    · exfalso; rw [h] at hr; exact P'.ω_not_mem_att w hr
    · exact h
  have hsub : (↑(E.old.Γ.comp P'.S w) : Set V) ⊆
      {z | z ∈ E.old.Γ.verts ∧ E.anchors P' z = {r}} := by
    intro z hz
    have hz' : z ∈ E.old.Γ.comp P'.S w := hz
    refine ⟨E.old.Γ.mem_verts_of_mem_comp hz', ?_⟩
    have hzs : z ∉ P'.sel := fun h =>
      E.old.Γ.not_mem_of_mem_comp hz' (Finset.mem_insert_of_mem h)
    rw [gc_anchors_nsel E P' hzs, E.old.Γ.att_eq_of_mem hz', hw']
  have hwc : w ∈ E.old.Γ.comp P'.S w := E.old.Γ.mem_comp_self (Finset.mem_sdiff.2 ⟨hwv, hwS⟩)
  refine Relation.ReflTransGen.tail (E.old.Γ.reachIn_mono hsub (E.old.Γ.reachIn_of_mem_comp hwc hu))
    ⟨hur, hsub hu, ?_⟩
  exact ⟨P'.sel_verts hrsel, gc_anchors_sel E P' hrsel⟩

 
lemma gc_group_path {w1 wL r : V} (h1 : E.anchors P' w1 = {r}) (hL : E.anchors P' wL = {r}) :
    ∃ γ, E.D.Γ.IsPathFT γ wL w1 ∧ ∀ x ∈ γ, x ∈ E.Lset ∧ E.anchors P' x = {r} := by
  have hreach := E.old.Γ.reachIn_trans (gc_reach_anchor E P' hL)
    (E.old.Γ.reachIn_symm (gc_reach_anchor E P' h1))
  obtain ⟨hv, -⟩ := gc_anchor_mem E P' hL
  obtain ⟨γ, hγ, hγA⟩ := E.old.Γ.exists_isPathFT_of_reachIn hreach hv ⟨hv, hL⟩
  refine ⟨γ, (gc_old_inducedIn E).isPathFT hγ, fun x hx => ?_⟩
  obtain ⟨hxv, hxa⟩ := hγA x hx
  exact ⟨gc_W_Lset E hxv (gc_anchor_mem E P' hxa).2, hxa⟩

end Anchor

 

section Entry

variable {m : ℕ} {K : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}

lemma gc_DK (hO : OuterSpec K Pd E) : E.D.Γ.InducedIn K.Γ := by
  rw [hO.hΓ]; exact K.Γ.inducedIn_restrict _ (fun _ _ h hu hv => ⟨h, hu, hv⟩)

lemma gc_Dverts (hO : OuterSpec K Pd E) : E.D.Γ.verts = K.Γ.verts \ Pd := by
  rw [hO.hΓ]; rfl

 
lemma gc_old_path (hO : OuterSpec K Pd E) {s : Fin (m + 2)} (hs : (s : ℕ) < m) {l : List V}
    {y : V} (hl : K.Γ.IsPathFT l (K.t s) y) (hω : K.ω ∉ l) (hQ : ∀ x ∈ l, x ∉ E.Q) :
    (∀ x ∈ l, x ∈ E.Lset) ∧ E.D.Γ.IsPathFT l (K.t s) y := by
  have hnPd : ∀ x ∈ l, x ∉ Pd := by
    intro x hx hxPd
    obtain ⟨l1, l2, hl12, h1, -⟩ := hl.exists_split hx
    have hsub : ∀ z ∈ l1 ++ [x], z ∈ l := by
      intro z hz; rw [hl12]
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_append_left _ hz
      · rw [List.mem_singleton.1 hz]; exact List.mem_append_right _ (by simp)
    have hr : K.ReachOff {z | z ∈ E.Q} (K.t s) x := by
      apply h1.reachIn
      intro z hz
      have hz' := hsub z hz
      exact ⟨hl.mem_verts hz', fun h => hω (h ▸ hz'), hQ z hz'⟩
    obtain ⟨r, -, hroot⟩ := hO.hroot x hxPd
    exact hO.hPdt s (hroot _ (K.Γ.reachIn_symm hr)).1
  have hD : E.D.Γ.IsPathFT l (K.t s) y := by
    refine (gc_DK hO).isPathFT_of hl (fun x hx => ?_)
    rw [gc_Dverts hO]
    exact Finset.mem_sdiff.2 ⟨hl.mem_verts hx, hnPd x hx⟩
  refine ⟨fun x hx => ?_, hD⟩
  obtain ⟨l1, l2, hl12, h1, -⟩ := hD.exists_split hx
  have hsub : ∀ z ∈ l1 ++ [x], z ∈ l := by
    intro z hz; rw [hl12]
    rcases List.mem_append.1 hz with hz | hz
    · exact List.mem_append_left _ hz
    · rw [List.mem_singleton.1 hz]; exact List.mem_append_right _ (by simp)
  have hωD : E.D.ω = K.ω := hO.hω
  refine Finset.mem_filter.2 ⟨hD.mem_verts hx, fun h => hω (by rw [← hωD, ← h]; exact hx),
    hQ x hx, s, hs, ?_⟩
  rw [congrFun hO.ht s]
  apply h1.reachIn
  intro z hz
  have hz' := hsub z hz
  exact ⟨hD.mem_verts hz', fun h => hω (by rw [← hωD, ← h]; exact hz'), hQ z hz'⟩

 

lemma gc_entry (hO : OuterSpec K Pd E) {s : Fin (m + 2)} (hs : (s : ℕ) < m) {l : List V} {y : V}
    (hl : K.Γ.IsPathFT l (K.t s) y) (hω : K.ω ∉ l) (hhit : ∃ x ∈ l, x ∈ E.Q) :
    ∃ c q, c ++ [q] <+: l ∧ q ∈ E.Q ∧ (∀ x ∈ c, x ∈ E.Lset) ∧
      E.D.Γ.IsPathFT (c ++ [q]) (K.t s) q ∧
      ∃ u, E.old.Γ.IsPathFT c (K.t s) u ∧ E.D.Γ.adj u q := by
  obtain ⟨l1, a, l2, hl12, ha, h1⟩ := gc_first_split (· ∈ E.Q) l hhit
  subst hl12
  have hpre := hl.split.1
  have hl1ne : l1 ≠ [] := by
    rintro rfl
    have : a = K.t s := by simpa using hl.2.1
    exact E.hQt s hs (by rw [congrFun hO.ht s, ← this]; exact ha)
  obtain ⟨c, u, hcu0⟩ := (List.eq_nil_or_concat l1).resolve_left hl1ne
  rw [List.concat_eq_append] at hcu0
  subst hcu0
  have hcu : K.Γ.IsPathFT (c ++ [u]) (K.t s) u := by
    have h := hpre
    rw [List.append_assoc, List.singleton_append] at h
    exact h.split.1
  obtain ⟨hcL, hcD⟩ := gc_old_path hO hs hcu (fun h => hω (List.mem_append_left _ h))
    (fun x hx => h1 x hx)
  have hcO : E.old.Γ.IsPathFT (c ++ [u]) (K.t s) u :=
    (gc_old_inducedIn E).isPathFT_of hcD (fun x hx => Finset.mem_insert_of_mem (hcL x hx))
  have haD : a ∈ E.D.Γ.verts := E.hQ.mem_verts ha
  have hpreD : E.D.Γ.IsPathFT (c ++ [u] ++ [a]) (K.t s) a := by
    refine (gc_DK hO).isPathFT_of hpre (fun x hx => ?_)
    rcases List.mem_append.1 hx with hx | hx
    · exact gc_Lset_verts E (hcL x hx)
    · rw [List.mem_singleton.1 hx]; exact haD
  have hua : E.D.Γ.adj u a :=
    hpreD.1.adj_of_usesEdge (Or.inl ⟨c, [], by simp⟩)
  exact ⟨c ++ [u], a, ⟨l2, by simp⟩, ha, hcL, hpreD, u, hcO, hua⟩

end Entry

 

section Rot

variable {m : ℕ} (E : ExtData V m)

lemma gc_aIdx_eq {k : ℕ} {w : V} (h : ∃ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = w) :
    E.aIdx k w = Nat.find h := by
  unfold ExtData.aIdx; rw [dif_pos h]

 
lemma gc_arc_last {k : ℕ} (hk : k < E.Q.length) {u w : V} (hu : E.D.Γ.adj (E.qi k) u)
    (hw : E.D.Γ.adj (E.qi k) w) (hwL : w ∈ E.Lset) (huw : u ≠ w)
    (hle : E.aIdx k u ≤ E.aIdx k w) : E.D.Γ.InArc (E.qi k) (gcNxt E k) w u := by
  have hb := gc_adj_prev E hk
  have exu := E.D.Γ.rot_orbit hb hu
  have exw := E.D.Γ.rot_orbit hb hw
  rw [gc_aIdx_eq E exu, gc_aIdx_eq E exw] at hle
  set a := Nat.find exu with ha
  set c := Nat.find exw with hc
  have hau : (E.D.Γ.rot (E.qi k))^[a] (E.prev k) = u := Nat.find_spec exu
  have hcw : (E.D.Γ.rot (E.qi k))^[c] (E.prev k) = w := Nat.find_spec exw
  have hcmin : ∀ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = w → c ≤ j :=
    fun j h => Nat.find_min' exw h
  clear_value a c
  have hlt : a < c := by
    rcases Nat.lt_or_ge a c with h | h
    · exact h
    · exfalso; apply huw
      rw [← hau, ← hcw, show a = c by omega]
  refine ⟨a + 1, by omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, gc_rot_nxt E hk]; exact hau
  · intro j' hj' heq
    rcases Nat.eq_zero_or_pos j' with h0 | h0
    · subst h0
      simp only [Function.iterate_zero, id_eq] at heq
      rw [← heq] at hwL
      exact gc_nxt_not_Lset E k hwL
    · obtain ⟨i, rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
      rw [Function.iterate_succ_apply, gc_rot_nxt E hk] at heq
      have := hcmin i heq
      omega

 
lemma gc_arc_first {k : ℕ} (hk : k < E.Q.length) {u w : V} (hu : E.D.Γ.adj (E.qi k) u)
    (hw : E.D.Γ.adj (E.qi k) w) (hwL : w ∈ E.Lset) (huL : u ∈ E.Lset) (huw : u ≠ w)
    (hle : E.aIdx k w ≤ E.aIdx k u) : E.D.Γ.InArc (E.qi k) w (E.prev k) u := by
  have hb := gc_adj_prev E hk
  have exu := E.D.Γ.rot_orbit hb hu
  have exw := E.D.Γ.rot_orbit hb hw
  rw [gc_aIdx_eq E exu, gc_aIdx_eq E exw] at hle
  set a := Nat.find exu with ha
  set c := Nat.find exw with hc
  have hau : (E.D.Γ.rot (E.qi k))^[a] (E.prev k) = u := Nat.find_spec exu
  have hcw : (E.D.Γ.rot (E.qi k))^[c] (E.prev k) = w := Nat.find_spec exw
  have hamin : ∀ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = u → a ≤ j :=
    fun j h => Nat.find_min' exu h
  clear_value a c
  have hlt : c < a := by
    rcases Nat.lt_or_ge c a with h | h
    · exact h
    · exfalso; apply huw
      rw [← hau, ← hcw, show a = c by omega]
  refine ⟨a - c, by omega, ?_, ?_⟩
  · rw [← hcw, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact hau
  · intro j' hj' heq
    rw [← hcw, ← Function.iterate_add_apply] at heq
    rcases Nat.eq_zero_or_pos (j' + c) with h0 | h0
    · have hc0 : c = 0 := by omega
      rw [hc0] at hcw
      simp only [Function.iterate_zero, id_eq] at hcw
      rw [← hcw] at hwL
      exact gc_prev_not_Lset E k hwL
    · have h2 : (E.D.Γ.rot (E.qi k))^[a - (j' + c)] (E.prev k) = u := by
        rw [← heq, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact hau
      have := hamin _ h2
      omega

end Rot

 

lemma gc_last_spec {m : ℕ} (E : ExtData V m) {kL : ℕ} {w : V} (hL : E.Last kL w) :
    ∀ k u, E.AttEdge k u → k ≤ kL ∧ (k = kL → E.aIdx kL u ≤ E.aIdx kL w) := by
  intro k u hku
  have h := hL.2 k u hku
  unfold ExtData.AttLt at h
  push_neg at h
  refine ⟨h.1, fun hk => ?_⟩
  have := h.2 hk.symm
  rwa [hk] at this

lemma gc_first_spec {m : ℕ} (E : ExtData V m) {k1 : ℕ} {u : V} (hF : E.First 0 k1 u) :
    ∀ k w, E.AttEdge k w → k1 ≤ k ∧ (k = k1 → E.aIdx k1 u ≤ E.aIdx k w) := by
  intro k w hkw
  have h := hF.2.2 k w hkw (Nat.zero_le _)
  unfold ExtData.AttLt at h
  push_neg at h
  exact h

 

theorem gc_core (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    {π' : Pairing (2 * 0 + 2)} (P' : E.old.Linkage π') {r : V} {k1 kL : ℕ} {w1 wL : V}
    (h1 : E.AttEdge k1 w1) (hLe : E.AttEdge kL wL) (hr1 : E.anchors P' w1 = {r})
    (hrL : E.anchors P' wL = {r})
    (hlast : ∀ k u, E.AttEdge k u → k ≤ kL ∧ (k = kL → E.aIdx kL u ≤ E.aIdx kL wL))
    (hfirst : ∀ iz u, iz < E.Q.length → E.qi iz = z → E.AttEdge iz u →
      k1 < iz ∨ (k1 = iz ∧ E.aIdx k1 w1 ≤ E.aIdx iz u)) : False := by
  have ht : ∀ i, E.D.t i = K.t i := congrFun hO.ht
  
  have hA1 : K.Γ.IsPathFT (A 1) (K.t ⟨0, by omega⟩) (K.t ⟨2 * 0 + 2 + 1, by omega⟩) :=
    hA.full 1 le_rfl le_rfl
  have hA2 : K.Γ.IsPathFT (A 2) (K.t ⟨1, by omega⟩) z := hA.tight
  have hω1 : K.ω ∉ A 1 := hA.avoid 1 le_rfl (by norm_num)
  have hω2 : K.ω ∉ A 2 := hA.avoid 2 (by norm_num) le_rfl
  have hdisj : List.Disjoint (A 1) (A 2) :=
    hA.disj 1 2 le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
  have htight : ∀ x ∈ A 2, x ∈ E.Q → x = z := fun x hx hxQ => hA.tight' x hx (hO.hQ x hxQ)
  
  have hhit2 : ∃ x ∈ A 2, x ∈ E.Q := by
    by_contra hno
    push_neg at hno
    obtain ⟨hL2, -⟩ := gc_old_path hO (s := ⟨1, by omega⟩) (by norm_num) hA2 hω2 hno
    have hzL := hL2 z hA2.last_mem
    rcases hO.hseg z hA.zseg with h | h
    · exact gc_Lset_not_Q E hzL h
    · have hzv := gc_Lset_verts E hzL
      rw [gc_Dverts hO] at hzv
      exact (Finset.mem_sdiff.1 hzv).2 h
  obtain ⟨c2, q2, hpre2, hq2, hc2L, hc2D, u2, hc2O, hu2⟩ :=
    gc_entry hO (s := ⟨1, by omega⟩) (by norm_num) hA2 hω2 hhit2
  have hq2z : q2 = z := htight q2 (hpre2.subset (by simp)) hq2
  obtain ⟨iz, hiz, hqiz⟩ := gc_mem_Q E hq2
  subst hqiz
  
  have hhit1 : ∃ x ∈ A 1, x ∈ E.Q :=
    ⟨_, hA1.last_mem, by rw [← ht]; exact E.hQ.last_mem⟩
  obtain ⟨c1, q1, hpre1, hq1, hc1L, hc1D, u1, hc1O, hu1⟩ :=
    gc_entry hO (s := ⟨0, by omega⟩) (by norm_num) hA1 hω1 hhit1
  obtain ⟨it0, hit0, hqit0⟩ := gc_mem_Q E hq1
  subst hqit0
  have hc1A : ∀ x ∈ c1, x ∈ A 1 := fun x hx => hpre1.subset (List.mem_append_left _ hx)
  have hc2A : ∀ x ∈ c2, x ∈ A 2 := fun x hx => hpre2.subset (List.mem_append_left _ hx)
  have hq1A : E.qi it0 ∈ A 1 := hpre1.subset (by simp)
  have hq2A : E.qi iz ∈ A 2 := hpre2.subset (by simp)
  have hc12 : ∀ x ∈ c1, x ∉ c2 := fun x h1 h2 => hdisj (hc1A x h1) (hc2A x h2)
  have hu1L : u1 ∈ E.Lset := hc1L u1 hc1O.last_mem
  have hu2L : u2 ∈ E.Lset := hc2L u2 hc2O.last_mem
  have hatt1 : E.AttEdge it0 u1 := ⟨hit0, hu1L, E.D.Γ.adj_symm hu1⟩
  have hatt2 : E.AttEdge iz u2 := ⟨hiz, hu2L, E.D.Γ.adj_symm hu2⟩
  have ht0S : K.t ⟨0, by omega⟩ ∈ P'.S := by rw [← ht]; exact P'.t_mem_S ⟨0, by norm_num⟩
  have ht1S : K.t ⟨1, by omega⟩ ∈ P'.S := by rw [← ht]; exact P'.t_mem_S ⟨1, by norm_num⟩
  
  have hizit : iz < it0 := by
    by_contra hge
    push_neg at hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · have hsuf := gc_suf E hiz
      have hc2r := hc2D.reverse
      rw [← ht] at hc2r
      have hP2 := E.D.Γ.isPathFT_append hsuf.reverse hc2r (by
        intro x hx1 hx2
        rw [List.mem_reverse] at hx1 hx2
        rcases List.mem_append.1 hx2 with hx2 | hx2
        · obtain ⟨j, -, hj, rfl⟩ := gc_mem_suf E hiz hx1
          exact absurd (gc_qi_mem E hj) (gc_Lset_not_Q E (hc2L _ hx2))
        · exact List.mem_singleton.1 hx2)
      set P2 := (E.qi iz :: E.Q.drop (iz + 1)).reverse ++ ((c2 ++ [E.qi iz]).reverse).tail
        with hP2def
      have hmemP2 : ∀ x ∈ P2, (∃ j, iz ≤ j ∧ j < E.Q.length ∧ E.qi j = x) ∨ x ∈ c2 := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl (gc_mem_suf E hiz (List.mem_reverse.1 hx))
        · rcases List.mem_append.1 (List.mem_reverse.1 (List.mem_of_mem_tail hx)) with hx | hx
          · exact Or.inr hx
          · exact Or.inl ⟨iz, le_rfl, hiz, (List.mem_singleton.1 hx).symm⟩
      have hωP2 : E.D.ω ∉ P2 := by
        intro h
        rcases hmemP2 _ h with ⟨j, -, hj, hjq⟩ | h
        · exact gc_qi_ne_ω E hj hjq
        · exact gc_Lset_ne_ω E (hc2L _ h) rfl
      obtain ⟨side, s1, s2, s3, -, -⟩ := gc_sides E (e := ⟨1, by omega⟩) (by norm_num) hP2 hωP2
      have hoff : ∀ x ∈ c1, x ∉ E.D.ω :: P2 := by
        intro x hx hxC
        rcases List.mem_cons.1 hxC with h | h
        · exact gc_Lset_ne_ω E (hc1L x hx) h
        · rcases hmemP2 x h with ⟨j, -, hj, hjq⟩ | h
          · exact gc_Lset_not_Q E (hc1L _ hx) (hjq ▸ gc_qi_mem E hj)
          · exact hc12 x hx h
      have hq1off : E.qi it0 ∉ E.D.ω :: P2 := by
        intro hxC
        rcases List.mem_cons.1 hxC with h | h
        · exact gc_qi_ne_ω E hit0 h
        · rcases hmemP2 _ h with ⟨j, hj1, hj, hjq⟩ | h
          · have := gc_qi_inj E hj hit0 hjq; omega
          · exact gc_Lset_not_Q E (hc2L _ h) (gc_qi_mem E hit0)
      have hs0 : side (E.D.t ⟨0, by omega⟩) :=
        s3 ⟨0, by omega⟩ (by norm_num) (by rw [ht]; exact hoff _ hc1O.first_mem)
      have hsq : ¬ side (E.qi it0) := s2 it0 hit0 hq1off
      have hc1D' := hc1D
      rw [← ht] at hc1D'
      obtain ⟨x, hx, hxC⟩ := gc_path_hit E.D.Γ (· ∈ E.D.ω :: P2) side s1 hc1D' hs0 hsq
      rcases List.mem_append.1 hx with hx | hx
      · exact hoff x hx hxC
      · rw [List.mem_singleton.1 hx] at hxC; exact hq1off hxC
    · exact hdisj hq1A (by rw [heq]; exact hq2A)
  obtain ⟨hit0kL, hit0eq⟩ := hlast it0 u1 hatt1
  have hfz := hfirst iz u2 hiz hq2z hatt2
  have hk1iz : k1 ≤ iz := by rcases hfz with h | h <;> omega
  have hizL : iz < kL := by omega
  obtain ⟨hk1, hw1L, hadj1⟩ := h1
  obtain ⟨hkL, hwLL, hadjL⟩ := hLe
  
  obtain ⟨γ, hγ, hγA⟩ := gc_group_path E P' hr1 hrL
  have hγL : ∀ x ∈ γ, x ∈ E.Lset := fun x hx => (hγA x hx).1
  have hsufL := gc_suf E hkL
  have hpreK := gc_pre E hk1
  have hγ' : E.D.Γ.IsPathFT (E.qi kL :: γ) (E.qi kL) w1 :=
    hγ.cons hadjL (fun h => gc_Lset_not_Q E (hγL _ h) (gc_qi_mem E hkL))
  have hPa : E.D.Γ.IsPathFT ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γ)
      (E.D.t ⟨2 * 0 + 2 + 1, by omega⟩) w1 :=
    E.D.Γ.isPathFT_append hsufL.reverse hγ' (by
      intro x hx1 hx2
      rw [List.mem_reverse] at hx1
      rcases List.mem_cons.1 hx2 with h | h
      · exact h
      · obtain ⟨j, -, hj, rfl⟩ := gc_mem_suf E hkL hx1
        exact absurd (gc_qi_mem E hj) (gc_Lset_not_Q E (hγL _ h)))
  have hpre' : E.D.Γ.IsPathFT (w1 :: (E.Q.take k1 ++ [E.qi k1]).reverse) w1
      (E.D.t ⟨2 * 0 + 2, by omega⟩) :=
    hpreK.reverse.cons (E.D.Γ.adj_symm hadj1) (fun h => gc_Lset_not_Q E hw1L (by
      obtain ⟨j, -, hj, hjq⟩ := gc_mem_pre E hk1 (List.mem_reverse.1 h)
      exact hjq ▸ gc_qi_mem E hj))
  set P1 := ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γ) ++ (E.Q.take k1 ++ [E.qi k1]).reverse
    with hP1def
  have hP1 : E.D.Γ.IsPathFT P1 (E.D.t ⟨2 * 0 + 2 + 1, by omega⟩) (E.D.t ⟨2 * 0 + 2, by omega⟩) :=
    E.D.Γ.isPathFT_append hPa hpre' (by
      intro x hx1 hx2
      rcases List.mem_cons.1 hx2 with h | h
      · exact h
      · obtain ⟨j, hj1, hj, hjq⟩ := gc_mem_pre E hk1 (List.mem_reverse.1 h)
        rcases List.mem_append.1 hx1 with h' | h'
        · obtain ⟨j', hj'1, hj', hjj⟩ := gc_mem_suf E hkL (List.mem_reverse.1 h')
          have := gc_qi_inj E hj' hj (hjj.trans hjq.symm); omega
        · exact absurd (hjq ▸ gc_qi_mem E hj) (gc_Lset_not_Q E (hγL _ h')))
  have hmemP1 : ∀ x ∈ P1, (∃ j, kL ≤ j ∧ j < E.Q.length ∧ E.qi j = x) ∨ x ∈ γ ∨
      (∃ j, j ≤ k1 ∧ j < E.Q.length ∧ E.qi j = x) := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl (gc_mem_suf E hkL (List.mem_reverse.1 hx))
      · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (gc_mem_pre E hk1 (List.mem_reverse.1 hx)))
  have hLoff : ∀ x, x ∈ E.Lset → x ∉ γ → x ∉ E.D.ω :: P1 := by
    intro x hxL hxγ hxC
    rcases List.mem_cons.1 hxC with h | h
    · exact gc_Lset_ne_ω E hxL h
    · rcases hmemP1 x h with ⟨j, -, hj, hjq⟩ | h | ⟨j, -, hj, hjq⟩
      · exact gc_Lset_not_Q E hxL (hjq ▸ gc_qi_mem E hj)
      · exact hxγ h
      · exact gc_Lset_not_Q E hxL (hjq ▸ gc_qi_mem E hj)
  have hQoff : ∀ j, j < E.Q.length → k1 < j → j < kL → E.qi j ∉ E.D.ω :: P1 := by
    intro j hj h1j hjL hxC
    rcases List.mem_cons.1 hxC with h | h
    · exact gc_qi_ne_ω E hj h
    · rcases hmemP1 _ h with ⟨j', hj'1, hj', hjj⟩ | h | ⟨j', hj'1, hj', hjj⟩
      · have := gc_qi_inj E hj' hj hjj; omega
      · exact gc_Lset_not_Q E (hγL _ h) (gc_qi_mem E hj)
      · have := gc_qi_inj E hj' hj hjj; omega
  have hωP1 : E.D.ω ∉ P1 := by
    intro h
    rcases hmemP1 _ h with ⟨j, -, hj, hjq⟩ | h | ⟨j, -, hj, hjq⟩
    · exact gc_qi_ne_ω E hj hjq
    · exact gc_Lset_ne_ω E (hγL _ h) rfl
    · exact gc_qi_ne_ω E hj hjq
  obtain ⟨side, s1, s2, s3, s4, s5⟩ :=
    gc_sides E (e := ⟨2 * 0 + 2, by omega⟩) (by norm_num) hP1 hωP1
  
  have hit2 : ∃ x ∈ c2, x ∈ γ := by
    by_contra hno
    push_neg at hno
    have hc2off : ∀ x ∈ c2, x ∉ E.D.ω :: P1 := fun x hx => hLoff x (hc2L x hx) (hno x hx)
    have hst1 : side (E.D.t ⟨1, by omega⟩) :=
      s3 ⟨1, by omega⟩ (by norm_num) (by rw [ht]; exact hc2off _ hc2O.first_mem)
    rcases hfz with hlt | ⟨heq, hidx⟩
    · have hzoff := hQoff iz hiz hlt hizL
      have hc2D' := hc2D
      rw [← ht] at hc2D'
      obtain ⟨x, hx, hxC⟩ :=
        gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc2D' hst1 (s2 iz hiz hzoff)
      rcases List.mem_append.1 hx with hx | hx
      · exact hc2off x hx hxC
      · rw [List.mem_singleton.1 hx] at hxC; exact hzoff hxC
    · rw [← heq] at hidx
      have hu2' : E.D.Γ.adj (E.qi k1) u2 := by rw [heq]; exact E.D.Γ.adj_symm hu2
      have hu2w1 : u2 ≠ w1 := fun h => hno u2 hc2O.last_mem (h ▸ hγ.last_mem)
      have harc := gc_arc_first E hk1 hu2' hadj1 hw1L hu2L hu2w1 hidx
      obtain ⟨γi, hγi⟩ := List.getLast?_eq_some_iff.1 hγ.2.2
      have hnu2 : ¬ side u2 := by
        rcases Nat.eq_zero_or_pos k1 with hk0 | hk0
        · have hp0 : E.prev k1 = E.D.ω := by unfold ExtData.prev; rw [if_pos hk0]
          have hq0 : E.qi k1 = E.D.t ⟨2 * 0 + 2, by omega⟩ := by rw [hk0]; exact gc_qi_zero E
          rw [hp0, hq0] at harc
          rw [hq0] at hu2'
          refine s5 (E.D.ω :: ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γi)) w1 u2 ?_ hu2'
            (hc2off _ hc2O.last_mem) harc
          rw [hP1def, hγi, hk0, gc_qi_zero E]
          simp
        · have hp : E.prev k1 = E.qi (k1 - 1) := by
            unfold ExtData.prev; rw [if_neg (by omega)]
          have htk : E.Q.take k1 = E.Q.take (k1 - 1) ++ [E.qi (k1 - 1)] := by
            rw [gc_qi E (by omega)]
            conv_lhs => rw [show k1 = k1 - 1 + 1 by omega]
            exact List.take_succ_eq_append_getElem (by omega)
          refine s4 (E.D.ω :: ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γi))
            (E.Q.take (k1 - 1)).reverse w1 (E.qi k1) (E.prev k1) u2 ?_ hu2'
            (hc2off _ hc2O.last_mem) harc
          rw [hP1def, hγi, hp, htk]
          simp
      have hc2D'' := (gc_old_inducedIn E).isPathFT hc2O
      rw [← ht] at hc2D''
      obtain ⟨x, hx, hxC⟩ := gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc2D'' hst1 hnu2
      exact hc2off x hx hxC
  
  have hit1 : ∃ x ∈ c1, x ∈ γ := by
    by_contra hno
    push_neg at hno
    have hc1off : ∀ x ∈ c1, x ∉ E.D.ω :: P1 := fun x hx => hLoff x (hc1L x hx) (hno x hx)
    have hst0 : side (E.D.t ⟨0, by omega⟩) :=
      s3 ⟨0, by omega⟩ (by norm_num) (by rw [ht]; exact hc1off _ hc1O.first_mem)
    rcases lt_or_eq_of_le hit0kL with hlt | heq
    · have hqoff := hQoff it0 hit0 (by omega) hlt
      have hc1D' := hc1D
      rw [← ht] at hc1D'
      obtain ⟨x, hx, hxC⟩ :=
        gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc1D' hst0 (s2 it0 hit0 hqoff)
      rcases List.mem_append.1 hx with hx | hx
      · exact hc1off x hx hxC
      · rw [List.mem_singleton.1 hx] at hxC; exact hqoff hxC
    · have hidx := hit0eq heq
      have hu1' : E.D.Γ.adj (E.qi kL) u1 := by rw [← heq]; exact E.D.Γ.adj_symm hu1
      have hu1wL : u1 ≠ wL := fun h => hno u1 hc1O.last_mem (h ▸ hγ.first_mem)
      have harc := gc_arc_last E hkL hu1' hadjL hwLL hu1wL hidx
      obtain ⟨γt, hγt⟩ := List.head?_eq_some_iff.1 hγ.2.1
      have hnu1 : ¬ side u1 := by
        rcases Nat.lt_or_ge (kL + 1) E.Q.length with hlt | hge
        · have hn : gcNxt E kL = E.qi (kL + 1) := by unfold gcNxt; rw [if_pos hlt]
          have hd : E.Q.drop (kL + 1) = E.qi (kL + 1) :: E.Q.drop (kL + 1 + 1) := by
            rw [gc_qi E hlt]; exact List.drop_eq_getElem_cons hlt
          refine s4 (E.D.ω :: (E.Q.drop (kL + 1 + 1)).reverse)
            (γt ++ (E.Q.take k1 ++ [E.qi k1]).reverse) (gcNxt E kL) (E.qi kL) wL u1 ?_ hu1'
            (hc1off _ hc1O.last_mem) harc
          rw [hP1def, hγt, hn, hd]
          simp
        · have hn : gcNxt E kL = E.D.ω := by unfold gcNxt; rw [if_neg (by omega)]
          have hd : E.Q.drop (kL + 1) = [] := List.drop_eq_nil_of_le (by omega)
          refine s4 [] (γt ++ (E.Q.take k1 ++ [E.qi k1]).reverse) (gcNxt E kL) (E.qi kL) wL u1
            ?_ hu1' (hc1off _ hc1O.last_mem) harc
          rw [hP1def, hγt, hn, hd]
          simp
      have hc1D'' := (gc_old_inducedIn E).isPathFT hc1O
      rw [← ht] at hc1D''
      obtain ⟨x, hx, hxC⟩ := gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc1D'' hst0 hnu1
      exact hc1off x hx hxC
  
  have hthru : ∀ {c : List V} {s0 u : V}, E.old.Γ.IsPathFT c s0 u → s0 ∈ P'.S →
      (∃ x ∈ c, x ∈ γ) → r ∈ c := by
    intro c s0 u hc hs0 ⟨x, hxc, hxγ⟩
    obtain ⟨la, lb, hlab, hpa, -⟩ := hc.exists_split hxc
    have := gc_thru E P' (hγA x hxγ).2 hpa hs0
    rw [hlab]
    rcases List.mem_append.1 this with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ (by simp)
  exact hdisj (hc1A r (hthru hc1O ht0S hit1)) (hc2A r (hthru hc2O ht1S hit2))

 
theorem core_hcE (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hfree : K.NoFree) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    {π' : Pairing (2 * 0 + 2)} (P' : E.old.Linkage π') {k0 iz : ℕ} (hiz : iz < E.Q.length)
    (hz : E.qi iz = z) (hk0 : k0 ≤ iz) {kL : ℕ} {w' : V} (hL : E.Last kL w')
    (hw' : w' ∈ P'.sel ∨ (E.old.Γ.att P'.S w').card ≤ 1) : ¬ E.StrictIn P' w' k0 := by
  rintro ⟨⟨k1, w1, hE1, hG1, hk1⟩, -⟩
  obtain ⟨r, hrL, hr1⟩ : ∃ r, E.anchors P' w' = {r} ∧ E.anchors P' w1 = {r} := by
    rcases hG1 with h | ⟨hns, -, h2, -⟩
    · exact h
    · exfalso
      rcases hw' with h | h
      · exact hns h
      · rw [gc_anchors_nsel E P' hns] at h2; omega
  refine gc_core K Pd E hO A z hA P' hE1 hL.1 hr1 hrL (gc_last_spec E hL) ?_
  intro iz' u' hiz' hz' _
  left
  have := gc_qi_inj E hiz' hiz (hz'.trans hz.symm)
  omega

 
theorem core_hcSE (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hfree : K.NoFree) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    {π' : Pairing (2 * 0 + 2)} (P' : E.old.Linkage π') {k1 : ℕ} {u : V} (hF : E.First 0 k1 u)
    (hu : u ∈ P'.sel ∨ (E.old.Γ.att P'.S u).card ≤ 1) {kL : ℕ} {w' : V} (hL : E.Last kL w')
    (hw' : w' ∈ P'.sel ∨ (E.old.Γ.att P'.S w').card ≤ 1) : ¬ E.SameGroup P' u w' := by
  intro hSG
  obtain ⟨r, hr1, hrL⟩ : ∃ r, E.anchors P' u = {r} ∧ E.anchors P' w' = {r} := by
    rcases hSG with h | ⟨hns, -, h2, -⟩
    · exact h
    · exfalso
      rcases hu with h | h
      · exact hns h
      · rw [gc_anchors_nsel E P' hns] at h2; omega
  refine gc_core K Pd E hO A z hA P' hF.1 hL.1 hr1 hrL (gc_last_spec E hL) ?_
  intro iz' u' _ _ hatt
  obtain ⟨h1, h2⟩ := gc_first_spec E hF iz' u' hatt
  rcases lt_or_eq_of_le h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2 h.symm⟩

end PDisc

end GNW
end Source_DiscL2GeoC

section Source_TorusCylGlueFam
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
theorem exists_family (hMs : M.IsSimple) (hS : S.IsSimple) (hZ : S.cut.IsSphere)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) :
    ∃ A' : Finset D, M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧ CA.LocPos A' ∧
      ∀ C ∈ M.famCycles A', ∃ d ∈ C, CA.Split d := by
  obtain ⟨O, hO⟩ := CD.fam_orient hMs hZ F hF hspan
  have hmem : ∀ d, d ∈ Finset.univ.filter (fun d => Sum.inl d ∈ O) ↔ Sum.inl d ∈ O := fun d => by
    simp
  obtain ⟨hA', hcov, hpos⟩ := CD.fam_count hMs hZ hF hO hmem
  exact ⟨_, hA', hcov, hpos, CD.fam_cycles hMs hZ hF hO hmem hA'⟩

end CylDisc

end GNW.CMap
end Source_TorusCylGlueFam
