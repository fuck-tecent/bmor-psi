import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part039
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part084

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscCor3
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

 

 
def NoCommon {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) (a b : Fin n) : Prop :=
  ∀ u ∈ D.Γ.verts \ L.S, (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg a) →
    (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg b) → False

section relabel

variable {n : ℕ} {D₁ D₂ : PDisc V n} {P₁ P₂ : Pairing n} (L : D₁.Linkage P₁)
    (hΓ : D₂.Γ = D₁.Γ) (hω : D₂.ω = D₁.ω) (e : Fin n ≃ Fin n) (ht : ∀ i, D₂.t i = D₁.t (e i))
    (hP : ∀ i, e (P₂.π i) = P₁.π (e i))

lemma Linkage.relabel_noCommon (a b : Fin n) :
    NoCommon (L.relabel hΓ hω e ht hP) a b ↔ NoCommon L (e a) (e b) := by
  unfold NoCommon
  rw [L.relabel_S hΓ hω e ht hP, seg_relabel hΓ hω e ht, seg_relabel hΓ hω e ht, hΓ]

end relabel

 
noncomputable def Linkage.congrP {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) : D.Linkage P' :=
  L.relabel rfl rfl (Equiv.refl _) (fun _ => rfl) (fun i => by simpa using h i)

lemma Linkage.congrP_path {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) (i : Fin n) : (L.congrP h).path i = L.path i := rfl

lemma Linkage.congrP_S {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) : (L.congrP h).S = L.S :=
  L.relabel_S rfl rfl (Equiv.refl _) (fun _ => rfl) _

lemma Linkage.congrP_isTutte {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) : (L.congrP h).IsTutte ↔ L.IsTutte :=
  L.relabel_isTutte rfl rfl (Equiv.refl _) (fun _ => rfl) _

lemma Linkage.congrP_ctrl {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) (c : Fin n) : (L.congrP h).Ctrl c ↔ L.Ctrl c :=
  L.relabel_ctrl rfl rfl (Equiv.refl _) (fun _ => rfl) _ c

lemma Linkage.congrP_noCommon {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) (a b : Fin n) : NoCommon (L.congrP h) a b ↔ NoCommon L a b :=
  L.relabel_noCommon rfl rfl (Equiv.refl _) (fun _ => rfl) _ a b

 
lemma noCommon_of_path {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) (i : Fin n)
    {a c : Fin n} (hac : a < c) (hpath : D.Γ.IsPathFT (L.path i) (D.t a) (D.t c))
    {j j' : Fin n} (hj : a ≤ j ∧ j < c) (hj' : c ≤ j' ∨ j' < a) : NoCommon L j j' := by
  intro u hu ⟨w, hw, hwj⟩ ⟨w', hw', hwj'⟩
  have hwS := D.Γ.not_mem_of_mem_comp hw
  have hw'S := D.Γ.not_mem_of_mem_comp hw'
  have hnot : ∀ z, z ∉ L.S → z ∉ L.path i := fun z hz hzi =>
    hz (Finset.mem_insert_of_mem (L.mem_sel_of_mem hzi))
  refine seg_separate D hac hpath (L.avoid i) hj hj' hwj hwj' (hnot w hwS) (hnot w' hw'S) ?_
  have hr := D.Γ.reachIn_of_mem_comp hw hw'
  refine PGraph.reachIn_mono _ ?_ hr
  intro z hz
  have hzS := D.Γ.not_mem_of_mem_comp hz
  refine ⟨D.Γ.mem_verts_of_mem_comp hz, fun h => hzS ?_, hnot z hzS⟩
  rw [h]; exact Finset.mem_insert_self _ _

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

 
lemma c3_first_split (p : V → Prop) : ∀ (l : List V), (∃ x ∈ l, p x) →
    ∃ l1 a l2, l = l1 ++ a :: l2 ∧ p a ∧ ∀ x ∈ l1, ¬ p x
  | [], h => by simp at h
  | b :: t, h => by
    by_cases hb : p b
    · exact ⟨[], b, t, rfl, hb, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx hb
      · obtain ⟨l1, a, l2, rfl, ha, h1⟩ := c3_first_split p t ⟨x, hx, hpx⟩
        refine ⟨b :: l1, a, l2, rfl, ha, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact h1 y hy

 
lemma c3_chain_prop (G : PGraph V) (p q : V → Prop)
    (hstep : ∀ a b, p a → q a → q b → G.adj a b → p b) :
    ∀ (l : List V) (x : V), (x :: l).IsChain G.adj → p x → (∀ z ∈ x :: l, q z) →
      ∀ z ∈ x :: l, p z
  | [], x, _, hx, _, z, hz => by
    rw [List.mem_singleton.1 hz]; exact hx
  | b :: t, x, hc, hx, hq, z, hz => by
    rw [List.isChain_cons_cons] at hc
    have hb : p b := hstep x b hx (hq x (by simp)) (hq b (by simp)) hc.1
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · exact c3_chain_prop G p q hstep t b hc.2 hb (fun w hw => hq w (List.mem_cons_of_mem _ hw)) z hz

 

lemma sep_of_noCommon {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π') (c : Fin m)
    (hc : (c : ℕ) + 1 < m) (hNC : NoCommon P' ⟨m - 1, by have := E.hm; omega⟩ c)
    {a b : Fin m} (hac : a ≤ c) (hcb : c < b) {R : List V}
    (hR : E.old.Γ.IsPathFT R (E.old.t a) (E.old.t b)) (hRω : E.D.ω ∉ R) :
    ∀ x ∈ E.D.seg (Fin.castLE (by omega) c), x ∉ P'.sel →
      ¬ E.D.ReachOff {z | z ∈ P'.sel} x (E.D.t ⟨m, by omega⟩) := by
  intro x hx hxs hr
  have hR' : E.D.Γ.IsPathFT R (E.D.t (Fin.castLE (by omega) a)) (E.D.t (Fin.castLE (by omega) b)) :=
    PGraph.IsPathFT.of_restrict hR
  have hRL : ∀ y ∈ R, y ∈ E.Lset := by
    intro y hy
    have hW : y ∈ E.W := hR.mem_verts hy
    rcases Finset.mem_insert.1 hW with h | h
    · exact absurd (h ▸ hy) hRω
    · exact h
  have hsepR : ∀ y ∈ E.D.seg ⟨m, by omega⟩, x ∉ R → y ∉ R → ¬ E.D.ReachOff {z | z ∈ R} x y := by
    intro y hy hxR hyR
    refine seg_separate E.D (a := Fin.castLE (by omega) a) (c := Fin.castLE (by omega) b)
      (Fin.mk_lt_mk.2 (lt_of_le_of_lt hac hcb)) hR' hRω (j := Fin.castLE (by omega) c)
      (j' := ⟨m, by omega⟩) ⟨Fin.mk_le_mk.2 hac, Fin.mk_lt_mk.2 hcb⟩
      (Or.inl (Fin.mk_le_mk.2 (Nat.le_of_lt b.isLt))) hx hy hxR hyR
  have hxv : x ∈ E.D.Γ.verts := by
    obtain ⟨-, k, rfl⟩ := hx
    exact E.D.Γ.adj_mem (E.D.Γ.dartSeq_adj (E.D.Γ.adj_symm (E.D.t_adj _)) k)
  have hxω : x ≠ E.D.ω := hx.1
  obtain ⟨l, hl, hlA⟩ := E.D.Γ.exists_isPathFT_of_reachIn hr hxv ⟨hxv, hxω, hxs⟩
  have htm : E.D.t ⟨m, by omega⟩ ∈ E.Q := E.hQ.first_mem
  obtain ⟨l1, y, l2, hsplit, hyQ, hl1⟩ :=
    c3_first_split (fun z => z ∈ E.Q) l ⟨_, hl.last_mem, htm⟩
  rw [hsplit] at hl hlA
  have hpre := hl.split.1
  have hyseg : y ∈ E.D.seg ⟨m, by omega⟩ := (E.mem_seg_m).2 hyQ
  have hq : ∀ z ∈ l1, z ∉ E.Q ∧ z ≠ E.D.ω :=
    fun z hz => ⟨hl1 z hz, (hlA z (List.mem_append_left _ hz)).2.1⟩
  cases l1 with
  | nil =>
    
    have hyx : y = x := by have := hpre.2.1; simpa using this
    rw [hyx] at hyQ hyseg
    exact hsepR x hyseg (fun h => E.Lset_not_Q (hRL x h) hyQ) (fun h => E.Lset_not_Q (hRL x h) hyQ)
      (PGraph.reachIn_refl _ _ _)
  | cons x0 l1' =>
    have hx0 : x0 = x := by have := hpre.2.1; simpa using this
    subst hx0
    have hch : (x0 :: l1').IsChain E.D.Γ.adj :=
      hpre.1.isChain.subsegment (List.prefix_append _ _).isInfix
    by_cases hxL : x0 ∈ E.Lset
    · have hallL : ∀ z ∈ x0 :: l1', z ∈ E.Lset := by
        refine c3_chain_prop E.D.Γ (fun z => z ∈ E.Lset) (fun z => z ∉ E.Q ∧ z ≠ E.D.ω) ?_ l1' x0
          hch hxL hq
        intro u v hu _ hv huv
        rcases E.Lset_adj hu huv with h | h | h
        · exact h
        · exact absurd h hv.1
        · exact absurd h hv.2
      obtain ⟨zl, hzl⟩ : ∃ zl, (x0 :: l1').getLast? = some zl :=
        ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have hzlm : zl ∈ x0 :: l1' := List.mem_of_getLast? hzl
      have hadj : E.D.Γ.adj zl y := by
        have := hpre.1.isChain
        obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.1 hzl
        rw [hs] at this
        exact (List.isChain_append.1 this).2.2 zl (by simp) y (by simp)
      obtain ⟨k, hk, hky⟩ := (E.mem_Q).1 hyQ
      have hzseg : zl ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ :=
        E.mem_old_seg_of_adj (hallL zl hzlm) hk (hky ▸ E.D.Γ.adj_symm hadj)
      have hxold : x0 ∈ E.old.seg c :=
        E.D.sub_seg_lt E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W
          E.bx_hcon (Finset.mem_insert_of_mem hxL) (Fin.castLE (by omega) c) (by simpa using hc) hx
      have hxS : x0 ∈ E.old.Γ.verts \ P'.S := (E.bx_W_sdiff_S P').2 ⟨hxL, hxs⟩
      have hzcomp : zl ∈ E.old.Γ.comp P'.S x0 := by
        rw [E.mem_old_comp P' hxL hxs]
        refine ⟨hallL zl hzlm, fun h => (hlA zl (List.mem_append_left _ hzlm)).2.2 h, ?_⟩
        have hpath : E.D.Γ.IsPathFT (x0 :: l1') x0 zl :=
          ⟨hpre.1.subsegment (List.prefix_append _ _).isInfix (by simp), rfl, hzl⟩
        exact hpath.reachIn (fun z hz => ⟨hallL z hz,
          fun h => (hlA z (List.mem_append_left _ hz)).2.2 h⟩)
      exact hNC x0 hxS ⟨zl, hzcomp, hzseg⟩ ⟨x0, E.old.Γ.mem_comp_self hxS, hxold⟩
    · have hnotL : ∀ z ∈ x0 :: l1', z ∉ E.Lset := by
        refine c3_chain_prop E.D.Γ (fun z => z ∉ E.Lset) (fun z => z ∉ E.Q ∧ z ≠ E.D.ω) ?_ l1' x0
          hch hxL hq
        intro u v hu hu' _ huv hvL
        rcases E.Lset_adj hvL (E.D.Γ.adj_symm huv) with h | h | h
        · exact hu h
        · exact hu'.1 h
        · exact hu'.2 h
      have hyR : y ∉ R := fun h => E.Lset_not_Q (hRL y h) hyQ
      refine hsepR y hyseg (fun h => hnotL x0 (by simp) (hRL x0 h)) hyR ?_
      refine hpre.reachIn ?_
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact ⟨(hlA z (List.mem_append_left _ hz)).1, (hlA z (List.mem_append_left _ hz)).2.1,
          fun h => hnotL z hz (hRL z h)⟩
      · rw [List.mem_singleton.1 hz]
        exact ⟨hl.mem_verts (by simp), fun h => E.hQω (h ▸ hyQ), hyR⟩

end PDisc

end GNW
end Source_DiscCor3

section Source_TorusFiveDiscWPaths
open Classical

namespace GNW.Five

open GNW

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

 
lemma wp_term_mem {V : Type*} {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P)
    (i k : Fin n) (h : D.t k ∈ L.path i) : k = i ∨ k = P.π i := by
  by_contra hc
  push Not at hc
  have hd := L.disj i k hc.1 hc.2
  have hk : D.t k ∈ L.path k := List.mem_of_mem_head? (L.isPath k).2.1
  exact hd h hk

 
lemma wp_mem_S {V : Type*} {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {x : V}
    (hx : x ∈ L.S) : x = D.ω ∨ ∃ i, x ∈ L.path i := by
  unfold PDisc.Linkage.S at hx
  rcases Finset.mem_insert.1 hx with h | h
  · exact Or.inl h
  · unfold PDisc.Linkage.sel at h
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Or.inr ⟨i, List.mem_toFinset.1 hi⟩

 
lemma wl_single {V : Type*} {l : List V} {x : V} (hn : l.Nodup) (hh : l.head? = some x)
    (hl : l.getLast? = some x) : l = [x] := by
  cases l with
  | nil => simp at hh
  | cons y rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil => rfl
    | cons z rest' =>
      exfalso
      rw [List.getLast?_cons_cons] at hl
      exact (List.nodup_cons.1 hn).1 (List.mem_of_mem_getLast? hl)

namespace RowGraph.JDisc

variable {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge} (JD : JDisc Fr JR)

 
lemma wp_inner_of {v : Rg.X} (hv : v ∈ JD.D.Γ.verts) (hω : v ≠ JD.D.ω)
    (hterm : ∀ k, JD.D.t k ≠ v) : JR.Inner v := by
  have hterm' : ∀ x, (∃ j < JD.Sh.nT, JD.Sh.term j = x) → x ≠ v := by
    rintro x ⟨j, hj, rfl⟩ e
    exact hterm ⟨j, hj⟩ (by rw [JD.t_eq]; exact e)
  have hvR : v ∈ JD.Sh.R := by
    rw [JD.verts, Finset.mem_insert] at hv
    rcases hv with h | h
    · exact absurd h hω
    · exact h
  rcases (JD.mem_R v).1 hvR with ⟨hbe, rfl⟩ | ⟨hte, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd rfl (hterm' _ (JD.Sh.term_eb hbe))
  · exact absurd rfl (hterm' _ (JD.Sh.term_et hte))
  · have hpr := JR.hp _ h1 h2
    have hqr := JR.hq _ h1 h2
    have h1' : JD.Sh.r₁ ≤ Rg.row v := by rw [JD.r₁_eq]; exact h1
    have h2' : Rg.row v < JD.Sh.r₁ + JD.Sh.h := by rw [JD.r₁_eq, JD.h_eq]; exact h2
    have e3 : Rg.dist (JR.p (Rg.row v)) v ≠ 0 := by
      intro h0
      have := eq_of_dist hpr h0
      obtain ⟨k, hk, hkt⟩ := JD.Sh.term_p h1' h2'
      rw [JD.p_eq] at hkt
      exact hterm' _ ⟨k, hk, hkt⟩ this
    have e4 : Rg.dist v (JR.q (Rg.row v)) ≠ 0 := by
      intro h0
      have := eq_of_dist hqr.symm h0
      obtain ⟨k, hk, hkt⟩ := JD.Sh.term_q h1' h2'
      rw [JD.q_eq] at hkt
      exact hterm' _ ⟨k, hk, hkt⟩ this.symm
    exact ⟨h1, h2, by omega, by omega⟩

 
lemma wl_inner_not_term {u : Rg.X} (hu : JR.Inner u) (k : Fin JD.Sh.nT) : JD.D.t k ≠ u := by
  intro e
  have hb := JD.Sh.bN_le
  have ht := JD.Sh.tN_le
  have hnT := JD.Sh.wc_nT
  have hh := JD.h_eq
  have hkN := k.isLt
  obtain ⟨h1, h2, h3, h4⟩ := hu
  by_cases hk1 : JD.Sh.bN ≤ k.val ∧ k.val < JD.Sh.bN + JD.Sh.h
  · set d := k.val - JD.Sh.bN with hd
    have hk : k = ⟨JD.Sh.bN + d, by omega⟩ := Fin.ext (show k.val = JD.Sh.bN + d by omega)
    rw [hk, JD.wc_t_p (by omega)] at e
    have hr : Rg.row u = JR.r₁ + d := by rw [← e]; exact JR.hp _ (by omega) (by omega)
    rw [hr, ← e, dist_self] at h3
    omega
  · by_cases hk2 : JD.Sh.bN + JD.Sh.h + JD.Sh.tN ≤ k.val
    · set d := JD.Sh.nT - 1 - k.val with hd
      have hk : k = ⟨JD.Sh.nT - 1 - d, by omega⟩ :=
        Fin.ext (show k.val = JD.Sh.nT - 1 - d by omega)
      rw [hk, JD.wc_t_q (by omega)] at e
      have hr : Rg.row u = JR.r₁ + d := by rw [← e]; exact JR.hq _ (by omega) (by omega)
      rw [hr, ← e, dist_self] at h4
      omega
    · rcases (show k.val < JD.Sh.bN ∨ k.val = JD.Sh.bN + JD.Sh.h by omega) with hk3 | hk3
      · have hb1 : JD.Sh.bN = 1 := by omega
        have hk : k = ⟨0, by omega⟩ := Fin.ext (show k.val = 0 by omega)
        rw [hk, JD.t_eq, JD.Sh.wc_term_eb hb1] at e
        have := JD.Sh.heb
        rw [e, JD.r₁_eq] at this
        omega
      · have ht1 : JD.Sh.tN = 1 := by omega
        have hk : k = ⟨JD.Sh.bN + JD.Sh.h, by omega⟩ := Fin.ext hk3
        rw [hk, JD.t_eq, JD.Sh.wc_term_et ht1] at e
        have := JD.Sh.het
        rw [e, JD.r₁_eq, JD.h_eq] at this
        omega

variable {j : Fin JD.Sh.nT} {p : ℕ} (hp : JD.D.SplitOK j p) {Q : Pairing (JD.Sh.nT + 1)}
  (L : (JD.D.splitEnd j p hp).Linkage Q)

 
lemma wp_not_both (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    ¬ (some (JD.D.t j) ∈ L.path i ∧ none ∈ L.path i) := by
  rintro ⟨hA, hB⟩
  have hA' : (JD.D.splitEnd j p hp).t (Fin.castSucc j) ∈ L.path i := by
    rw [PDisc.splitEnd_t, PDisc.splitT_castSucc]; exact hA
  have hB' : (JD.D.splitEnd j p hp).t j.succ ∈ L.path i := by
    rw [PDisc.splitEnd_t, PDisc.splitT_succ]; exact hB
  have hne := PDisc.castSucc_ne_succ_sp (j := j)
  rcases wp_term_mem L i _ hA' with h1 | h1 <;> rcases wp_term_mem L i _ hB' with h2 | h2
  · exact hne (h1.trans h2.symm)
  · exact hQ (by rw [h1, h2])
  · exact hQ (by rw [h2, h1, Q.invol])
  · exact hne (h1.trans h2.symm)

 
theorem wp_isPathFT (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    JD.D.Γ.IsPathFT ((L.path i).map (JD.D.splitProj j)) (JD.D.t (PDisc.splitIdx j i))
      (JD.D.t (PDisc.splitIdx j (Q.π i))) := by
  have h := PDisc.splitEnd_isPathFT_proj hp (L.isPath i) (JD.wp_not_both hp L hQ i)
  rwa [PDisc.splitEnd_t, PDisc.splitT_proj, PDisc.splitT_proj] at h

 
lemma wp_ne_ω (i : Fin (JD.Sh.nT + 1)) :
    ∀ x ∈ (L.path i).map (JD.D.splitProj j), x ≠ JD.D.ω := by
  intro x hx e
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := PDisc.splitProj_eq_ω e
  subst this
  exact L.avoid i hy

 
lemma wp_mem_R' (i : Fin (JD.Sh.nT + 1)) :
    ∀ y ∈ L.path i, JD.D.splitProj j y ∈ JD.Sh.R := by
  intro y hy
  have hv : y ∈ (JD.D.splitEnd j p hp).Γ.verts := (L.isPath i).1.2.2.2 y hy
  rw [PDisc.splitEnd_verts, Finset.mem_insertNone] at hv
  have hD : JD.D.splitProj j y ∈ JD.D.Γ.verts := by
    cases y with
    | none => exact JD.D.Γ.adj_mem' (JD.D.t_adj j)
    | some v => exact hv v rfl
  have hne : JD.D.splitProj j y ≠ JD.D.ω := fun e => by
    have := PDisc.splitProj_eq_ω e
    subst this
    exact L.avoid i hy
  rw [JD.verts, Finset.mem_insert] at hD
  rcases hD with h | h
  · exact absurd h hne
  · exact h

 
lemma wp_mem_R (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    ∀ x ∈ (L.path i).map (JD.D.splitProj j), x ∈ JD.Sh.R := by
  intro x hx
  have hv := (JD.wp_isPathFT hp L hQ i).1.2.2.2 x hx
  rw [JD.verts, Finset.mem_insert] at hv
  rcases hv with h | h
  · exact absurd h (JD.wp_ne_ω hp L i x hx)
  · exact h

 
lemma wp_term (i : Fin (JD.Sh.nT + 1)) (k : Fin JD.Sh.nT)
    (hk : JD.D.t k ∈ (L.path i).map (JD.D.splitProj j)) :
    JD.D.t k = JD.D.t (PDisc.splitIdx j i) ∨ JD.D.t k = JD.D.t (PDisc.splitIdx j (Q.π i)) := by
  obtain ⟨y, hy, hyk⟩ := List.mem_map.1 hk
  
  obtain ⟨k', hk'⟩ : ∃ k', (JD.D.splitEnd j p hp).t k' = y := by
    by_cases hkj : k = j
    · subst hkj
      rcases PDisc.splitProj_eq_t_iff.1 hyk with rfl | rfl
      · exact ⟨k.succ, by rw [PDisc.splitEnd_t, PDisc.splitT_succ]⟩
      · exact ⟨Fin.castSucc k, by rw [PDisc.splitEnd_t, PDisc.splitT_castSucc]⟩
    · have hne : JD.D.t k ≠ JD.D.t j := fun e => hkj (JD.D.t_inj e)
      have hy' := PDisc.splitProj_eq_some hyk hne
      obtain ⟨k', hk'⟩ := PDisc.ws_t_of_old (D := JD.D) (j := j) k
      exact ⟨k', by rw [PDisc.splitEnd_t, hk', hy']⟩
  rw [← hk'] at hy
  rcases wp_term_mem L i k' hy with rfl | rfl
  · left
    rw [← hyk, ← hk', PDisc.splitEnd_t, PDisc.splitT_proj]
  · right
    rw [← hyk, ← hk', PDisc.splitEnd_t, PDisc.splitT_proj]

 
theorem wp_inner (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    ∀ x ∈ (L.path i).map (JD.D.splitProj j), x ≠ JD.D.t (PDisc.splitIdx j i) →
      x ≠ JD.D.t (PDisc.splitIdx j (Q.π i)) → JR.Inner x := by
  intro x hx h1 h2
  have hv := (JD.wp_isPathFT hp L hQ i).1.2.2.2 x hx
  refine JD.wp_inner_of hv (JD.wp_ne_ω hp L i x hx) fun k e => ?_
  rcases JD.wp_term hp L i k (e ▸ hx) with h | h
  · exact h1 (e ▸ h)
  · exact h2 (e ▸ h)

 
theorem wp_chainG (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    (((L.path i).map (JD.D.splitProj j)).map Fr.proj).IsChain G.Adj := by
  set l := (L.path i).map (JD.D.splitProj j) with hl
  have hP := (JD.wp_isPathFT hp L hQ i).1
  have hR := JD.wp_mem_R hp L hQ i
  rw [List.isChain_iff_getElem]
  intro k hk
  rw [List.length_map] at hk
  simp only [List.getElem_map]
  have hc := (List.isChain_iff_getElem.1 hP.2.1) k hk
  have ha := hR (l[k]'(by omega)) (List.getElem_mem _)
  have hb := hR (l[k + 1]'hk) (List.getElem_mem _)
  exact Fr.proj_adj _ _ ((JD.adj _ _ ha hb).1 hc)

 
theorem wp_cover (hcov : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j)) :
    ∀ v ∈ JD.D.Γ.verts, v ≠ JD.D.ω → ∃ i, v ∈ (L.path i).map (JD.D.splitProj j) := by
  intro v hv hω
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hcov v hv)
  rcases wp_mem_S L hx with h | ⟨i, hi⟩
  · exact absurd (by rw [h]; rfl) hω
  · exact ⟨i, List.mem_map.2 ⟨x, hi, rfl⟩⟩

 
theorem wp_cover_inner (hcov : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j)) {z : Rg.X}
    (hz : JR.Inner z) : ∃ i, z ∈ (L.path i).map (JD.D.splitProj j) := by
  have hR : z ∈ JD.Sh.R := JD.wc_seg_R ⟨hz.1, hz.2.1, hz.2.2.1.le, hz.2.2.2.le⟩
  have hv : z ∈ JD.D.Γ.verts := by rw [JD.verts]; exact Finset.mem_insert_of_mem hR
  exact JD.wp_cover hp L hcov z hv fun e => JD.ω_not (e ▸ hR)

end RowGraph.JDisc

end GNW.Five
end Source_TorusFiveDiscWPaths

section Source_DiscCor3Arith
open Classical

namespace GNW

namespace C3

 
abbrev sfold (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) : Pairing (2 * K) :=
  Pairing.stripFold K 0 0 (Nat.zero_le 1) (Nat.zero_le 1) s e hs hse heK

 

 
private lemma stripNat_cases (K e1 j : ℕ) :
    (j < K ∧ stripNat K e1 j = 2 * K + e1 - 1 - j) ∨
    (K ≤ j ∧ j < K + e1 ∧ stripNat K e1 j = j) ∨
    (K + e1 ≤ j ∧ j < 2 * K + e1 ∧ stripNat K e1 j = 2 * K + e1 - 1 - j) ∨
    (2 * K + e1 ≤ j ∧ stripNat K e1 j = j) := by
  unfold stripNat
  split_ifs <;> omega

 
private lemma stripFoldNat_cases (K e1 s e j : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) :
    (j + 1 = s ∧ stripFoldNat K e1 s e j = s) ∨
    (j = s ∧ stripFoldNat K e1 s e j = s - 1) ∨
    (s + 1 ≤ j ∧ j + 1 ≤ e ∧ stripFoldNat K e1 s e j = 2 * K + e1 + 1 - j) ∨
    (j + e = 2 * K + e1 + 1 ∧ stripFoldNat K e1 s e j = 2 * K + e1 - e) ∨
    (j + e = 2 * K + e1 ∧ stripFoldNat K e1 s e j = 2 * K + e1 - e + 1) ∨
    (2 * K + e1 + 2 ≤ j + e ∧ j + s ≤ 2 * K + e1 ∧
      stripFoldNat K e1 s e j = 2 * K + e1 + 1 - j) ∨
    ((j + 2 ≤ s ∨ (e ≤ j ∧ j + e < 2 * K + e1) ∨ 2 * K + e1 < j + s) ∧
      stripFoldNat K e1 s e j = stripNat K e1 j) := by
  unfold stripFoldNat
  split_ifs
  all_goals first
    | exact Or.inl ⟨by omega, rfl⟩
    | exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))))

private lemma directNat_eq (k j : ℕ) : directNat k j = 2 * k - 1 - j := rfl

private lemma mod_cases_two (x m : ℕ) (h : x < 2 * m) :
    (x < m ∧ x % m = x) ∨ (m ≤ x ∧ x % m = x - m) := by
  by_cases hx : x < m
  · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

 
private def extNat (m : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < m then f x else if x = m then m + 1 else m

private lemma extNat_cases (m : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (x < m ∧ extNat m f x = f x) ∨ (x = m ∧ extNat m f x = m + 1) ∨
    (m < x ∧ extNat m f x = m) := by
  unfold extNat
  split_ifs <;> omega

private lemma extendLast_val {m : ℕ} (P : Pairing m) (f : ℕ → ℕ)
    (hf : ∀ i : Fin m, (P.π i : ℕ) = f i) (i : Fin (m + 2)) :
    (P.extendLast.π i : ℕ) = extNat m f i := by
  unfold extNat
  split_ifs with h h'
  · rw [← hf ⟨i, h⟩]
    simp [Pairing.extendLast, h]
  · simp [Pairing.extendLast, h']
  · simp [Pairing.extendLast, h, h']

 
private lemma rot_val {n : ℕ} (P : Pairing n) (k j : Fin n) (f : ℕ → ℕ) (x c y : ℕ)
    (hf : ∀ i : Fin n, (P.π i : ℕ) = f i) (hx : (j : ℕ) = x) (hk : (k : ℕ) = c) (hy : y < n)
    (h : ∀ a b : ℕ, a < n → b < n → x < n → (a = x + c ∨ a + n = x + c) →
      (b = y + c ∨ b + n = y + c) → f a = b) :
    ((P.rotate k).π j : ℕ) = y := by
  have e : (P.rotate k).π j = ⟨y, hy⟩ := by
    rw [Pairing.rotate_π_eq_iff, Fin.ext_iff, hf]
    have h1 := Pairing.rot_val_cases k j
    have h2 := Pairing.rot_val_cases k ⟨y, hy⟩
    have hj := j.isLt
    dsimp only at h2
    exact h _ _ (Fin.isLt _) (Fin.isLt _) (by omega) (by omega) (by omega)
  rw [e]

private lemma rot_eq {n : ℕ} (P Q : Pairing n) (k j : Fin n) (f g : ℕ → ℕ) (x c : ℕ)
    (hf : ∀ i : Fin n, (P.π i : ℕ) = f i) (hg : (Q.π j : ℕ) = g x) (hx : (j : ℕ) = x)
    (hk : (k : ℕ) = c)
    (h : ∀ a b : ℕ, a < n → b < n → x < n → g x < n → (a = x + c ∨ a + n = x + c) →
      (b = g x + c ∨ b + n = g x + c) → f a = b) :
    (P.rotate k).π j = Q.π j := by
  have hy : g x < n := by rw [← hg]; exact (Q.π j).isLt
  apply Fin.ext
  rw [hg]
  exact rot_val P k j f x c (g x) hf hx hk hy (fun a b ha hb hx' => h a b ha hb hx' hy)

 

lemma strip00_π (K : ℕ) (j : Fin (2 * K)) :
    (Pairing.strip K 0 0 (Nat.zero_le 1) (Nat.zero_le 1)).π j = (Pairing.direct K).π j := by
  apply Fin.ext
  show stripNat K 0 j = directNat K j
  have hj := j.isLt
  have h1 := stripNat_cases K 0 j
  have h2 := directNat_eq K j
  omega

lemma sfold_full_π (K : ℕ) (hK : 2 ≤ K) (j : Fin (2 * K)) :
    (sfold K 1 K le_rfl (by omega) le_rfl).π j = (Pairing.fold K hK).π j := by
  apply Fin.ext
  show stripFoldNat K 0 1 K j = foldNat K j
  have hj := j.isLt
  have h1 := stripFoldNat_cases K 0 1 K j le_rfl (by omega) le_rfl
  have h2 := stripNat_cases K 0 j
  unfold foldNat
  split_ifs <;> omega

 

lemma rot1_direct_π (K' : ℕ) (hK : 1 ≤ K') (j : Fin (2 * K' + 2)) :
    ((Pairing.direct (K' + 1)).rotate ⟨1, by omega⟩).π j =
      ((Pairing.direct K').extendLast).π j := by
  refine rot_eq _ _ _ _ (directNat (K' + 1)) (extNat (2 * K') (directNat K')) (j : ℕ) 1
    ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · refine extendLast_val _ _ ?_ j
    intro i; rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have h3 := extNat_cases (2 * K') (directNat K') j
    have h4 := directNat_eq (K' + 1) a
    have h5 := directNat_eq K' j
    omega

lemma rot1_sfold_π (K' s e : ℕ) (hs : 2 ≤ s) (hse : s < e) (heK : e ≤ K' + 1)
    (j : Fin (2 * K' + 2)) :
    ((sfold (K' + 1) s e (by omega) hse heK).rotate ⟨1, by omega⟩).π j =
      ((sfold K' (s - 1) (e - 1) (by omega) (by omega) (by omega)).extendLast).π j := by
  refine rot_eq _ _ _ _ (stripFoldNat (K' + 1) 0 s e)
    (extNat (2 * K') (stripFoldNat K' 0 (s - 1) (e - 1))) (j : ℕ) 1 ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · refine extendLast_val _ _ ?_ j
    intro i; rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have A := stripFoldNat_cases (K' + 1) 0 s e a (by omega) hse heK
    have B := stripNat_cases (K' + 1) 0 a
    have C := stripFoldNat_cases K' 0 (s - 1) (e - 1) j (by omega) (by omega) (by omega)
    have D := stripNat_cases K' 0 j
    have E := extNat_cases (2 * K') (stripFoldNat K' 0 (s - 1) (e - 1)) j
    omega

lemma rot1_inBlock (K' s e : ℕ) (hs : 2 ≤ s) (hse : s < e) (heK : e ≤ K' + 1) (j : ℕ)
    (hj : j < 2 * K') :
    InBlock (K' + 1) 0 s e ((j + 1) % (2 * K' + 2)) ↔ InBlock K' 0 (s - 1) (e - 1) j := by
  rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 * K' + 2)]
  unfold InBlock
  constructor <;> intro h <;> omega

 
lemma outer_notInBlock (K s e : ℕ) (hs : 2 ≤ s) (hse : s < e) (heK : e ≤ K) :
    ¬ InBlock K 0 s e (2 * K - 1) ∧ ¬ InBlock K 0 s e 0 := by
  unfold InBlock
  constructor <;> omega

 

lemma rotK_direct_π (K : ℕ) (hK : 1 ≤ K) (j : Fin (2 * K)) :
    ((Pairing.direct K).rotate ⟨K, by omega⟩).π j = (Pairing.direct K).π j := by
  refine rot_eq _ _ _ _ (directNat K) (directNat K) (j : ℕ) K ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have h3 := directNat_eq K a
    have h4 := directNat_eq K j
    omega

lemma rotK_sfold_π (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : Fin (2 * K)) :
    ((sfold K s e hs hse heK).rotate ⟨K, by omega⟩).π j =
      (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π j := by
  refine rot_eq _ _ _ _ (stripFoldNat K 0 s e) (stripFoldNat K 0 (K + 1 - e) (K + 1 - s))
    (j : ℕ) K ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have A := stripFoldNat_cases K 0 s e a hs hse heK
    have B := stripNat_cases K 0 a
    have C := stripFoldNat_cases K 0 (K + 1 - e) (K + 1 - s) j (by omega) (by omega) (by omega)
    have D := stripNat_cases K 0 j
    omega

lemma rotK_inBlock (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : ℕ) (hj : j < 2 * K) :
    InBlock K 0 s e ((j + K) % (2 * K)) ↔ InBlock K 0 (K + 1 - e) (K + 1 - s) j := by
  rcases mod_cases_two (j + K) (2 * K) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h2] <;> unfold InBlock <;> constructor <;> intro h <;> omega

 

lemma strip_sT (K e1 : ℕ) (he1 : e1 ≤ 1) :
    (Pairing.strip K e1 1 he1 le_rfl).π ⟨2 * K + e1, by omega⟩ = ⟨2 * K + e1, by omega⟩ := by
  apply Fin.ext
  show stripNat K e1 (2 * K + e1) = 2 * K + e1
  have h1 := stripNat_cases K e1 (2 * K + e1)
  omega

lemma sfold_sT (K e1 s e : ℕ) (he1 : e1 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) :
    (Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).π ⟨2 * K + e1, by omega⟩ =
      ⟨2 * K + e1, by omega⟩ := by
  apply Fin.ext
  show stripFoldNat K e1 s e (2 * K + e1) = 2 * K + e1
  have A := stripFoldNat_cases K e1 s e (2 * K + e1) hs hse heK
  have B := stripNat_cases K e1 (2 * K + e1)
  omega

lemma strip_dropT_π (K e1 : ℕ) (he1 : e1 ≤ 1) (j : Fin (2 * K + e1)) :
    ((Pairing.strip K e1 1 he1 le_rfl).dropSelf (strip_sT K e1 he1)).π j =
      (Pairing.strip K e1 0 he1 (Nat.zero_le 1)).π j :=
  Fin.ext rfl

lemma sfold_dropT_π (K e1 s e : ℕ) (he1 : e1 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (j : Fin (2 * K + e1)) :
    ((Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).dropSelf
        (sfold_sT K e1 s e he1 hs hse heK)).π j =
      (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK).π j :=
  Fin.ext rfl

 

lemma strip_sB (K : ℕ) (hK : 1 ≤ K) :
    ((Pairing.strip K 1 0 le_rfl (Nat.zero_le 1)).rotate ⟨K + 1, by omega⟩).π ⟨2 * K, by omega⟩ =
      ⟨2 * K, by omega⟩ := by
  apply Fin.ext
  refine rot_val _ _ _ (stripNat K 1) (2 * K) (K + 1) (2 * K) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · omega
  · intro a b ha hb hx h1 h2
    have h3 := stripNat_cases K 1 a
    omega

lemma sfold_sB (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) :
    ((Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).rotate
        ⟨K + 1, by omega⟩).π ⟨2 * K, by omega⟩ = ⟨2 * K, by omega⟩ := by
  apply Fin.ext
  refine rot_val _ _ _ (stripFoldNat K 1 s e) (2 * K) (K + 1) (2 * K) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · omega
  · intro a b ha hb hx h1 h2
    have A := stripFoldNat_cases K 1 s e a hs hse heK
    have B := stripNat_cases K 1 a
    omega

lemma strip_dropB_π (K : ℕ) (hK : 1 ≤ K) (j : Fin (2 * K)) :
    (((Pairing.strip K 1 0 le_rfl (Nat.zero_le 1)).rotate ⟨K + 1, by omega⟩).dropSelf
        (strip_sB K hK)).π j = (Pairing.direct K).π j := by
  apply Fin.ext
  refine (Pairing.dropSelf_π _ _ j).trans ?_
  have hj := j.isLt
  have h0 := directNat_eq K j
  refine rot_val _ _ _ (stripNat K 1) (j : ℕ) (K + 1) (directNat K j) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · omega
  · intro a b ha hb hx h1 h2
    have h3 := stripNat_cases K 1 a
    omega

lemma sfold_dropB_π (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : Fin (2 * K)) :
    (((Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).rotate
        ⟨K + 1, by omega⟩).dropSelf (sfold_sB K s e hs hse heK)).π j =
      (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π j := by
  apply Fin.ext
  refine (Pairing.dropSelf_π _ _ j).trans ?_
  have hj := j.isLt
  have C := stripFoldNat_cases K 0 (K + 1 - e) (K + 1 - s) j (by omega) (by omega) (by omega)
  have D := stripNat_cases K 0 j
  refine rot_val _ _ _ (stripFoldNat K 1 s e) (j : ℕ) (K + 1)
    (stripFoldNat K 0 (K + 1 - e) (K + 1 - s) j) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · generalize stripFoldNat K 0 (K + 1 - e) (K + 1 - s) (j : ℕ) = v3 at C ⊢
    generalize stripNat K 0 (j : ℕ) = v4 at C D
    omega
  · intro a b ha hb hx h1 h2
    have A := stripFoldNat_cases K 1 s e a hs hse heK
    have B := stripNat_cases K 1 a
    generalize stripFoldNat K 1 s e a = v1 at A ⊢
    generalize stripNat K 1 a = v2 at A B
    generalize stripFoldNat K 0 (K + 1 - e) (K + 1 - s) (j : ℕ) = v3 at C h2
    generalize stripNat K 0 (j : ℕ) = v4 at C D
    omega

lemma rotB_inBlock (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : ℕ) (hj : j < 2 * K) :
    InBlock K 1 s e ((j + (K + 1)) % (2 * K + 1)) ↔ InBlock K 0 (K + 1 - e) (K + 1 - s) j := by
  rcases mod_cases_two (j + (K + 1)) (2 * K + 1) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h2] <;> unfold InBlock <;> constructor <;> intro h <;> omega

end C3

end GNW
end Source_DiscCor3Arith
