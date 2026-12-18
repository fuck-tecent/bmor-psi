import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part056
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part074
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part075
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.NormNum

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscLemma1Base
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

 
private lemma reachIn_shrink_aux {G : PGraph V} {A B : Set V} {a b : V} (h : G.ReachIn A a b)
    (hB : ∀ y, G.ReachIn A a y → y ∈ A → y ∈ B) : G.ReachIn B a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    obtain ⟨hadj, hb, hc⟩ := hbc
    exact Relation.ReflTransGen.tail ih
      ⟨hadj, hB b hab hb, hB c (Relation.ReflTransGen.tail hab ⟨hadj, hb, hc⟩) hc⟩

 
private lemma reachIn_sub_aux {n : ℕ} (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts)
    {A B : Set V} {a b : V} (h : D.Γ.ReachIn A a b)
    (hA : ∀ y, D.Γ.ReachIn A a y → y ∈ A → y ∈ W ∧ y ∈ B) :
    (D.Γ.restrict (D.subData W hW)).ReachIn B a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    obtain ⟨hadj, hb, hc⟩ := hbc
    have h1 := hA b hab hb
    have h2 := hA c (Relation.ReflTransGen.tail hab ⟨hadj, hb, hc⟩) hc
    exact Relation.ReflTransGen.tail ih ⟨⟨hadj, h1.1, h2.1⟩, h1.2, h2.2⟩

 
theorem lemma1At_of_free {n : ℕ} (h : Lemma1AtFree V n) : Lemma1At V n := by
  intro D P hnc hl L
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    refine ⟨L, ?_, fun i => i.elim0⟩
    intro u _
    have hS : L.S = {D.ω} := by
      show insert D.ω (Finset.univ.biUnion fun i => (L.path i).toFinset) = {D.ω}
      simp
    calc (D.Γ.att L.S u).card ≤ L.S.card := Finset.card_le_card (D.Γ.att_subset _ _)
      _ = 1 := by rw [hS]; rfl
      _ ≤ 3 := by norm_num
  
  let W : Finset V :=
    insert D.ω (D.Γ.verts.filter fun x => x ≠ D.ω ∧ ∃ i, D.ReachOff ∅ (D.t i) x)
  have hW : W ⊆ D.Γ.verts := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact D.ω_mem
    · exact (Finset.mem_filter.1 hx).1
  have hωW : D.ω ∈ W := Finset.mem_insert_self _ _
  have htω : ∀ i, D.t i ≠ D.ω := fun i => (D.Γ.adj_ne (D.t_adj i)).symm
  have htv : ∀ i, D.t i ∈ D.Γ.verts := fun i => D.Γ.adj_mem' (D.t_adj i)
  have hgood : ∀ i y, D.ReachOff ∅ (D.t i) y → y ∈ W := by
    intro i y hy
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_filter]
    by_cases hiy : D.t i = y
    · subst hiy
      exact ⟨htv i, htω i, i, Relation.ReflTransGen.refl⟩
    · obtain ⟨hyA, hyv⟩ := D.Γ.reachIn_mem_right hy hiy
      exact ⟨hyv, hyA.2.1, i, hy⟩
  have hWgood : ∀ x ∈ W, x ≠ D.ω → ∃ i, D.ReachOff ∅ (D.t i) x := by
    intro x hx hxω
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact absurd rfl hxω
    · exact (Finset.mem_filter.1 hx).2.2
  have htW : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < n := fun i =>
    ⟨fun _ => i.isLt, fun _ => hgood i _ Relation.ReflTransGen.refl⟩
  have hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < n ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x := by
    intro x hx hxω
    obtain ⟨i, hi⟩ := hWgood x hx hxω
    exact ⟨i, i.isLt, reachIn_shrink_aux hi fun y hy hyA => ⟨hgood i y hy, hyA.2.1⟩⟩
  let D0 : PDisc V n := D.sub W hW hωW hn le_rfl htW
  have hI : D0.Γ.InducedIn D.Γ := D.sub_inducedIn W hW hωW hn le_rfl htW
  have hfree0 : D0.NoFree := by
    intro x hx hxω
    obtain ⟨i, hi⟩ := hWgood x hx hxω
    refine ⟨i, ?_⟩
    show (D.Γ.restrict (D.subData W hW)).ReachIn {z | z ∈ W ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)}
      (D.t i) x
    exact reachIn_sub_aux D W hW hi fun y hy hyA =>
      ⟨hgood i y hy, hgood i y hy, hyA.2.1, hyA.2.2⟩
  
  have hpathW : ∀ i, ∀ x ∈ L.path i, x ∈ D0.Γ.verts := by
    intro i x hx
    obtain ⟨l₁, l₂, hl₁, h1, -⟩ := (L.isPath i).exists_split hx
    apply hgood i x
    apply h1.reachIn
    intro z hz
    have hz' : z ∈ L.path i := by
      rw [hl₁, List.mem_append, List.mem_cons]
      rw [List.mem_append, List.mem_singleton] at hz
      tauto
    exact ⟨(L.isPath i).mem_verts hz', fun e => L.avoid i (e ▸ hz'), by simp⟩
  let L0 : D0.Linkage P := L.restrictTo rfl (fun i => rfl) hI hpathW
  obtain ⟨L0', hT0, hC0⟩ := h D0 P hfree0 hnc hl L0
  let L1 : D.Linkage P := L0'.transfer rfl (fun i => rfl) hI
  have hS1 : L1.S = L0'.S := Linkage.transfer_S (D₂ := D) L0' rfl (fun i => rfl) hI
  have hSW : ∀ s ∈ L0'.S, s ∈ W := fun s hs => L0'.S_verts hs
  have hωS : D.ω ∈ L0'.S := L0'.ω_mem_S
  have htS : ∀ i, D.t i ∈ L0'.S := fun i => L0'.t_mem_S i
  have hsubA : ↑(D.Γ.verts \ L0'.S) ⊆ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} := by
    intro z hz
    obtain ⟨hzv, hzS⟩ := Finset.mem_sdiff.1 hz
    exact ⟨hzv, fun e => hzS (e ▸ hωS), by simp⟩
  
  have hcompW : ∀ u ∈ W, ∀ w ∈ D.Γ.comp L0'.S u, w ∈ W := by
    intro u huW w hw
    obtain ⟨-, hr⟩ := (D.Γ.mem_comp).1 hw
    have hu := D.Γ.mem_of_mem_comp hw
    have huω : u ≠ D.ω := fun e => (Finset.mem_sdiff.1 hu).2 (e ▸ hωS)
    obtain ⟨i, hi⟩ := hWgood u huW huω
    exact hgood i w (D.Γ.reachIn_trans hi (D.Γ.reachIn_mono hsubA hr))
  
  have hfreeatt : ∀ u ∈ D.Γ.verts \ L0'.S, u ∉ W → D.Γ.att L0'.S u = ∅ := by
    intro u hu huW
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hpS, w, hw, hwp⟩ := (D.Γ.mem_att).1 hp
    obtain ⟨hwv, hr⟩ := (D.Γ.mem_comp).1 hw
    obtain ⟨hwv', hwS⟩ := Finset.mem_sdiff.1 hwv
    have hwω : w ≠ D.ω := fun e => hwS (e ▸ hωS)
    by_cases hpω : p = D.ω
    · subst hpω
      obtain ⟨j, hj⟩ := D.t_all w (D.Γ.adj_symm hwp)
      exact hwS (hj ▸ htS j)
    · obtain ⟨i, hi⟩ := hWgood p (hSW p hpS) hpω
      have hpw : D.ReachOff ∅ (D.t i) w :=
        Relation.ReflTransGen.tail hi
          ⟨D.Γ.adj_symm hwp, ⟨D.Γ.adj_mem' hwp, hpω, by simp⟩, ⟨hwv', hwω, by simp⟩⟩
      exact huW (hgood i u (D.Γ.reachIn_trans hpw
        (D.Γ.reachIn_mono hsubA (D.Γ.reachIn_symm hr))))
  have hceq : ∀ u ∈ W, D0.Γ.comp L0'.S u = D.Γ.comp L0'.S u ∧
      D0.Γ.att L0'.S u = D.Γ.att L0'.S u := by
    intro u huW
    obtain ⟨h1, h2⟩ := hI.comp_att_eq (S := L0'.S) huW (hcompW u huW)
    refine ⟨h1, ?_⟩
    rw [h2]
    apply Finset.filter_true_of_mem
    intro p hp
    exact hSW p (D.Γ.att_subset _ _ hp)
  refine ⟨L1, ?_, ?_⟩
  · show D.Γ.IsTutte L1.S
    rw [hS1]
    intro u hu
    by_cases huW : u ∈ W
    · rw [← (hceq u huW).2]
      exact hT0 u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
    · rw [hfreeatt u hu huW]
      simp
  · intro i hi
    show D.Γ.Controls L1.S (D.seg i)
    rw [hS1]
    rintro u hu ⟨w, hw, hws⟩
    by_cases huW : u ∈ W
    · rw [← (hceq u huW).2]
      apply hC0 i hi u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
      refine ⟨w, by rw [(hceq u huW).1]; exact hw, ?_⟩
      have hwW := hcompW u huW w hw
      rcases Nat.lt_or_ge (i.val + 1) n with h1 | h1
      · exact D.sub_seg_lt W hW hωW hn le_rfl htW hcon hwW i h1 hws
      · have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; simp; omega)
        have := D.sub_seg_ge W hW hωW hn le_rfl htW hcon hwW i h1 hws
        rw [hi']
        exact this
    · rw [hfreeatt u hu huW]
      simp

lemma noFree_rotate {n : ℕ} (D : PDisc V n) (k : Fin n) (h : D.NoFree) : (D.rotate k).NoFree := by
  intro x hx hxω
  obtain ⟨i, hi⟩ := h x hx hxω
  refine ⟨(finRotate n ^ (k : ℕ)).symm i, ?_⟩
  show D.ReachOff ∅ (D.t ((finRotate n ^ (k : ℕ)) ((finRotate n ^ (k : ℕ)).symm i))) x
  rw [Equiv.apply_symm_apply]
  exact hi

 
theorem lemma1_rotate {n : ℕ} (D : PDisc V n) (P : Pairing n) (k : Fin n)
    (h : ∃ L' : (D.rotate k).Linkage (P.rotate k), L'.IsTutte ∧ L'.CtrlLeaves) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  obtain ⟨L', hT, hC⟩ := h
  have hπ : ∀ i, (P.rotate k).π ((finRotate n ^ (k : ℕ)).symm i) =
      (finRotate n ^ (k : ℕ)).symm (P.π i) := by
    intro i
    rw [Pairing.rotate_π, Equiv.apply_symm_apply]
  have ht : ∀ i, (D.rotate k).t ((finRotate n ^ (k : ℕ)).symm i) = D.t i := by
    intro i
    show D.t ((finRotate n ^ (k : ℕ)) ((finRotate n ^ (k : ℕ)).symm i)) = D.t i
    rw [Equiv.apply_symm_apply]
  let L : D.Linkage P :=
    { path := fun i => L'.path ((finRotate n ^ (k : ℕ)).symm i)
      isPath := fun i => by
        have h := L'.isPath ((finRotate n ^ (k : ℕ)).symm i)
        rw [hπ, ht, ht] at h
        exact h
      symm := fun i => by
        show L'.path ((finRotate n ^ (k : ℕ)).symm (P.π i)) =
          (L'.path ((finRotate n ^ (k : ℕ)).symm i)).reverse
        rw [← hπ]
        exact L'.symm _
      avoid := fun i => L'.avoid _
      disj := fun i j h1 h2 => by
        apply L'.disj
        · intro h
          exact h1 ((finRotate n ^ (k : ℕ)).symm.injective h)
        · intro h
          rw [hπ] at h
          exact h2 ((finRotate n ^ (k : ℕ)).symm.injective h) }
  have hS : L.S = L'.S := by
    show insert D.ω (Finset.univ.biUnion fun i =>
        (L'.path ((finRotate n ^ (k : ℕ)).symm i)).toFinset) =
      insert D.ω (Finset.univ.biUnion fun i => (L'.path i).toFinset)
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(finRotate n ^ (k : ℕ)) i, by rwa [Equiv.symm_apply_apply]⟩
  refine ⟨L, ?_, ?_⟩
  · show D.Γ.IsTutte L.S
    rw [hS]
    exact hT
  · intro i hi
    show D.Γ.Controls L.S (D.seg i)
    rw [hS]
    have hc : (D.rotate k).Γ.Controls L'.S ((D.rotate k).seg ((finRotate n ^ (k : ℕ)).symm i)) :=
      hC _ (by
        rw [Pairing.rotate_π_eq_iff, Equiv.apply_symm_apply, Pairing.rot_comm,
          Equiv.apply_symm_apply]
        exact hi)
    rw [rotate_seg, Equiv.apply_symm_apply] at hc
    exact hc

 
theorem lemma1Free_le_two {n : ℕ} (hn : n ≤ 2) : Lemma1AtFree V n := by
  intro D P hfree hnc hl L
  by_cases hid : ∀ i, P.π i = i
  · 
    have hcard : ∀ u, (D.Γ.att L.S u).card ≤ 2 := by
      intro u
      have hsub : D.Γ.att L.S u ⊆ Finset.univ.image D.t := by
        intro p hp
        have hpS := D.Γ.att_subset _ _ hp
        rcases L.mem_S.1 hpS with rfl | hps
        · exact absurd hp (L.ω_not_mem_att u)
        · obtain ⟨i, hi⟩ := L.mem_sel.1 hps
          rw [L.path_fixed (hid i), List.mem_singleton] at hi
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩
      calc (D.Γ.att L.S u).card ≤ (Finset.univ.image D.t).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n
        _ ≤ 2 := hn
    refine ⟨L, ?_, ?_⟩
    · intro u _
      exact (hcard u).trans (by norm_num)
    · intro i _ u _ _
      exact hcard u
  
  simp only [not_forall] at hid
  obtain ⟨i0, hi0⟩ := hid
  have hn2 : n = 2 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · exfalso
      apply hi0
      apply Fin.ext
      have := (P.π i0).isLt
      have := i0.isLt
      omega
    · omega
  subst hn2
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hπ0 : P.π 0 = 1 := by
    rcases h2 (P.π 0) with h | h
    · exfalso
      have h1 : P.π 1 = 1 := by
        rcases h2 (P.π 1) with h' | h'
        · have := P.invol 1
          rw [h', h] at this
          exact absurd this (by decide)
        · exact h'
      rcases h2 i0 with rfl | rfl
      · exact hi0 h
      · exact hi0 h1
    · exact h
  have hπ1 : P.π 1 = 0 := by
    have := P.invol 0
    rw [hπ0] at this
    exact this
  have ht01 : D.t 0 ≠ D.t 1 := fun h => absurd (D.t_inj h) (by decide)
  have hp0 : D.Γ.IsPathFT (L.path 0) (D.t 0) (D.t 1) := by
    have := L.isPath 0
    rw [hπ0] at this
    exact this
  
  have hdeg0 : ∃ w, D.Γ.adj (D.t 0) w ∧ w ≠ D.ω := by
    have hr : D.Γ.ReachIn {z | z ≠ D.ω} (D.t 1) (D.t 0) :=
      D.Γ.reachIn_symm (hp0.reachIn fun z hz => (show z ≠ D.ω from
        fun e => L.avoid 0 (e ▸ hz)))
    obtain ⟨w, hw, hwA, -⟩ := PGraph.reachIn_last_adj hr ht01.symm
    exact ⟨w, D.Γ.adj_symm hw, hwA⟩
  have hp0i : D.inner.IsPathFT (L.path 0) (D.t 0) (D.t 1) :=
    (D.Γ.deleteVerts_isPathFT_iff {D.ω}).2
      ⟨hp0, fun z hz h => L.avoid 0 (by rw [Finset.mem_singleton] at h; exact h ▸ hz)⟩
  have hreach : D.inner.ReachIn ↑D.inner.verts (D.t 0) (D.t 1) :=
    hp0i.reachIn fun z hz => hp0i.mem_verts hz
  have hr0 := D.seg_onFace_inner 0 hdeg0 (D.t_mem_seg 0) hdeg0 (D.inner.reachIn_refl _ _)
  
  have hdeg1 : ∃ w, D.Γ.adj (D.t 1) w ∧ w ≠ D.ω := by
    have hr : D.Γ.ReachIn {z | z ≠ D.ω} (D.t 0) (D.t 1) :=
      hp0.reachIn fun z hz => (show z ≠ D.ω from fun e => L.avoid 0 (e ▸ hz))
    obtain ⟨w, hw, hwA, -⟩ := PGraph.reachIn_last_adj hr ht01
    exact ⟨w, D.Γ.adj_symm hw, hwA⟩
  have hseg1 : D.t 1 ∈ D.seg 0 := by
    have h := D.t_succ_mem_seg 0
    have e : finRotate 2 0 = 1 := Fin.ext (by rw [Pairing.val_finRotate]; rfl)
    rwa [e] at h
  have hyf : D.inner.OnFace (D.t 0) (D.Γ.rot (D.t 0) D.ω) (D.t 1) :=
    (D.seg_onFace_inner 0 hdeg0 hseg1 hdeg1 hreach).2
  obtain ⟨l, hl, hlT, hlC⟩ := D.inner.ozeki_I0 hr0.1 hr0.2 hp0i.last_mem_verts hyf ht01 hreach
  obtain ⟨hlΓ, hlω⟩ := (D.Γ.deleteVerts_isPathFT_iff {D.ω}).1 hl
  have hlω' : D.ω ∉ l := fun h => hlω _ h (Finset.mem_singleton_self _)
  have hall : ∀ i j : Fin 2, j = i ∨ j = P.π i := by
    intro i j
    rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl <;>
      simp only [hπ0, hπ1] <;> decide
  let L' : D.Linkage P :=
    { path := ![l, l.reverse]
      isPath := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · show D.Γ.IsPathFT l (D.t 0) (D.t (P.π 0))
          rw [hπ0]
          exact hlΓ
        · show D.Γ.IsPathFT l.reverse (D.t 1) (D.t (P.π 1))
          rw [hπ1]
          exact hlΓ.reverse
      symm := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · show ![l, l.reverse] (P.π 0) = l.reverse
          rw [hπ0]
          rfl
        · show ![l, l.reverse] (P.π 1) = l.reverse.reverse
          rw [hπ1, List.reverse_reverse]
          rfl
      avoid := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · exact hlω'
        · show D.ω ∉ l.reverse
          rw [List.mem_reverse]
          exact hlω'
      disj := by
        intro i j h1 h2'
        exfalso
        rcases hall i j with h | h
        · exact h1 h
        · exact h2' h }
  have hS : L'.S = insert D.ω l.toFinset := by
    show insert D.ω (Finset.univ.biUnion fun i => (![l, l.reverse] i).toFinset) = _
    congr 1
    ext x
    simp [Fin.exists_fin_two]
  have htS : ∀ i, D.t i ∈ insert D.ω l.toFinset := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hl.first_mem)
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hl.last_mem)
  have hωin : D.ω ∉ D.inner.verts := fun h => (D.mem_inner_verts.1 h).2 rfl
  have hkey : ∀ u, D.Γ.comp (insert D.ω l.toFinset) u = D.inner.comp l.toFinset u ∧
      D.Γ.att (insert D.ω l.toFinset) u = D.inner.att l.toFinset u := by
    intro u
    obtain ⟨h1, h2⟩ := D.comp_att_inner (Finset.mem_insert_self _ _) htS u
    obtain ⟨h3, h4⟩ := D.inner.comp_att_insert_of_not_mem (S := l.toFinset) hωin u
    exact ⟨h1.trans h3, h2.trans h4⟩
  have hA0 : {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} ⊆ (↑D.inner.verts : Set V) := by
    intro z hz
    exact D.mem_inner_verts.2 ⟨hz.1, hz.2.1⟩
  refine ⟨L', ?_, ?_⟩
  · show D.Γ.IsTutte L'.S
    rw [hS]
    intro u hu
    rw [(hkey u).2]
    obtain ⟨huv, huS⟩ := Finset.mem_sdiff.1 hu
    apply hlT u
    refine Finset.mem_sdiff.2 ⟨D.mem_inner_verts.2 ⟨huv, ?_⟩,
      fun h => huS (Finset.mem_insert_of_mem h)⟩
    rintro rfl
    exact huS (Finset.mem_insert_self _ _)
  · intro i _
    show D.Γ.Controls L'.S (D.seg i)
    rw [hS]
    rintro u hu ⟨w, hw, hws⟩
    rw [(hkey u).2]
    have hw' : w ∈ D.inner.comp l.toFinset u := by rw [← (hkey u).1]; exact hw
    have hu' : u ∈ D.inner.verts \ l.toFinset := D.inner.mem_of_mem_comp hw'
    apply hlC u hu' ⟨w, hw', ?_⟩
    have hwv : w ∈ D.Γ.verts \ insert D.ω l.toFinset := D.Γ.comp_subset _ _ hw
    obtain ⟨hwv1, hwS⟩ := Finset.mem_sdiff.1 hwv
    have hwω : w ≠ D.ω := fun e => hwS (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := hfree w hwv1 hwω
    have hj' : D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} (D.t j) w := hj
    have htj : D.t j ≠ w := fun e => hwS (e ▸ htS j)
    obtain ⟨w', hw'w, hw'A, -⟩ := PGraph.reachIn_last_adj hj' htj
    have hjw : D.inner.ReachIn ↑D.inner.verts (D.t j) w :=
      D.inner.reachIn_mono hA0 (D.inner_inducedIn.reachIn_of hj' hA0)
    have h0j : D.inner.ReachIn ↑D.inner.verts (D.t 0) (D.t j) := by
      rcases h2 j with rfl | rfl
      · exact D.inner.reachIn_refl _ _
      · exact hreach
    exact (D.seg_onFace_inner 0 hdeg0 hws ⟨w', D.Γ.adj_symm hw'w, hw'A.2.1⟩
      (D.inner.reachIn_trans h0j hjw)).2

end PDisc

end GNW
end Source_DiscLemma1Base

section Source_DiscLemma1Step
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

 

private lemma eL_val_lt {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (h : (i : ℕ) < m) :
    (P.extendLast.π i : ℕ) = (P.π ⟨i, h⟩ : ℕ) := by
  have e : P.extendLast.π i = Fin.castLE (by omega) (P.π ⟨i, h⟩) := by
    show (if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
      else if (i : ℕ) = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
    rw [dif_pos h]
  exact congrArg Fin.val e

private lemma eL_val_m {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (h : (i : ℕ) = m) :
    (P.extendLast.π i : ℕ) = m + 1 := by
  have e : P.extendLast.π i = ⟨m + 1, by omega⟩ := by
    show (if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
      else if (i : ℕ) = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
    rw [dif_neg (show ¬ (i : ℕ) < m by omega), if_pos h]
  exact congrArg Fin.val e

private lemma eL_val_m1 {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (h : (i : ℕ) = m + 1) :
    (P.extendLast.π i : ℕ) = m := by
  have e : P.extendLast.π i = ⟨m, by omega⟩ := by
    show (if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
      else if (i : ℕ) = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
    rw [dif_neg (show ¬ (i : ℕ) < m by omega), if_neg (show ¬ (i : ℕ) = m by omega)]
  exact congrArg Fin.val e

private lemma stepT_ne_ω {n : ℕ} (D : PDisc V n) (i : Fin n) : D.t i ≠ D.ω := fun h =>
  D.Γ.adj_irrefl D.ω (by have := D.t_adj i; rw [h] at this; exact this)

private lemma stepMem_sel {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {i : Fin n}
    {x : V} (h : x ∈ L.path i) : x ∈ L.sel := by
  simp only [Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨i, h⟩

 

 

theorem peel_ctrlLeaves {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree)
    (π' : Pairing m) (L0 : D.Linkage π'.extendLast)
    (H : ∀ (D' : PDisc V m), D'.NoFree → D'.Linkage π' →
      ∃ P' : D'.Linkage π', P'.IsTutte ∧ P'.Ctrl ⟨m - 1, by omega⟩ ∧
        ∀ j : Fin m, (j : ℕ) + 1 < m → π'.π j = finRotate m j → P'.Ctrl j) :
    ∃ L : D.Linkage π'.extendLast, L.IsTutte ∧ L.CtrlLeaves := by
  obtain ⟨D', L0', hfree', -, -, -, -, htr⟩ := peel hm D hfree π' L0
  obtain ⟨P', hT, hC, hleaf⟩ := H D' hfree' L0'
  obtain ⟨L, hLT, hLC, hpath, hctrl⟩ := htr P' hT hC
  refine ⟨L, hLT, ?_⟩
  intro i hi
  have hiv : (π'.extendLast.π i : ℕ) = ((i : ℕ) + 1) % (m + 2) := by
    rw [hi, Pairing.val_finRotate]
  rcases Nat.lt_or_ge (i : ℕ) m with him | him
  · rw [eL_val_lt π' i him] at hiv
    have hlt := (π'.π ⟨i, him⟩).isLt
    rw [Nat.mod_eq_of_lt (show (i : ℕ) + 1 < m + 2 by omega)] at hiv
    have hi1 : (i : ℕ) + 1 < m := by omega
    have hjr : π'.π ⟨i, him⟩ = finRotate m ⟨i, him⟩ := by
      apply Fin.ext
      rw [Pairing.val_finRotate, hiv]
      exact (Nat.mod_eq_of_lt hi1).symm
    have hci : (Fin.castLE (by omega) (⟨i, him⟩ : Fin m) : Fin (m + 2)) = i := Fin.ext rfl
    rw [← hci]
    refine hctrl ⟨i, him⟩ hi1 (hleaf _ hi1 hjr) ?_
    intro x hx hxs hr
    rw [hci] at hx
    have hp : L.path i = P'.path ⟨i, him⟩ := by rw [← hpath ⟨i, him⟩, hci]
    have hpi : π'.extendLast.π i = ⟨(i : ℕ) + 1, by omega⟩ := by
      apply Fin.ext
      rw [eL_val_lt π' i him]
      exact hiv
    have hP : D.Γ.IsPathFT (L.path i) (D.t i) (D.t ⟨(i : ℕ) + 1, by omega⟩) := by
      have h := L.isPath i
      rw [hpi] at h
      exact h
    have hmP : D.t ⟨m, by omega⟩ ∉ L.path i := by
      intro h
      have hm' := (L.isPath ⟨m, by omega⟩).first_mem
      have hne1 : i ≠ ⟨m, by omega⟩ := fun e => by
        have := congrArg Fin.val e
        simp only at this
        omega
      have hne2 : i ≠ π'.extendLast.π ⟨m, by omega⟩ := fun e => by
        have := congrArg Fin.val e
        rw [eL_val_m π' _ rfl] at this
        omega
      exact L.disj ⟨m, by omega⟩ i hne1 hne2 hm' h
    have hxP : x ∉ L.path i := by
      rw [hp]
      exact fun h => hxs (stepMem_sel P' h)
    have hr' : D.ReachOff {z | z ∈ L.path i} x (D.t ⟨m, by omega⟩) := by
      unfold ReachOff at hr ⊢
      refine D.Γ.reachIn_mono ?_ hr
      intro z hz
      simp only [Set.mem_setOf_eq] at hz ⊢
      refine ⟨hz.1, hz.2.1, fun hzP => hz.2.2 ?_⟩
      rw [hp] at hzP
      exact stepMem_sel P' hzP
    have hac : i < (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 2)) := by
      rw [Fin.lt_iff_val_lt_val]
      show (i : ℕ) < (i : ℕ) + 1
      omega
    exact D.seg_separate hac hP (L.avoid i) ⟨le_refl i, hac⟩
      (Or.inl (by rw [Fin.le_iff_val_le_val]; show (i : ℕ) + 1 ≤ m; omega))
      hx (D.t_mem_seg _) hxP hmP hr'
  · rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
    · have : i = ⟨m, by omega⟩ := Fin.ext e
      rw [this]
      exact hLC
    · exfalso
      rw [eL_val_m1 π' i e, e, show m + 1 + 1 = m + 2 by omega, Nat.mod_self] at hiv
      omega

 
theorem lemma1_pairPeel_last {m : ℕ} (hm : 1 ≤ m) (ih : Lemma1At V m) (D : PDisc V (m + 2))
    (P : Pairing (m + 2)) (h1 : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩)
    (h2 : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) (hfree : D.NoFree) (hnc : P.NonCrossing)
    (hl : P.leaves.card ≤ 3) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  have e : (P.dropPair h1).extendLast = P := by
    apply Pairing.ext'
    intro i
    apply Fin.ext
    rcases Nat.lt_or_ge (i : ℕ) m with him | him
    · rw [eL_val_lt _ i him]
      exact Pairing.dropPair_π P h1 ⟨i, him⟩
    · rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with he | he
      · have hi : i = ⟨m, by omega⟩ := Fin.ext he
        rw [eL_val_m _ i he, hi, h1]
      · have hi : i = ⟨m + 1, by omega⟩ := Fin.ext he
        have h1' : P.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by rw [← h1, P.invol]
        rw [eL_val_m1 _ i he, hi, h1']
  have H : ∀ (D' : PDisc V m), D'.NoFree → D'.Linkage (P.dropPair h1) →
      ∃ P' : D'.Linkage (P.dropPair h1), P'.IsTutte ∧ P'.Ctrl ⟨m - 1, by omega⟩ ∧
        ∀ j : Fin m, (j : ℕ) + 1 < m → (P.dropPair h1).π j = finRotate m j → P'.Ctrl j := by
    intro D' _ L'
    have hl' : (P.dropPair h1).leaves.card ≤ 3 := by
      rcases Nat.lt_or_ge m 4 with h4 | h4
      · exact le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
      · exact le_trans (Pairing.dropPair_leaves (by omega) P h1 h2).1 hl
    obtain ⟨P', hT, hCL⟩ := ih D' (P.dropPair h1) (Pairing.dropPair_noncrossing P h1 hnc) hl' L'
    refine ⟨P', hT, hCL _ ?_, fun j _ hj => hCL j hj⟩
    apply Fin.ext
    rw [Pairing.dropPair_π, Pairing.val_finRotate]
    show (P.π ⟨m - 1, by omega⟩ : ℕ) = (m - 1 + 1) % m
    rw [h2, Nat.sub_add_cancel hm, Nat.mod_self]
  have key := peel_ctrlLeaves hm D hfree (P.dropPair h1) (by rw [e]; exact L) H
  rw [e] at key
  exact key

 

section Skip

variable {m : ℕ} (D : PDisc V (m + 1))

 
def skipA : Set V := {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ≠ D.t (Fin.last m)}

lemma mem_skipA {z : V} : z ∈ D.skipA ↔ z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ≠ D.t (Fin.last m) :=
  Iff.rfl

 
noncomputable def skipR : Finset V :=
  D.Γ.verts.filter fun x => x ≠ D.ω ∧ x ≠ D.t (Fin.last m) ∧
    ∃ i : Fin (m + 1), (i : ℕ) < m ∧ D.Γ.ReachIn D.skipA (D.t i) x

 
noncomputable def skipW : Finset V := insert D.ω D.skipR

lemma mem_skipR {x : V} : x ∈ D.skipR ↔ x ∈ D.Γ.verts ∧ x ≠ D.ω ∧ x ≠ D.t (Fin.last m) ∧
    ∃ i : Fin (m + 1), (i : ℕ) < m ∧ D.Γ.ReachIn D.skipA (D.t i) x := by
  unfold skipR
  rw [Finset.mem_filter]

lemma skipR_of_adj {x y : V} (hx : x ∈ D.skipR) (hxy : D.Γ.adj x y) (hyω : y ≠ D.ω)
    (hys : y ≠ D.t (Fin.last m)) : y ∈ D.skipR := by
  obtain ⟨hxv, hxω, hxs, i, hi, hr⟩ := D.mem_skipR.1 hx
  have hyv : y ∈ D.Γ.verts := D.Γ.adj_mem' hxy
  exact D.mem_skipR.2 ⟨hyv, hyω, hys, i, hi, Relation.ReflTransGen.tail hr
    ⟨hxy, D.mem_skipA.2 ⟨hxv, hxω, hxs⟩, D.mem_skipA.2 ⟨hyv, hyω, hys⟩⟩⟩

lemma t_mem_skipR (i : Fin (m + 1)) (hi : (i : ℕ) < m) : D.t i ∈ D.skipR := by
  refine D.mem_skipR.2 ⟨D.Γ.adj_mem' (D.t_adj i), stepT_ne_ω D i, fun h => ?_, i, hi,
    Relation.ReflTransGen.refl⟩
  have := congrArg Fin.val (D.t_inj h)
  rw [Fin.val_last] at this
  omega

lemma skipR_of_adj_ω {x : V} (hxs : x ≠ D.t (Fin.last m)) (hxω : D.Γ.adj x D.ω) :
    x ∈ D.skipR := by
  obtain ⟨i, rfl⟩ := D.t_all x (D.Γ.adj_symm hxω)
  refine D.t_mem_skipR i ?_
  have hi := i.isLt
  by_contra h
  exact hxs (congrArg D.t (Fin.ext (by rw [Fin.val_last]; omega)))

lemma skipW_sub : D.skipW ⊆ D.Γ.verts := by
  intro x hx
  rcases Finset.mem_insert.1 hx with h | h
  · rw [h]; exact D.ω_mem
  · exact (D.mem_skipR.1 h).1

lemma ω_mem_skipW : D.ω ∈ D.skipW := Finset.mem_insert_self _ _

lemma skipW_t (i : Fin (m + 1)) : D.t i ∈ D.skipW ↔ (i : ℕ) < m := by
  constructor
  · intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact absurd h (stepT_ne_ω D i)
    · have hs := (D.mem_skipR.1 h).2.2.1
      have hi := i.isLt
      by_contra hc
      exact hs (congrArg D.t (Fin.ext (by rw [Fin.val_last]; omega)))
  · intro hi
    exact Finset.mem_insert_of_mem (D.t_mem_skipR i hi)

lemma last_not_mem_skipW : D.t (Fin.last m) ∉ D.skipW := fun h => by
  have := (D.skipW_t (Fin.last m)).1 h
  rw [Fin.val_last] at this
  omega

 
lemma skipR_hcon : ∀ x ∈ D.skipW, x ≠ D.ω → ∃ i : Fin (m + 1), (i : ℕ) < m ∧
    D.Γ.ReachIn {z | z ∈ D.skipW ∧ z ≠ D.ω} (D.t i) x := by
  intro x hx hxω
  have hxR : x ∈ D.skipR := by
    rcases Finset.mem_insert.1 hx with h | h
    · exact absurd h hxω
    · exact h
  obtain ⟨-, -, -, i, hi, hr⟩ := D.mem_skipR.1 hxR
  refine ⟨i, hi, ?_⟩
  clear hx hxω hxR
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    obtain ⟨hbc0, hb, hc⟩ := hbc
    have hb' := D.mem_skipA.1 hb
    have hc' := D.mem_skipA.1 hc
    have hbR : b ∈ D.skipR := D.mem_skipR.2 ⟨hb'.1, hb'.2.1, hb'.2.2, i, hi, hab⟩
    have hcR : c ∈ D.skipR := D.mem_skipR.2 ⟨hc'.1, hc'.2.1, hc'.2.2, i, hi,
      Relation.ReflTransGen.tail hab ⟨hbc0, hb, hc⟩⟩
    exact Relation.ReflTransGen.tail ih
      ⟨hbc0, ⟨Finset.mem_insert_of_mem hbR, hb'.2.1⟩, ⟨Finset.mem_insert_of_mem hcR, hc'.2.1⟩⟩

 
noncomputable def skipDisc (hm : 0 < m) : PDisc V m :=
  D.sub D.skipW D.skipW_sub D.ω_mem_skipW hm (Nat.le_succ m) D.skipW_t

lemma skipDisc_verts (hm : 0 < m) : (D.skipDisc hm).Γ.verts = D.skipW := rfl

lemma skipDisc_ω (hm : 0 < m) : (D.skipDisc hm).ω = D.ω := rfl

lemma skipDisc_t (hm : 0 < m) (j : Fin m) :
    (D.skipDisc hm).t j = D.t (Fin.castLE (Nat.le_succ m) j) := rfl

lemma skipDisc_inducedIn (hm : 0 < m) : (D.skipDisc hm).Γ.InducedIn D.Γ :=
  D.sub_inducedIn D.skipW D.skipW_sub D.ω_mem_skipW hm (Nat.le_succ m) D.skipW_t

lemma mem_skipDisc_of_mem (hm : 0 < m) {x : V} (h : x ∈ D.skipR) :
    x ∈ (D.skipDisc hm).Γ.verts := by
  show x ∈ insert D.ω D.skipR
  exact Finset.mem_insert_of_mem h

 
lemma skip_comp_in {S : Finset V} (hωS : D.ω ∈ S) (hsS : D.t (Fin.last m) ∈ S) {u : V}
    (hu : u ∈ D.skipR) : ∀ w ∈ D.Γ.comp S u, w ∈ D.skipR := by
  intro w hw
  have hr := (D.Γ.mem_comp.1 hw).2
  clear hw
  induction hr with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    have hc := Finset.mem_sdiff.1 (Finset.mem_coe.1 hbc.2.2)
    exact D.skipR_of_adj ih hbc.1 (fun e => hc.2 (by rw [e]; exact hωS))
      (fun e => hc.2 (by rw [e]; exact hsS))

 
lemma skip_comp_out {S : Finset V} (hωS : D.ω ∈ S) (hsS : D.t (Fin.last m) ∈ S) {u : V}
    (hu : u ∉ D.skipR) : ∀ w ∈ D.Γ.comp S u, w ∉ D.skipR := by
  intro w hw
  have hr := (D.Γ.mem_comp.1 hw).2
  clear hw
  induction hr with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    intro hcR
    have hb := Finset.mem_sdiff.1 (Finset.mem_coe.1 hbc.2.1)
    exact ih (D.skipR_of_adj hcR (D.Γ.adj_symm hbc.1) (fun e => hb.2 (by rw [e]; exact hωS))
      (fun e => hb.2 (by rw [e]; exact hsS)))

 
lemma skip_att_out {T : Finset V} (hTW : T ⊆ D.skipW) (hωT : D.ω ∈ T) {u : V}
    (hu : u ∉ D.skipR) : D.Γ.att (insert (D.t (Fin.last m)) T) u ⊆ {D.t (Fin.last m)} := by
  intro p hp
  obtain ⟨hpS, w, hw, hwp⟩ := D.Γ.mem_att.1 hp
  have hwR := D.skip_comp_out (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _) hu w hw
  have hwS := (Finset.mem_sdiff.1 (D.Γ.comp_subset _ u hw)).2
  have hwω : w ≠ D.ω := fun e => hwS (by rw [e]; exact Finset.mem_insert_of_mem hωT)
  have hws : w ≠ D.t (Fin.last m) := fun e => hwS (by rw [e]; exact Finset.mem_insert_self _ _)
  rcases Finset.mem_insert.1 hpS with h | h
  · exact Finset.mem_singleton.2 h
  · exfalso
    rcases Finset.mem_insert.1 (hTW h) with h' | h'
    · rw [h'] at hwp
      exact hwR (D.skipR_of_adj_ω hws hwp)
    · exact hwR (D.skipR_of_adj h' (D.Γ.adj_symm hwp) hwω hws)

 
lemma skip_comp_att_in (hm : 0 < m) {T : Finset V} (hTW : T ⊆ D.skipW) (hωT : D.ω ∈ T) {u : V}
    (hu : u ∈ D.skipR) :
    (D.skipDisc hm).Γ.comp T u = D.Γ.comp (insert (D.t (Fin.last m)) T) u ∧
    D.Γ.att (insert (D.t (Fin.last m)) T) u ⊆
      insert (D.t (Fin.last m)) ((D.skipDisc hm).Γ.att T u) ∧
    (D.t (Fin.last m) ∉ D.Γ.att (insert (D.t (Fin.last m)) T) u →
      D.Γ.att (insert (D.t (Fin.last m)) T) u ⊆ (D.skipDisc hm).Γ.att T u) := by
  have hind := D.skipDisc_inducedIn hm
  have huW : u ∈ (D.skipDisc hm).Γ.verts := D.mem_skipDisc_of_mem hm hu
  have hcomp : ∀ w ∈ D.Γ.comp (insert (D.t (Fin.last m)) T) u, w ∈ (D.skipDisc hm).Γ.verts :=
    fun w hw => D.mem_skipDisc_of_mem hm
      (D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _) hu w hw)
  obtain ⟨hc1, ha1⟩ := hind.comp_att_eq huW hcomp
  have hsW : D.t (Fin.last m) ∉ (D.skipDisc hm).Γ.verts := D.last_not_mem_skipW
  obtain ⟨hc2, ha2⟩ := (D.skipDisc hm).Γ.comp_att_insert_of_not_mem hsW u
  have key : ∀ p ∈ D.Γ.att (insert (D.t (Fin.last m)) T) u, p ≠ D.t (Fin.last m) →
      p ∈ (D.skipDisc hm).Γ.att T u := by
    intro p hp hps
    rw [← ha2, ha1]
    refine Finset.mem_filter.2 ⟨hp, ?_⟩
    rcases Finset.mem_insert.1 (D.Γ.mem_att.1 hp).1 with h | h
    · exact absurd h hps
    · exact hTW h
  refine ⟨hc2.symm.trans hc1, ?_, ?_⟩
  · intro p hp
    by_cases hps : p = D.t (Fin.last m)
    · rw [hps]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (key p hp hps)
  · intro hs p hp
    exact key p hp (fun e => hs (by rw [e] at hp; exact hp))

 

lemma skip_seg (hm : 0 < m) {w : V} (hw : w ∈ D.skipR) (hadj : D.Γ.adj w (D.t (Fin.last m))) :
    w ∈ (D.skipDisc hm).seg ⟨m - 1, by omega⟩ := by
  obtain ⟨-, hwω, -, -⟩ := D.mem_skipR.1 hw
  have hwW : w ∈ D.skipW := Finset.mem_insert_of_mem hw
  have hhm : m - 1 < m + 1 := by omega
  have h0 : D.Γ.adj (D.t ⟨m - 1, hhm⟩) D.ω := D.Γ.adj_symm (D.t_adj _)
  have haW : D.t ⟨m - 1, hhm⟩ ∈ D.skipW := (D.skipW_t _).2 (by show m - 1 < m; omega)
  have hab : (D.subData D.skipW D.skipW_sub).K (D.t ⟨m - 1, hhm⟩) D.ω :=
    ⟨h0, haW, D.ω_mem_skipW⟩
  have hrot : D.Γ.rot D.ω (D.t ⟨m - 1, hhm⟩) = D.t (Fin.last m) := by
    rw [D.t_rot]
    congr 1
    apply Fin.ext
    rw [Pairing.val_finRotate, Fin.val_last]
    show (m - 1 + 1) % (m + 1) = m
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.mod_eq_of_lt (show m < m + 1 by omega)]
  have hbase : D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω
      (D.t ⟨m - 1, hhm⟩) D.ω := PGraph.Merged.base
  have hM1 : D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω D.ω
      (D.t (Fin.last m)) := by
    have := PGraph.Merged.step hbase
    rw [hrot] at this
    exact this
  have hnK : ∀ z, ¬ (D.subData D.skipW D.skipW_sub).K (D.t (Fin.last m)) z :=
    fun z h => D.last_not_mem_skipW h.2.1
  have hMs : ∀ k : ℕ, D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω
      (D.t (Fin.last m)) ((D.Γ.rot (D.t (Fin.last m)))^[k + 1] D.ω) := by
    intro k
    induction k with
    | zero => exact PGraph.Merged.step hM1
    | succ k ih =>
      have h2 := PGraph.Merged.step (PGraph.Merged.cross ih (hnK _))
      rw [Function.iterate_succ_apply']
      exact h2
  have hsω : D.Γ.adj (D.t (Fin.last m)) D.ω := D.Γ.adj_symm (D.t_adj _)
  obtain ⟨n, hn⟩ := D.Γ.rot_orbit hsω (D.Γ.adj_symm hadj)
  have hMw : D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω
      (D.t (Fin.last m)) w := by
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply] at hn
      exact absurd hn.symm hwω
    | succ k => rw [← hn]; exact hMs k
  have hcon := D.skipR_hcon
  have hxdeg := D.sub_deg D.skipW D.skipW_sub D.ω_mem_skipW D.skipW_t hcon hwW hwω
  have hconn := Relation.ReflTransGen.trans
    (D.sub_reach_ω D.skipW D.skipW_sub D.ω_mem_skipW D.skipW_t hcon haW)
    (PGraph.reachIn_symm _ (D.sub_reach_ω D.skipW D.skipW_sub D.ω_mem_skipW D.skipW_t hcon hwW))
  have hface := D.Γ.merged_onFace (D.subData D.skipW D.skipW_sub) h0 hab hbase hMw
    hwW hxdeg hconn
  exact ⟨hwω, hface⟩

end Skip

 
theorem lemma1_selfPeel_last {m : ℕ} (hm : 2 ≤ m) (ih : Lemma1At V m) (D : PDisc V (m + 1))
    (P : Pairing (m + 1)) (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩)
    (h2 : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) (hfree : D.NoFree) (hnc : P.NonCrossing)
    (hl : P.leaves.card ≤ 3) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  have hm0 : 0 < m := by omega
  have h1' : P.π (Fin.last m) = Fin.last m := h1
  have hind := D.skipDisc_inducedIn hm0
  
  have hLR : ∀ i : Fin (m + 1), (i : ℕ) < m → ∀ z ∈ L.path i, z ∈ D.skipR := by
    intro i hi z hz
    have hP := L.isPath i
    have hsm : D.t (Fin.last m) ∈ L.path (Fin.last m) := (L.isPath (Fin.last m)).first_mem
    have hne1 : Fin.last m ≠ i := fun e => by
      have := congrArg Fin.val e
      rw [Fin.val_last] at this
      omega
    have hne2 : Fin.last m ≠ P.π i := fun e => by
      have h3 := congrArg P.π e
      rw [h1', P.invol] at h3
      exact hne1 h3
    have hsnot : ∀ y ∈ L.path i, y ≠ D.t (Fin.last m) := fun y hy hys =>
      L.disj i (Fin.last m) hne1 hne2 hy (by rw [hys]; exact hsm)
    obtain ⟨l1, l2, hsplit, hpre, -⟩ := hP.exists_split hz
    have hsub : ∀ y ∈ l1 ++ [z], y ∈ L.path i := by
      intro y hy
      rw [hsplit]
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ hy
      · rw [List.mem_singleton] at hy
        rw [hy]
        simp
    have hA : ∀ y ∈ l1 ++ [z], y ∈ D.skipA := fun y hy =>
      D.mem_skipA.2 ⟨hP.mem_verts (hsub y hy),
        fun e => L.avoid i (by rw [← e]; exact hsub y hy), hsnot y (hsub y hy)⟩
    exact D.mem_skipR.2 ⟨hP.mem_verts hz, fun e => L.avoid i (by rw [← e]; exact hz),
      hsnot z hz, i, hi, hpre.reachIn hA⟩
  have hπv : ∀ j : Fin m, ((P.dropSelf h1).π j : ℕ) = (P.π ⟨j, by omega⟩ : ℕ) :=
    fun j => Pairing.dropSelf_π P h1 j
  
  have L0 : (D.skipDisc hm0).Linkage (P.dropSelf h1) :=
    { path := fun j => L.path ⟨j, by omega⟩
      isPath := fun j => by
        refine hind.isPathFT_of ?_
          (fun z hz => D.mem_skipDisc_of_mem hm0 (hLR ⟨j, by omega⟩ j.isLt z hz))
        have h := L.isPath ⟨j, by omega⟩
        have e : P.π ⟨j, by omega⟩ = Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π j) :=
          Fin.ext (hπv j).symm
        rw [e] at h
        exact h
      symm := fun j => by
        have e : (⟨((P.dropSelf h1).π j : ℕ), by omega⟩ : Fin (m + 1)) = P.π ⟨j, by omega⟩ :=
          Fin.ext (hπv j)
        show L.path ⟨((P.dropSelf h1).π j : ℕ), by omega⟩ = (L.path ⟨j, by omega⟩).reverse
        rw [e]
        exact L.symm _
      avoid := fun j => L.avoid _
      disj := fun i j hji hjπ => L.disj ⟨i, by omega⟩ ⟨j, by omega⟩
        (fun e => hji (Fin.ext (Fin.mk.inj e)))
        (fun e => hjπ (Fin.ext (by
          have h3 : (j : ℕ) = (P.π ⟨i, by omega⟩ : ℕ) := congrArg Fin.val e
          rw [hπv]
          exact h3))) }
  obtain ⟨P'', hT, hCL⟩ := ih (D.skipDisc hm0) (P.dropSelf h1)
    (Pairing.dropSelf_noncrossing P h1 hnc)
    (le_trans (Pairing.dropSelf_leaves (by omega) P h1 h2).1 hl) L0
  have hPS : ∀ j, ∀ z ∈ P''.path j, z ∈ P''.S := fun j z hz => by
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset]
    exact Or.inr ⟨j, hz⟩
  have hTW : P''.S ⊆ D.skipW := by
    intro x hx
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset] at hx
    rcases hx with hx | ⟨j, hj⟩
    · rw [hx]; exact D.ω_mem_skipW
    · exact (P''.isPath j).mem_verts hj
  have hωT : D.ω ∈ P''.S := by
    show D.ω ∈ insert D.ω P''.sel
    exact Finset.mem_insert_self _ _
  have hsT : D.t (Fin.last m) ∉ P''.S := fun h => D.last_not_mem_skipW (hTW h)
  
  obtain ⟨L', hL'⟩ : ∃ L' : D.Linkage P, ∀ i, L'.path i =
      if h : (i : ℕ) < m then P''.path ⟨i, h⟩ else [D.t (Fin.last m)] := by
    refine ⟨{ path := fun i => if h : (i : ℕ) < m then P''.path ⟨i, h⟩ else [D.t (Fin.last m)]
              isPath := ?_, symm := ?_, avoid := ?_, disj := ?_ }, fun _ => rfl⟩
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        have h := hind.isPathFT (P''.isPath ⟨i, hi⟩)
        have e : Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π ⟨i, hi⟩) = P.π i :=
          Fin.ext (hπv ⟨i, hi⟩)
        rw [show (D.skipDisc hm0).t ((P.dropSelf h1).π ⟨i, hi⟩) = D.t (P.π i)
          from congrArg D.t e] at h
        exact h
      · rw [dif_neg hi]
        have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        subst this
        rw [h1']
        exact PGraph.isPathFT_singleton (D.Γ.adj_mem' (D.t_adj _))
    · intro i
      by_cases hi : (i : ℕ) < m
      · have hπi : ((P.π i : Fin (m + 1)) : ℕ) < m := by
          have h3 := ((P.dropSelf h1).π ⟨i, hi⟩).isLt
          rw [hπv] at h3
          exact h3
        rw [dif_pos hi, dif_pos hπi]
        have e : (⟨(P.π i : ℕ), hπi⟩ : Fin m) = (P.dropSelf h1).π ⟨i, hi⟩ :=
          Fin.ext (hπv ⟨i, hi⟩).symm
        rw [e]
        exact P''.symm _
      · have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        subst this
        rw [h1']
        simp
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        exact P''.avoid _
      · rw [dif_neg hi]
        simp only [List.mem_singleton]
        exact (stepT_ne_ω D _).symm
    · intro i j hji hjπ
      have hil := i.isLt
      have hjl := j.isLt
      by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
      · rw [dif_pos hi, dif_pos hj]
        refine P''.disj ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hji (Fin.ext (Fin.mk.inj e)))
          (fun e => hjπ (Fin.ext ?_))
        have h3 := congrArg Fin.val e
        change (j : ℕ) = ((P.dropSelf h1).π ⟨i, hi⟩ : ℕ) at h3
        rw [hπv] at h3
        exact h3
      · rw [dif_pos hi, dif_neg hj]
        intro x hx hx'
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((P''.isPath _).mem_verts hx)
      · rw [dif_neg hi, dif_pos hj]
        intro x hx' hx
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((P''.isPath _).mem_verts hx)
      · exfalso
        exact hji (Fin.ext (by omega))
  have hS : L'.S = insert (D.t (Fin.last m)) P''.S := by
    ext x
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset, hL', skipDisc_ω]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inr (Or.inl h)
      · by_cases him : (i : ℕ) < m
        · rw [dif_pos him] at hi
          exact Or.inr (Or.inr ⟨_, hi⟩)
        · rw [dif_neg him, List.mem_singleton] at hi
          exact Or.inl hi
    · rintro (h | h | ⟨j, hj⟩)
      · refine Or.inr ⟨Fin.last m, ?_⟩
        rw [dif_neg (show ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < m by simp), h]
        exact List.mem_singleton_self _
      · exact Or.inl h
      · refine Or.inr ⟨⟨j, by omega⟩, ?_⟩
        rw [dif_pos j.isLt]
        exact hj
  have hlast : (P.dropSelf h1).π ⟨m - 1, by omega⟩ = finRotate m ⟨m - 1, by omega⟩ := by
    apply Fin.ext
    rw [hπv, Pairing.val_finRotate]
    show (P.π ⟨m - 1, by omega⟩ : ℕ) = (m - 1 + 1) % m
    rw [h2, Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.mod_self]
  have hC1 := hCL _ hlast
  refine ⟨L', ?_, ?_⟩
  · 
    show D.Γ.IsTutte L'.S
    rw [hS]
    intro u hu
    have hu' := Finset.mem_sdiff.1 hu
    by_cases huR : u ∈ D.skipR
    · obtain ⟨hc, hsub, hsub'⟩ := D.skip_comp_att_in hm0 hTW hωT huR
      have huT : u ∈ (D.skipDisc hm0).Γ.verts \ P''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm0 huR,
          fun h => hu'.2 (Finset.mem_insert_of_mem h)⟩
      by_cases hsa : D.t (Fin.last m) ∈ D.Γ.att (insert (D.t (Fin.last m)) P''.S) u
      · obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hwR := D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _)
          huR w hw
        have h2' : ((D.skipDisc hm0).Γ.att P''.S u).card ≤ 2 :=
          hC1 u huT ⟨w, by rw [hc]; exact hw, D.skip_seg hm0 hwR hws⟩
        calc (D.Γ.att (insert (D.t (Fin.last m)) P''.S) u).card
            ≤ (insert (D.t (Fin.last m)) ((D.skipDisc hm0).Γ.att P''.S u)).card :=
              Finset.card_le_card hsub
          _ ≤ ((D.skipDisc hm0).Γ.att P''.S u).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by omega
      · exact le_trans (Finset.card_le_card (hsub' hsa)) (hT u huT)
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT huR)) (by simp)
  · 
    intro i hi
    have hPi : (P.π i : ℕ) = ((i : ℕ) + 1) % (m + 1) := by rw [hi, Pairing.val_finRotate]
    have hlt := i.isLt
    have hi1 : (i : ℕ) + 1 < m := by
      by_contra hcon
      rcases (show (i : ℕ) = m - 1 ∨ (i : ℕ) = m by omega) with e | e
      · have h0 : (P.π i : ℕ) = 0 := by
          have : i = ⟨m - 1, by omega⟩ := Fin.ext e
          rw [this, h2]
        rw [h0, e, Nat.sub_add_cancel (show 1 ≤ m by omega),
          Nat.mod_eq_of_lt (show m < m + 1 by omega)] at hPi
        omega
      · have h0 : (P.π i : ℕ) = m := by
          have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; exact e)
          rw [this, h1', Fin.val_last]
        rw [h0, e, Nat.mod_self] at hPi
        omega
    have hPi' : (P.π i : ℕ) = (i : ℕ) + 1 := by
      rw [hPi, Nat.mod_eq_of_lt (show (i : ℕ) + 1 < m + 1 by omega)]
    have hjleaf : (P.dropSelf h1).π ⟨i, by omega⟩ = finRotate m ⟨i, by omega⟩ := by
      apply Fin.ext
      rw [hπv, Pairing.val_finRotate]
      show (P.π i : ℕ) = ((i : ℕ) + 1) % m
      rw [hPi', Nat.mod_eq_of_lt hi1]
    have hCj := hCL _ hjleaf
    show D.Γ.Controls L'.S (D.seg i)
    rw [hS, PGraph.controls_iff]
    intro x hx hxS
    have hxS' := Finset.mem_sdiff.1 hxS
    by_cases hxR : x ∈ D.skipR
    · obtain ⟨-, -, hsub'⟩ := D.skip_comp_att_in hm0 hTW hωT hxR
      have hxT : x ∈ (D.skipDisc hm0).Γ.verts \ P''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm0 hxR,
          fun h => hxS'.2 (Finset.mem_insert_of_mem h)⟩
      have hxseg : x ∈ (D.skipDisc hm0).seg ⟨i, by omega⟩ :=
        D.sub_seg_lt D.skipW D.skipW_sub D.ω_mem_skipW hm0 (Nat.le_succ m) D.skipW_t
          D.skipR_hcon (Finset.mem_insert_of_mem hxR) i hi1 hx
      have hsa : D.t (Fin.last m) ∉ D.Γ.att (insert (D.t (Fin.last m)) P''.S) x := by
        intro hsa
        obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hpath : D.Γ.IsPathFT (P''.path ⟨i, by omega⟩) (D.t i)
            (D.t ⟨(i : ℕ) + 1, by omega⟩) := by
          have h := hind.isPathFT (P''.isPath ⟨i, by omega⟩)
          have e : Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π ⟨i, by omega⟩) =
              (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) := by
            apply Fin.ext
            show ((P.dropSelf h1).π ⟨i, by omega⟩ : ℕ) = (i : ℕ) + 1
            rw [hπv]
            exact hPi'
          rw [show (D.skipDisc hm0).t ((P.dropSelf h1).π ⟨i, by omega⟩) =
            D.t ⟨(i : ℕ) + 1, by omega⟩ from congrArg D.t e] at h
          exact h
        have hxP : x ∉ P''.path ⟨i, by omega⟩ :=
          fun h => hxS'.2 (Finset.mem_insert_of_mem (hPS _ _ h))
        have hsP : D.t (Fin.last m) ∉ P''.path ⟨i, by omega⟩ := fun h => hsT (hPS _ _ h)
        have hr : D.ReachOff {z | z ∈ P''.path ⟨i, by omega⟩} x (D.t (Fin.last m)) := by
          have hxw := (D.Γ.mem_comp.1 hw).2
          have hw' := Finset.mem_sdiff.1 (D.Γ.mem_comp.1 hw).1
          unfold ReachOff
          refine Relation.ReflTransGen.tail (D.Γ.reachIn_mono ?_ hxw) ⟨hws, ?_, ?_⟩
          · intro z hz
            have hz' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hz)
            simp only [Set.mem_setOf_eq]
            exact ⟨hz'.1, fun e => hz'.2 (by rw [e]; exact Finset.mem_insert_of_mem hωT),
              fun h => hz'.2 (Finset.mem_insert_of_mem (hPS _ _ h))⟩
          · simp only [Set.mem_setOf_eq]
            exact ⟨hw'.1, fun e => hw'.2 (by rw [e]; exact Finset.mem_insert_of_mem hωT),
              fun h => hw'.2 (Finset.mem_insert_of_mem (hPS _ _ h))⟩
          · simp only [Set.mem_setOf_eq]
            exact ⟨D.Γ.adj_mem' hws, stepT_ne_ω D _, hsP⟩
        have hac : i < (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) := by
          rw [Fin.lt_iff_val_lt_val]
          show (i : ℕ) < (i : ℕ) + 1
          omega
        exact D.seg_separate hac hpath (P''.avoid _) ⟨le_refl i, hac⟩
          (Or.inl (by rw [Fin.le_iff_val_le_val]; show (i : ℕ) + 1 ≤ m; omega))
          hx (D.t_mem_seg _) hxP hsP hr
      calc (D.Γ.att (insert (D.t (Fin.last m)) P''.S) x).card
          ≤ ((D.skipDisc hm0).Γ.att P''.S x).card := Finset.card_le_card (hsub' hsa)
        _ ≤ 2 := (PGraph.controls_iff _).1 hCj x hxseg hxT
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT hxR)) (by simp)

end PDisc

end GNW
end Source_DiscLemma1Step

section Source_DiscL2GeoA
open Classical

namespace GNW

namespace GeoA

variable {V : Type*}

 

 
lemma ga_merged_around (G : PGraph V) (SD : G.SubData) {u0 v0 x y : V} (h0 : G.adj u0 v0)
    (hx : x ∉ SD.W) (h : G.Merged SD u0 v0 y x) {z : V} (hz : G.adj x z) :
    G.Merged SD u0 v0 x z ∧ G.Merged SD u0 v0 z x := by
  have hyx : G.adj y x := G.merged_adj SD h0 h
  have hnK : ∀ w, ¬ SD.K x w := fun w hK => hx (SD.K_mem hK)
  have key : ∀ n, G.Merged SD u0 v0 ((G.rot x)^[n] y) x := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact PGraph.Merged.cross (PGraph.Merged.step ih) (hnK _)
  obtain ⟨n, hn⟩ := G.rot_orbit (G.adj_symm hyx) hz
  have hzx : G.Merged SD u0 v0 z x := by rw [← hn]; exact key n
  exact ⟨PGraph.Merged.cross hzx (fun hK => hnK z (SD.K_symm hK)), hzx⟩

section ext

variable {m : ℕ} (E : ExtData V m)

lemma ga_qi_mem {k : ℕ} (hk : k < E.Q.length) : E.qi k ∈ E.Q := by
  show E.Q.getD k E.D.ω ∈ E.Q
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

lemma ga_qi_ne_ω {k : ℕ} (hk : k < E.Q.length) : E.qi k ≠ E.D.ω :=
  fun h => E.hQω (h ▸ ga_qi_mem E hk)

lemma ga_qi_zero : E.qi 0 = E.D.t ⟨m, by omega⟩ := by
  have h := E.hQ.2.1
  rw [List.head?_eq_getElem?] at h
  unfold ExtData.qi
  rw [List.getD_eq_getElem?_getD, h]
  rfl

lemma ga_qi_adj {k : ℕ} (hk : k + 1 < E.Q.length) : E.D.Γ.adj (E.qi k) (E.qi (k + 1)) := by
  show E.D.Γ.adj (E.Q.getD k E.D.ω) (E.Q.getD (k + 1) E.D.ω)
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk]
  exact List.isChain_iff_getElem.mp E.hQ.1.2.1 k hk

lemma ga_rot_ω_tm1 :
    E.D.Γ.rot E.D.ω (E.D.t ⟨m - 1, by omega⟩) = E.D.t ⟨m, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  have hm := E.hm
  rw [← E.D.tN_of_lt hn (j := m - 1) (by omega), E.D.rot_tN hn,
    E.D.tN_of_lt hn (j := m - 1 + 1) (by omega)]
  congr 1
  apply Fin.ext
  show m - 1 + 1 = m
  omega

 
lemma ga_merged_Q (k : ℕ) (hk : k < E.Q.length) {z : V} (hz : E.D.Γ.adj (E.qi k) z) :
    E.D.Γ.Merged (E.D.subData E.W E.W_sub) (E.D.t ⟨m - 1, by omega⟩) E.D.ω (E.qi k) z := by
  have hm1 : m - 1 < m + 2 := by omega
  have h0 : E.D.Γ.adj (E.D.t ⟨m - 1, hm1⟩) E.D.ω := E.D.Γ.adj_symm (E.D.t_adj _)
  have hQW : ∀ j < E.Q.length, E.qi j ∉ (E.D.subData E.W E.W_sub).W := by
    intro j hj h
    rcases Finset.mem_insert.1 h with h | h
    · exact ga_qi_ne_ω E hj h
    · exact (Finset.mem_filter.1 h).2.2.1 (ga_qi_mem E hj)
  have hstart : E.D.Γ.Merged (E.D.subData E.W E.W_sub) (E.D.t ⟨m - 1, hm1⟩) E.D.ω
      E.D.ω (E.qi 0) := by
    have h := PGraph.Merged.step (PGraph.Merged.base (P := E.D.Γ) (D := E.D.subData E.W E.W_sub)
      (u0 := E.D.t ⟨m - 1, hm1⟩) (v0 := E.D.ω))
    rw [ga_rot_ω_tm1 E, ← ga_qi_zero E] at h
    exact h
  induction k generalizing z with
  | zero => exact (ga_merged_around _ _ h0 (hQW 0 hk) hstart hz).1
  | succ k ih =>
    have h1 := ih (by omega) (ga_qi_adj E hk)
    exact (ga_merged_around _ _ h0 (hQW _ hk) h1 hz).1

 
lemma ga_mem_old_seg_of_adj {w : V} (hw : w ∈ E.Lset) {k : ℕ} (hk : k < E.Q.length)
    (hadj : E.D.Γ.adj (E.qi k) w) : w ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ := by
  have hm := E.hm
  have h0 : E.D.Γ.adj (E.D.t ⟨m - 1, by omega⟩) E.D.ω := E.D.Γ.adj_symm (E.D.t_adj _)
  have hwW : w ∈ E.W := Finset.mem_insert_of_mem hw
  have hwω : w ≠ E.D.ω := (Finset.mem_filter.1 hw).2.1
  have htW : E.D.t ⟨m - 1, by omega⟩ ∈ E.W := (E.t_mem_W _).2 (by show m - 1 < m; omega)
  refine ⟨hwω, ?_⟩
  show (E.D.Γ.restrict (E.D.subData E.W E.W_sub)).OnFace (E.D.t ⟨m - 1, by omega⟩) E.D.ω w
  exact E.D.Γ.merged_onFace (E.D.subData E.W E.W_sub) h0 ⟨h0, htW, E.ω_mem_W⟩
    PGraph.Merged.base (ga_merged_Q E k hk hadj) hwW
    (E.D.sub_deg E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon hwW hwω)
    (PGraph.reachIn_trans _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon htW)
      (PGraph.reachIn_symm _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon hwW)))

end ext

 
lemma ga_split_first {Pr : V → Prop} : ∀ (l : List V), (∃ z ∈ l, Pr z) →
    ∃ l₁ z l₂, l = l₁ ++ z :: l₂ ∧ Pr z ∧ ∀ v ∈ l₁, ¬ Pr v
  | [], ⟨_, hz, _⟩ => absurd hz (by simp)
  | c :: t, ⟨z, hz, hPz⟩ => by
    by_cases hc : Pr c
    · exact ⟨[], c, t, rfl, hc, by simp⟩
    · have ht : ∃ z ∈ t, Pr z := by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hPz hc
        · exact ⟨z, hz, hPz⟩
      obtain ⟨l₁, z', l₂, he, hz', h1⟩ := ga_split_first t ht
      refine ⟨c :: l₁, z', l₂, by simp [he], hz', fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hc
      · exact h1 v hv

 
lemma ga_first {G : PGraph V} {Pr : V → Prop} {l : List V} {x y : V} (hl : G.IsPathFT l x y)
    (hx : ¬ Pr x) (hz : ∃ z ∈ l, Pr z) :
    ∃ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ ∧ (∀ v ∈ l₁, ¬ Pr v) ∧ ¬ Pr a ∧ Pr b ∧ G.adj a b := by
  obtain ⟨l₁, b, l₂, he, hb, h1⟩ := ga_split_first l hz
  rcases List.eq_nil_or_concat l₁ with h | ⟨l₀, a, rfl⟩
  · subst h
    have : b = x := by
      have h2 := hl.2.1
      rw [he] at h2
      simpa using h2
    exact absurd (this ▸ hb) hx
  · have ha : ¬ Pr a := h1 a (by simp)
    have hab : G.adj a b := by
      have hc := hl.1.2.1
      rw [he] at hc
      exact List.isChain_pair.1 (hc.subsegment ⟨l₀, l₂, by simp⟩)
    exact ⟨l₀, a, b, l₂, by simp [he], fun v hv => h1 v (by simp [hv]), ha, hb, hab⟩

 
lemma ga_two_att (G : PGraph V) (S : Finset V) (u : V) {P : List V} {x y : V}
    (hP : G.IsPathFT P x y) (hx : x ∈ S) (hy : y ∈ S) (hmeet : ∃ z ∈ P, z ∈ G.comp S u) :
    ∃ p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ p ∈ G.att S u ∧ q ∈ G.att S u := by
  obtain ⟨l₁, p, z, l₂, hl, -, hp, hz, hpz⟩ :=
    ga_first (Pr := fun v => v ∈ G.comp S u) hP (G.not_mem_comp_of_mem hx) hmeet
  subst hl
  have hz' : z ∈ G.comp S u := hz
  have hpatt : p ∈ G.att S u := by
    rcases G.mem_comp_or_att_of_adj hz' (G.adj_symm hpz) with h | h
    · exact absurd h hp
    · exact h
  have hP2 : G.IsPathFT (z :: l₂) z y :=
    (show G.IsPathFT ([p] ++ z :: l₂) p y from hP.split.2).split.2
  obtain ⟨m₁, a, q, m₂, hm, -, ha, hq, haq⟩ :=
    ga_first (Pr := fun v => v ∉ G.comp S u) hP2 (fun h => h hz')
      ⟨y, hP2.last_mem, G.not_mem_comp_of_mem hy⟩
  have ha' : a ∈ G.comp S u := by
    by_contra h
    exact ha h
  have hqatt : q ∈ G.att S u := by
    rcases G.mem_comp_or_att_of_adj ha' haq with h | h
    · exact absurd h hq
    · exact h
  have hqz : q ∈ z :: l₂ := by rw [hm]; simp
  have hnd := hP.1.2.2.1
  have hpnot : p ∉ z :: l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  refine ⟨p, q, by simp, List.mem_append_right _ (List.mem_cons_of_mem _ hqz), ?_, hpatt, hqatt⟩
  rintro rfl
  exact hpnot hqz

end GeoA

open GeoA

namespace PDisc

variable {V : Type*}

 
theorem ctrl_far {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')
    (L : E.D.Linkage π'.extendLast)
    (hsame : ∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i)
    (hnew : ∀ x ∈ L.path ⟨m, by omega⟩, x ∈ E.Q ∨ x ∉ E.Lset ∨
        (x ∉ P'.sel ∧ ∃ w ∈ E.old.Γ.comp P'.S x, ∃ q ∈ E.Q, E.D.Γ.adj w q))
    (c : Fin m) (hc : (c : ℕ) + 1 < m) (hC : P'.Ctrl c)
    (hsep : ∀ x ∈ E.D.seg (Fin.castLE (by omega) c), x ∉ P'.sel →
      ¬ E.D.ReachOff {z | z ∈ P'.sel} x (E.D.t ⟨m, by omega⟩)) :
    L.Ctrl (Fin.castLE (by omega) c) := by
  have hm := E.hm
  
  have hPL : ∀ x ∈ P'.sel, x ∈ L.sel := by
    intro x hx
    obtain ⟨i, hi⟩ := P'.mem_sel.1 hx
    exact L.mem_sel.2 ⟨Fin.castLE (by omega) i, by rw [hsame]; exact hi⟩
  have hselL : ∀ x ∈ P'.sel, x ∈ E.Lset := fun x hx => E.peel_sel_Lset P' hx
  
  have hN : E.D.Γ.IsPathFT (L.path ⟨m, by omega⟩) (E.D.t ⟨m, by omega⟩)
      (E.D.t ⟨m + 1, by omega⟩) := by
    have h := L.isPath ⟨m, by omega⟩
    rwa [Pairing.extendLast_m] at h
  have hNsym : L.path ⟨m + 1, by omega⟩ = (L.path ⟨m, by omega⟩).reverse := by
    have h := L.symm ⟨m, by omega⟩
    rwa [Pairing.extendLast_m] at h
  have hNsel : ∀ x ∈ L.path ⟨m, by omega⟩, x ∉ P'.sel := by
    intro x hxN hxs
    obtain ⟨i, hi⟩ := P'.mem_sel.1 hxs
    have hi' := i.isLt
    have hi2 := (π'.π i).isLt
    have hne1 : (⟨m, by omega⟩ : Fin (m + 2)) ≠ Fin.castLE (by omega) i := by
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE] at h'
      omega
    have hne2 : (⟨m, by omega⟩ : Fin (m + 2)) ≠ π'.extendLast.π (Fin.castLE (by omega) i) := by
      rw [Pairing.extendLast_lt]
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE] at h'
      omega
    exact L.disj (Fin.castLE (by omega) i) ⟨m, by omega⟩ hne1 hne2 (by rw [hsame]; exact hi) hxN
  have hNR : ∀ x ∈ L.path ⟨m, by omega⟩,
      x ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ P'.sel}} :=
    fun x hx => ⟨hN.mem_verts hx, fun h => L.avoid _ (h ▸ hx), hNsel x hx⟩
  have hQR : ∀ x ∈ E.Q, x ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ P'.sel}} :=
    fun x hx => ⟨E.hQ.mem_verts hx, fun h => E.hQω (h ▸ hx),
      fun h => E.peel_Lset_not_Q (hselL x h) hx⟩
  have hreachN : ∀ x ∈ L.path ⟨m, by omega⟩,
      E.D.ReachOff {z | z ∈ P'.sel} (E.D.t ⟨m, by omega⟩) x :=
    fun x hx => PGraph.peel_reach_prefix hN hx hNR
  have hreachQ : ∀ x ∈ E.Q, E.D.ReachOff {z | z ∈ P'.sel} (E.D.t ⟨m, by omega⟩) x :=
    fun x hx => PGraph.peel_reach_prefix E.hQ hx hQR
  have hsubR : ∀ y ∈ E.D.Γ.verts \ L.S,
      y ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ P'.sel}} := by
    intro y hy
    have hy' := Finset.mem_sdiff.1 hy
    exact ⟨hy'.1, fun h => hy'.2 (h ▸ L.ω_mem_S),
      fun h => hy'.2 (Finset.mem_insert_of_mem (hPL y h))⟩
  
  show E.D.Γ.Controls L.S (E.D.seg (Fin.castLE (by omega) c))
  rw [E.D.Γ.controls_iff]
  intro w hwseg hwS'
  have hwS : w ∉ L.S := (Finset.mem_sdiff.1 hwS').2
  have hwsel : w ∉ P'.sel := fun h => hwS (Finset.mem_insert_of_mem (hPL w h))
  have hsepw := hsep w hwseg hwsel
  have hnotQ : ∀ y, E.D.ReachOff {z | z ∈ P'.sel} w y → y ∉ E.Q := fun y hy hyQ =>
    hsepw (E.D.Γ.reachIn_trans hy (E.D.Γ.reachIn_symm (hreachQ y hyQ)))
  have hnotN : ∀ y, E.D.ReachOff {z | z ∈ P'.sel} w y → y ∉ L.path ⟨m, by omega⟩ :=
    fun y hy hyN => hsepw (E.D.Γ.reachIn_trans hy (E.D.Γ.reachIn_symm (hreachN y hyN)))
  have hcompR : ∀ z ∈ E.D.Γ.comp L.S w, E.D.ReachOff {z | z ∈ P'.sel} w z := by
    intro z hz
    exact E.D.Γ.reachIn_mono (fun y hy => hsubR y hy) (E.D.Γ.mem_comp.1 hz).2
  
  have hattsel : ∀ p ∈ E.D.Γ.att L.S w, p ∈ P'.sel := by
    intro p hp
    have hpω : p ≠ E.D.ω := fun h => L.ω_not_mem_att w (h ▸ hp)
    obtain ⟨hpS, z, hz, hzp⟩ := E.D.Γ.mem_att.1 hp
    have hzR := hcompR z hz
    have hzR' := hsubR z (E.D.Γ.comp_subset _ _ hz)
    have hpsel : p ∈ L.sel := (L.mem_S.1 hpS).resolve_left hpω
    obtain ⟨j, hj⟩ := L.mem_sel.1 hpsel
    have hj' := j.isLt
    rcases (show (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1 by omega) with h | h | h
    · have e : j = Fin.castLE (by omega) (⟨j, h⟩ : Fin m) := Fin.ext rfl
      rw [e, hsame] at hj
      exact P'.mem_sel.2 ⟨_, hj⟩
    · exfalso
      rw [show j = ⟨m, by omega⟩ from Fin.ext h] at hj
      exact hnotN p (E.D.Γ.reachIn_trans hzR (E.D.Γ.reachIn_of_adj hzp hzR' (hNR p hj))) hj
    · exfalso
      rw [show j = ⟨m + 1, by omega⟩ from Fin.ext h, hNsym, List.mem_reverse] at hj
      exact hnotN p (E.D.Γ.reachIn_trans hzR (E.D.Γ.reachIn_of_adj hzp hzR' (hNR p hj))) hj
  
  have hLinv : ∀ y, E.D.ReachOff {z | z ∈ P'.sel} w y → (w ∈ E.Lset ↔ y ∈ E.Lset) := by
    intro y hy
    unfold PDisc.ReachOff PGraph.ReachIn at hy
    induction hy with
    | refl => exact Iff.rfl
    | @tail b d hwb hbd ih =>
      have hwd := Relation.ReflTransGen.tail hwb hbd
      obtain ⟨hadj, ⟨-, hbω, -⟩, ⟨-, hdω, -⟩⟩ := hbd
      have hbQ : b ∉ E.Q := hnotQ b hwb
      have hdQ : d ∉ E.Q := hnotQ d hwd
      rw [ih]
      exact ⟨fun hb => E.peel_Lset_adj hb hadj hdω hdQ,
        fun hd => E.peel_Lset_adj hd (E.D.Γ.adj_symm hadj) hbω hbQ⟩
  by_cases hne : (E.D.Γ.att L.S w).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨-, z0, hz0, hz0p⟩ := E.D.Γ.mem_att.1 hp0
  have hz0ω : z0 ≠ E.D.ω := fun h => E.D.Γ.not_mem_of_mem_comp hz0 (h ▸ L.ω_mem_S)
  have hz0L : z0 ∈ E.Lset := E.peel_Lset_adj (hselL p0 (hattsel p0 hp0)) (E.D.Γ.adj_symm hz0p)
    hz0ω (hnotQ z0 (hcompR z0 hz0))
  have hwL : w ∈ E.Lset := (hLinv z0 (hcompR z0 hz0)).2 hz0L
  have hcompL : ∀ z ∈ E.D.Γ.comp L.S w, z ∈ E.Lset := fun z hz => (hLinv z (hcompR z hz)).1 hwL
  have holdv : ∀ z ∈ E.D.Γ.comp L.S w, z ∈ E.old.Γ.verts \ P'.S := by
    intro z hz
    have hzS := E.D.Γ.not_mem_of_mem_comp hz
    refine Finset.mem_sdiff.2 ⟨(show z ∈ E.W from Finset.mem_insert_of_mem (hcompL z hz)),
      fun h => hzS ?_⟩
    rcases P'.mem_S.1 h with h | h
    · rw [h]; exact L.ω_mem_S
    · exact Finset.mem_insert_of_mem (hPL z h)
  have holdr : ∀ z ∈ E.D.Γ.comp L.S w, E.old.Γ.ReachIn ↑(E.old.Γ.verts \ P'.S) w z := by
    intro z hz
    have h := E.D.Γ.reachIn_comp (E.D.Γ.mem_comp.1 hz).2
    have h1 := E.peel_old_inducedIn.reachIn_of h
      (fun y hy => (Finset.mem_sdiff.1 (holdv y hy)).1)
    exact E.old.Γ.reachIn_mono (fun y hy => holdv y hy) h1
  have hsub : E.D.Γ.att L.S w ⊆ E.old.Γ.att P'.S w := by
    intro p hp
    have hpsel := hattsel p hp
    obtain ⟨-, z, hz, hzp⟩ := E.D.Γ.mem_att.1 hp
    have hpW : p ∈ E.W := Finset.mem_insert_of_mem (hselL p hpsel)
    exact E.old.Γ.mem_att.2 ⟨P'.mem_S.2 (Or.inr hpsel), z,
      E.old.Γ.mem_comp.2 ⟨holdv z hz, holdr z hz⟩,
      ⟨hzp, (Finset.mem_sdiff.1 (holdv z hz)).1, hpW⟩⟩
  have hwold : w ∈ E.old.Γ.verts \ P'.S := holdv w (E.D.Γ.mem_comp_self hwS')
  have hwseg' : w ∈ E.old.seg c :=
    E.D.sub_seg_lt E.W E.W_sub E.ω_mem_W (by omega) (by omega) E.t_mem_W E.peel_hcon
      (Finset.mem_insert_of_mem hwL) (Fin.castLE (by omega) c) hc hwseg
  calc (E.D.Γ.att L.S w).card ≤ (E.old.Γ.att P'.S w).card := Finset.card_le_card hsub
    _ ≤ 2 := hC w hwold ⟨w, E.old.Γ.mem_comp_self hwold, hwseg'⟩

 
theorem attEdge_mem_oldSeg {m : ℕ} (E : ExtData V m) {k : ℕ} {w : V}
    (h : E.AttEdge k w) : w ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ :=
  ga_mem_old_seg_of_adj E h.2.1 h.1 h.2.2

 

theorem OuterSpec.toOld_of_sep {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {a s : Fin (m + 2)} (hsa : s < a) (ham : (a : ℕ) < m)
    {P R : List V} {y : V} (hP : D.Γ.IsPathFT P (D.t a) (D.t ⟨m + 1, by omega⟩)) (hPω : D.ω ∉ P)
    (hR : D.Γ.IsPathFT R (D.t s) y) (hRω : D.ω ∉ R) (hdisj : List.Disjoint P R) :
    (∀ x ∈ R, x ∉ E.Q ∧ x ∉ Pd ∧ x ∈ E.Lset) ∧ E.old.Γ.IsPathFT R (D.t s) y := by
  have hsa' : (s : ℕ) < a := hsa
  have hRP : ∀ x ∈ R, x ∉ P := fun x hx hxP => hdisj hxP hx
  
  have hRQ : ∀ x ∈ R, x ∉ E.Q := by
    intro x hx hxQ
    have hr : D.ReachOff {z | z ∈ P} x (D.t s) :=
      D.Γ.reachIn_symm (PGraph.peel_reach_prefix hR hx
        (fun z hz => ⟨hR.mem_verts hz, fun h => hRω (h ▸ hz), hRP z hz⟩))
    exact D.seg_separate (a := a) (c := ⟨m + 1, by omega⟩)
      (Fin.lt_def.2 (by show (a : ℕ) < m + 1; omega)) hP hPω
      (j := ⟨m, by omega⟩) (j' := s)
      ⟨Fin.le_def.2 (by show (a : ℕ) ≤ m; omega), Fin.lt_def.2 (by show m < m + 1; omega)⟩
      (Or.inr hsa) (hO.hQ x hxQ) (D.t_mem_seg s) (hRP x hx) (hRP _ hR.first_mem) hr
  
  have hRPd : ∀ x ∈ R, x ∉ Pd := by
    intro x hx hxPd
    obtain ⟨r, -, hr⟩ := hO.hroot x hxPd
    have hreach : D.ReachOff {z | z ∈ E.Q} x (D.t s) :=
      D.Γ.reachIn_symm (PGraph.peel_reach_prefix hR hx
        (fun z hz => ⟨hR.mem_verts hz, fun h => hRω (h ▸ hz), hRQ z hz⟩))
    exact hO.hPdt s (hr _ hreach).1
  
  have hRE : E.D.Γ.IsPathFT R (D.t s) y := by
    rw [hO.hΓ]
    refine ⟨(D.Γ.restrict_isPath_iff _).2 ⟨hR.1, fun x hx => ?_, fun u v huv => ?_⟩, hR.2.1,
      hR.2.2⟩
    · exact Finset.mem_sdiff.2 ⟨hR.mem_verts hx, hRPd x hx⟩
    · have hu : u ∈ R := huv.subset (by simp)
      have hv : v ∈ R := huv.subset (by simp)
      exact ⟨List.isChain_pair.1 (hR.1.2.1.subsegment huv),
        Finset.mem_sdiff.2 ⟨hR.mem_verts hu, hRPd u hu⟩,
        Finset.mem_sdiff.2 ⟨hR.mem_verts hv, hRPd v hv⟩⟩
  have hRω' : ∀ x ∈ R, x ≠ E.D.ω := by
    intro x hx h
    rw [hO.hω] at h
    exact hRω (h ▸ hx)
  
  have hRL : ∀ x ∈ R, x ∈ E.Lset := by
    intro x hx
    refine E.peel_mem_Lset.2 ⟨hRE.mem_verts hx, hRω' x hx, hRQ x hx, s, by omega, ?_⟩
    rw [hO.ht]
    exact PGraph.peel_reach_prefix hRE hx (fun z hz => ⟨hRE.mem_verts hz, hRω' z hz, hRQ z hz⟩)
  refine ⟨fun x hx => ⟨hRQ x hx, hRPd x hx, hRL x hx⟩, ?_⟩
  exact E.peel_old_inducedIn.isPathFT_of hRE (fun z hz => Finset.mem_insert_of_mem (hRL z hz))

 

theorem OuterSpec.tightPrefix {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {a : Fin (m + 2)} (ham : (a : ℕ) < m) {A : List V}
    (hA : D.Γ.IsPathFT A (D.t a) (D.t ⟨m + 1, by omega⟩)) (hAω : D.ω ∉ A) :
    ∃ A'' z'', A'' <+: A ∧ E.old.Γ.IsPathFT A'' (D.t a) z'' ∧
      z'' ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ ∧
      ∀ x ∈ A'', x ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ → x = z'' := by
  have hEv : ∀ x, x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts \ Pd := by
    intro x; rw [hO.hΓ]; exact Iff.rfl
  have hEadj : ∀ x x', E.D.Γ.adj x x' ↔
      (D.Γ.adj x x' ∧ x ∈ D.Γ.verts \ Pd ∧ x' ∈ D.Γ.verts \ Pd) := by
    intro x x'; rw [hO.hΓ]; exact Iff.rfl
  have hED : E.D.Γ.InducedIn D.Γ := by
    rw [hO.hΓ]
    exact D.Γ.inducedIn_restrict _ (fun _ _ h hu hv => ⟨h, hu, hv⟩)
  have hInd : E.old.Γ.InducedIn D.Γ := E.peel_old_inducedIn.trans hED
  have htaL : D.t a ∈ E.Lset := by
    rw [← hO.ht]; exact E.peel_t_mem_Lset a ham
  have hlastL : D.t ⟨m + 1, by omega⟩ ∉ E.Lset := by
    intro h
    apply E.peel_Lset_not_Q h
    rw [← hO.ht]
    exact E.hQ.last_mem
  
  obtain ⟨l₁, p, q, l₂, hsplit, hl₁, hpL', hqL, hpq⟩ :=
    ga_first (Pr := fun v => v ∉ E.Lset) hA (fun h => h htaL)
      ⟨_, hA.last_mem, hlastL⟩
  have hpL : p ∈ E.Lset := by
    by_contra h
    exact hpL' h
  have hpPd : p ∈ D.Γ.verts \ Pd := (hEv p).1 (E.peel_Lset_verts hpL)
  have hqA : q ∈ A := by rw [hsplit]; simp
  have hqPd : q ∉ Pd := by
    intro hq
    obtain ⟨r, hrQ, hr⟩ := hO.hroot q hq
    rcases (hr q (D.Γ.reachIn_refl _ q)).2 p (D.Γ.adj_symm hpq) with h | h
    · exact (Finset.mem_sdiff.1 hpPd).2 h
    · exact E.peel_Lset_not_Q hpL (h ▸ hrQ)
  have hqω : q ≠ E.D.ω := by
    rw [hO.hω]; rintro rfl; exact hAω hqA
  have hqQ : q ∈ E.Q := by
    by_contra hqQ
    exact hqL (E.peel_Lset_adj hpL ((hEadj p q).2 ⟨hpq, hpPd,
      Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' hpq, hqPd⟩⟩) hqω hqQ)
  obtain ⟨kq, hkq, hkqe⟩ := List.mem_iff_getElem.1 hqQ
  have hqi : E.qi kq = q := by
    show E.Q.getD kq E.D.ω = q
    rw [List.getD_eq_getElem _ _ hkq]; exact hkqe
  have hpseg : p ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ :=
    ga_mem_old_seg_of_adj E hpL hkq
      (by rw [hqi]; exact (hEadj q p).2 ⟨D.Γ.adj_symm hpq,
        Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' hpq, hqPd⟩, hpPd⟩)
  
  have hl₁L : ∀ v ∈ l₁ ++ [p], v ∈ E.Lset := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · by_contra h
      exact hl₁ v hv h
    · rw [List.mem_singleton.1 hv]; exact hpL
  have hA1 : D.Γ.IsPathFT (l₁ ++ [p]) (D.t a) p := by
    have h := hA
    rw [hsplit] at h
    exact h.split.1
  have hold1 : E.old.Γ.IsPathFT (l₁ ++ [p]) (D.t a) p :=
    hInd.isPathFT_of hA1 (fun v hv => Finset.mem_insert_of_mem (hl₁L v hv))
  
  obtain ⟨n₁, z'', n₂, he, hz'', hn₁⟩ :=
    ga_split_first (Pr := fun v => v ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩) (l₁ ++ [p])
      ⟨p, by simp, hpseg⟩
  refine ⟨n₁ ++ [z''], z'', ?_, ?_, hz'', ?_⟩
  · have h1 : n₁ ++ [z''] <+: l₁ ++ [p] := ⟨n₂, by rw [he]; simp⟩
    have h2 : l₁ ++ [p] <+: A := ⟨q :: l₂, by rw [hsplit]; simp⟩
    exact h1.trans h2
  · rw [he] at hold1
    exact hold1.split.1
  · intro x hx hxs
    rcases List.mem_append.1 hx with hx | hx
    · exact absurd hxs (hn₁ x hx)
    · exact List.mem_singleton.1 hx

 
theorem OuterSpec.tight_end {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {a : Fin (m + 2)} (ham : (a : ℕ) < m) {A : List V} {z : V}
    (hA : D.Γ.IsPathFT A (D.t a) z) (hAω : D.ω ∉ A) (hz : z ∈ D.seg ⟨m, by omega⟩)
    (htight : ∀ x ∈ A, x ∈ D.seg ⟨m, by omega⟩ → x = z) :
    ∃ iz, iz < E.Q.length ∧ E.qi iz = z := by
  have hzPd : z ∉ Pd := by
    intro hzPd
    have hzQ : z ∉ E.Q := (hO.hPd z hzPd).2.2
    have hAQ : ∀ x ∈ A, x ∉ E.Q := by
      intro x hx hxQ
      have e := htight x hx (hO.hQ x hxQ)
      rw [e] at hxQ
      exact hzQ hxQ
    obtain ⟨r, -, hr⟩ := hO.hroot z hzPd
    have hreach : D.ReachOff {w | w ∈ E.Q} z (D.t a) :=
      D.Γ.reachIn_symm (PGraph.peel_reach_prefix hA hA.last_mem
        (fun w hw => ⟨hA.mem_verts hw, fun h => hAω (h ▸ hw), hAQ w hw⟩))
    exact hO.hPdt a (hr _ hreach).1
  have hzQ : z ∈ E.Q := (hO.hseg z hz).resolve_right hzPd
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 hzQ
  refine ⟨k, hk, ?_⟩
  show E.Q.getD k E.D.ω = z
  rw [List.getD_eq_getElem _ _ hk]
  exact hkz

 

theorem noCommon {k : ℕ} (hk : 2 ≤ k) (D : PDisc V (2 * k)) (Ld : D.Linkage (Pairing.direct k))
    {π : Pairing (2 * k)} (L : D.Linkage π) (hT : L.IsTutte) :
    ∀ u ∈ D.Γ.verts \ L.S, (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨2 * k - 1, by omega⟩) →
      (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨k - 1, by omega⟩) → False := by
  intro u hu ⟨w1, hw1, hs1⟩ ⟨w2, hw2, hs2⟩
  have hπ0 : (Pairing.direct k).π ⟨0, by omega⟩ = ⟨2 * k - 1, by omega⟩ :=
    Fin.ext (by show directNat k 0 = 2 * k - 1; unfold directNat; omega)
  have hπ1 : (Pairing.direct k).π ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ :=
    Fin.ext (by show directNat k (k - 1) = k; unfold directNat; omega)
  have hP1 : D.Γ.IsPathFT (Ld.path ⟨0, by omega⟩) (D.t ⟨0, by omega⟩)
      (D.t ⟨2 * k - 1, by omega⟩) := by
    have h := Ld.isPath ⟨0, by omega⟩
    rwa [hπ0] at h
  have hP2 : D.Γ.IsPathFT (Ld.path ⟨k - 1, by omega⟩) (D.t ⟨k - 1, by omega⟩)
      (D.t ⟨k, by omega⟩) := by
    have h := Ld.isPath ⟨k - 1, by omega⟩
    rwa [hπ1] at h
  have hdisj : List.Disjoint (Ld.path ⟨0, by omega⟩) (Ld.path ⟨k - 1, by omega⟩) := by
    refine Ld.disj _ _ ?_ ?_
    · intro h
      have h' := congrArg Fin.val h
      simp only at h'
      omega
    · rw [hπ0]
      intro h
      have h' := congrArg Fin.val h
      simp only at h'
      omega
  have hcompA : ∀ P : List V, (∀ z ∈ P, z ∉ D.Γ.comp L.S u) → ∀ z ∈ D.Γ.comp L.S u,
      z ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P}} := by
    intro P hP z hz
    exact ⟨D.Γ.mem_verts_of_mem_comp hz,
      fun h => D.Γ.not_mem_comp_of_mem L.ω_mem_S (h ▸ hz), fun h => hP z h hz⟩
  have hmeet1 : ∃ z ∈ Ld.path ⟨0, by omega⟩, z ∈ D.Γ.comp L.S u := by
    by_contra hne
    push Not at hne
    exact D.seg_separate (a := ⟨0, by omega⟩) (c := ⟨2 * k - 1, by omega⟩)
      (Fin.mk_lt_mk.2 (by omega)) hP1 (Ld.avoid _)
      (j := ⟨k - 1, by omega⟩) (j' := ⟨2 * k - 1, by omega⟩)
      ⟨Fin.mk_le_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega)⟩ (Or.inl le_rfl) hs2 hs1
      (fun h => hne w2 h hw2) (fun h => hne w1 h hw1)
      (D.Γ.reachIn_mono (fun z hz => hcompA _ hne z hz) (D.Γ.reachIn_of_mem_comp hw2 hw1))
  have hmeet2 : ∃ z ∈ Ld.path ⟨k - 1, by omega⟩, z ∈ D.Γ.comp L.S u := by
    by_contra hne
    push Not at hne
    exact D.seg_separate (a := ⟨k - 1, by omega⟩) (c := ⟨k, by omega⟩)
      (Fin.mk_lt_mk.2 (by omega)) hP2 (Ld.avoid _)
      (j := ⟨k - 1, by omega⟩) (j' := ⟨2 * k - 1, by omega⟩)
      ⟨le_rfl, Fin.mk_lt_mk.2 (by omega)⟩ (Or.inl (Fin.mk_le_mk.2 (by omega))) hs2 hs1
      (fun h => hne w2 h hw2) (fun h => hne w1 h hw1)
      (D.Γ.reachIn_mono (fun z hz => hcompA _ hne z hz) (D.Γ.reachIn_of_mem_comp hw2 hw1))
  obtain ⟨p1, q1, hp1, hq1, hpq1, hp1a, hq1a⟩ :=
    ga_two_att D.Γ L.S u hP1 (L.t_mem_S _) (L.t_mem_S _) hmeet1
  obtain ⟨p2, q2, hp2, hq2, hpq2, hp2a, hq2a⟩ :=
    ga_two_att D.Γ L.S u hP2 (L.t_mem_S _) (L.t_mem_S _) hmeet2
  have hne : ∀ x ∈ Ld.path ⟨0, by omega⟩, ∀ y ∈ Ld.path ⟨k - 1, by omega⟩, x ≠ y :=
    fun x hx y hy h => hdisj hx (h ▸ hy)
  have h4 : ({p1, q1, p2, q2} : Finset V) ⊆ D.Γ.att L.S u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have n1 : p1 ∉ ({q1, p2, q2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpq1, hne _ hp1 _ hp2, hne _ hp1 _ hq2⟩
  have n2 : q1 ∉ ({p2, q2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ hq1 _ hp2, hne _ hq1 _ hq2⟩
  have hc4 : ({p1, q1, p2, q2} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
      Finset.card_pair_eq_two_iff.2 hpq2]
  have h1 := Finset.card_le_card h4
  have h2 := hT u hu
  omega

end PDisc

end GNW
end Source_DiscL2GeoA
