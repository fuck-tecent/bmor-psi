import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part055
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part078
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part085
import Mathlib.Logic.Equiv.Fin.Rotate

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscCor3Skip
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

private lemma sk_t_ne_ω {n : ℕ} (D : PDisc V n) (i : Fin n) : D.t i ≠ D.ω := fun h =>
  D.Γ.adj_irrefl D.ω (by have := D.t_adj i; rw [h] at this; exact this)

 
theorem skipDisc_noFree {m : ℕ} (hm : 0 < m) (D : PDisc V (m + 1)) : (D.skipDisc hm).NoFree := by
  intro x hx hxω
  obtain ⟨i, hi, hr⟩ := D.skipR_hcon x hx hxω
  refine ⟨⟨i, hi⟩, ?_⟩
  have ht : (D.skipDisc hm).t ⟨i, hi⟩ = D.t i := congrArg D.t (Fin.ext rfl)
  rw [ht]
  have h2 := (D.skipDisc_inducedIn hm).reachIn_of hr (fun z hz => hz.1)
  refine (D.skipDisc hm).Γ.reachIn_mono ?_ h2
  intro z hz
  exact ⟨hz.1, hz.2, fun h => h⟩

 
private lemma sk_path_R {m : ℕ} (D : PDisc V (m + 1)) (P : Pairing (m + 1))
    (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (L : D.Linkage P) :
    ∀ i : Fin (m + 1), (i : ℕ) < m → ∀ z ∈ L.path i, z ∈ D.skipR := by
  have h1' : P.π (Fin.last m) = Fin.last m := h1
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

 
theorem skip_restrict {m : ℕ} (hm : 0 < m) (D : PDisc V (m + 1)) (P : Pairing (m + 1))
    (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (L : D.Linkage P) :
    ∃ L0 : (D.skipDisc hm).Linkage (P.dropSelf h1), ∀ j : Fin m, L0.path j = L.path ⟨j, by omega⟩ := by
  have hind := D.skipDisc_inducedIn hm
  have hLR := sk_path_R D P h1 L
  have hπv : ∀ j : Fin m, ((P.dropSelf h1).π j : ℕ) = (P.π ⟨j, by omega⟩ : ℕ) :=
    fun j => Pairing.dropSelf_π P h1 j
  refine ⟨
    { path := fun j => L.path ⟨j, by omega⟩
      isPath := fun j => by
        refine hind.isPathFT_of ?_
          (fun z hz => D.mem_skipDisc_of_mem hm (hLR ⟨j, by omega⟩ j.isLt z hz))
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
          exact h3))) }, fun j => rfl⟩

 
theorem skip_lift {m : ℕ} (hm : 0 < m) (D : PDisc V (m + 1)) (P : Pairing (m + 1))
    (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (L'' : (D.skipDisc hm).Linkage (P.dropSelf h1))
    (hT : L''.IsTutte) (hC : L''.Ctrl ⟨m - 1, by omega⟩) :
    ∃ L : D.Linkage P, L.IsTutte ∧ (∀ j : Fin m, L.path ⟨j, by omega⟩ = L''.path j) ∧
      ∀ c : Fin m, (c : ℕ) + 1 < m → L''.Ctrl c → NoCommon L'' ⟨m - 1, by omega⟩ c →
        L.Ctrl ⟨c, by omega⟩ := by
  have h1' : P.π (Fin.last m) = Fin.last m := h1
  have hind := D.skipDisc_inducedIn hm
  have hπv : ∀ j : Fin m, ((P.dropSelf h1).π j : ℕ) = (P.π ⟨j, by omega⟩ : ℕ) :=
    fun j => Pairing.dropSelf_π P h1 j
  have hTW : L''.S ⊆ D.skipW := by
    intro x hx
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset] at hx
    rcases hx with hx | ⟨j, hj⟩
    · rw [hx]; exact D.ω_mem_skipW
    · exact (L''.isPath j).mem_verts hj
  have hωT : D.ω ∈ L''.S := by
    show D.ω ∈ insert D.ω L''.sel
    exact Finset.mem_insert_self _ _
  
  obtain ⟨L', hL'⟩ : ∃ L' : D.Linkage P, ∀ i, L'.path i =
      if h : (i : ℕ) < m then L''.path ⟨i, h⟩ else [D.t (Fin.last m)] := by
    refine ⟨{ path := fun i => if h : (i : ℕ) < m then L''.path ⟨i, h⟩ else [D.t (Fin.last m)]
              isPath := ?_, symm := ?_, avoid := ?_, disj := ?_ }, fun _ => rfl⟩
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        have h := hind.isPathFT (L''.isPath ⟨i, hi⟩)
        have e : Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π ⟨i, hi⟩) = P.π i :=
          Fin.ext (hπv ⟨i, hi⟩)
        rw [show (D.skipDisc hm).t ((P.dropSelf h1).π ⟨i, hi⟩) = D.t (P.π i)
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
        exact L''.symm _
      · have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        subst this
        rw [h1']
        simp
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        exact L''.avoid _
      · rw [dif_neg hi]
        simp only [List.mem_singleton]
        exact (sk_t_ne_ω D _).symm
    · intro i j hji hjπ
      have hil := i.isLt
      have hjl := j.isLt
      by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
      · rw [dif_pos hi, dif_pos hj]
        refine L''.disj ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hji (Fin.ext (Fin.mk.inj e)))
          (fun e => hjπ (Fin.ext ?_))
        have h3 := congrArg Fin.val e
        change (j : ℕ) = ((P.dropSelf h1).π ⟨i, hi⟩ : ℕ) at h3
        rw [hπv] at h3
        exact h3
      · rw [dif_pos hi, dif_neg hj]
        intro x hx hx'
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((L''.isPath _).mem_verts hx)
      · rw [dif_neg hi, dif_pos hj]
        intro x hx' hx
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((L''.isPath _).mem_verts hx)
      · exfalso
        exact hji (Fin.ext (by omega))
  have hS : L'.S = insert (D.t (Fin.last m)) L''.S := by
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
  refine ⟨L', ?_, ?_, ?_⟩
  · 
    show D.Γ.IsTutte L'.S
    rw [hS]
    intro u hu
    have hu' := Finset.mem_sdiff.1 hu
    by_cases huR : u ∈ D.skipR
    · obtain ⟨hc, hsub, hsub'⟩ := D.skip_comp_att_in hm hTW hωT huR
      have huT : u ∈ (D.skipDisc hm).Γ.verts \ L''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm huR,
          fun h => hu'.2 (Finset.mem_insert_of_mem h)⟩
      by_cases hsa : D.t (Fin.last m) ∈ D.Γ.att (insert (D.t (Fin.last m)) L''.S) u
      · obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hwR := D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _)
          huR w hw
        have h2' : ((D.skipDisc hm).Γ.att L''.S u).card ≤ 2 :=
          hC u huT ⟨w, by rw [hc]; exact hw, D.skip_seg hm hwR hws⟩
        calc (D.Γ.att (insert (D.t (Fin.last m)) L''.S) u).card
            ≤ (insert (D.t (Fin.last m)) ((D.skipDisc hm).Γ.att L''.S u)).card :=
              Finset.card_le_card hsub
          _ ≤ ((D.skipDisc hm).Γ.att L''.S u).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by omega
      · exact le_trans (Finset.card_le_card (hsub' hsa)) (hT u huT)
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT huR)) (by simp)
  · 
    intro j
    rw [hL']
    exact dif_pos j.isLt
  · 
    intro c hc1 hCc hNC
    show D.Γ.Controls L'.S (D.seg ⟨c, by omega⟩)
    rw [hS, PGraph.controls_iff]
    intro x hx hxS
    have hxS' := Finset.mem_sdiff.1 hxS
    by_cases hxR : x ∈ D.skipR
    · obtain ⟨hcomp, -, hsub'⟩ := D.skip_comp_att_in hm hTW hωT hxR
      have hxT : x ∈ (D.skipDisc hm).Γ.verts \ L''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm hxR,
          fun h => hxS'.2 (Finset.mem_insert_of_mem h)⟩
      have hxseg : x ∈ (D.skipDisc hm).seg c :=
        D.sub_seg_lt D.skipW D.skipW_sub D.ω_mem_skipW hm (Nat.le_succ m) D.skipW_t
          D.skipR_hcon (Finset.mem_insert_of_mem hxR) ⟨c, by omega⟩ hc1 hx
      have hsa : D.t (Fin.last m) ∉ D.Γ.att (insert (D.t (Fin.last m)) L''.S) x := by
        intro hsa
        obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hwR := D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _)
          hxR w hw
        exact hNC x hxT ⟨w, by rw [hcomp]; exact hw, D.skip_seg hm hwR hws⟩
          ⟨x, (D.skipDisc hm).Γ.mem_comp_self hxT, hxseg⟩
      calc (D.Γ.att (insert (D.t (Fin.last m)) L''.S) x).card
          ≤ ((D.skipDisc hm).Γ.att L''.S x).card := Finset.card_le_card (hsub' hsa)
        _ ≤ 2 := (PGraph.controls_iff _).1 hCc x hxseg hxT
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT hxR)) (by simp)

end PDisc

end GNW
end Source_DiscCor3Skip

section Source_TorusFiveDiscWLinks
open Classical

namespace GNW.Five

open GNW GlueCover

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} [Fintype V0] [DecidableEq V0] {G : SimpleGraph V0}

namespace RowGraph.JDisc

variable {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge} (JD : JDisc Fr JR)

variable {j : Fin JD.Sh.nT} {p : ℕ} (hp : JD.D.SplitOK j p) {Q : Pairing (JD.Sh.nT + 1)}
  (L : (JD.D.splitEnd j p hp).Linkage Q)

 
abbrev WI (Q : Pairing (JD.Sh.nT + 1)) : Type := {i : Fin (JD.Sh.nT + 1) // i < Q.π i}

 
noncomputable def mkLinks {xv : Rg.X} {a : Fin JR.h × Bool}
    (hQ : Q.π (Fin.castSucc j) ≠ j.succ)
    (hcov : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j))
    (sl : Fin (JD.Sh.nT + 1) → Option (Fin JR.h × Bool))
    (hsv : ∀ i, Q.π i ≠ i → JD.D.t (PDisc.splitIdx j i) = slotV JR xv (sl i))
    (hseg : ∀ i, Q.π i ≠ i → JR.Seg (JD.D.t (PDisc.splitIdx j i)))
    (hinj : ∀ i i', Q.π i ≠ i → Q.π i' ≠ i' → sl i = sl i' → i = i')
    (hrange : ∀ o, (∃ i, Q.π i ≠ i ∧ sl i = o) ↔ o ≠ some a)
    (hends : ∀ i, i < Q.π i → ∃ r r' : Fin JR.h,
      CEnds (fun i : Fin (JD.Sh.nT + 1) => JD.D.t (PDisc.splitIdx j i))
        (fun i => JD.D.t (PDisc.splitIdx j (Q.π i))) i
        (JR.p (JR.r₁ + r)) (JR.q (JR.r₁ + r')) ∧ (r' = r ∨ r'.val + 1 = r.val)) :
    DLinks Fr JR a xv where
  ι := WI JD Q
  path c := (L.path c.1).map (JD.D.splitProj j)
  st c := JD.D.t (PDisc.splitIdx j c.1)
  en c := JD.D.t (PDisc.splitIdx j (Q.π c.1))
  chain c := by
    set l := (L.path c.1).map (JD.D.splitProj j) with hl
    have hP := (JD.wp_isPathFT hp L hQ c.1).1
    have hR := JD.wp_mem_R hp L hQ c.1
    rw [List.isChain_iff_getElem]
    intro k hk
    have hc := (List.isChain_iff_getElem.1 hP.2.1) k hk
    have ha := hR (l[k]'(by omega)) (List.getElem_mem _)
    have hb := hR (l[k + 1]'hk) (List.getElem_mem _)
    exact (JD.adj _ _ ha hb).1 hc
  nodup c := (JD.wp_isPathFT hp L hQ c.1).1.2.2.1
  head c := (JD.wp_isPathFT hp L hQ c.1).2.1
  last c := (JD.wp_isPathFT hp L hQ c.1).2.2
  seg c u hu := by
    by_cases he : u = JD.D.t (PDisc.splitIdx j c.1) ∨ u = JD.D.t (PDisc.splitIdx j (Q.π c.1))
    · rcases he with rfl | rfl
      · exact hseg _ (ne_of_gt c.2)
      · exact hseg _ (by rw [Q.invol]; exact ne_of_lt c.2)
    · push Not at he
      have := JD.wp_inner hp L hQ c.1 u hu he.1 he.2
      exact ⟨this.1, this.2.1, this.2.2.1.le, this.2.2.2.le⟩
  inner c u hu h1 h2 := JD.wp_inner hp L hQ c.1 u hu h1 h2
  disj c c' u hcc hu hu' := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
    obtain ⟨y', hy', hyy⟩ := List.mem_map.1 hu'
    have hc1 : c'.1 ≠ c.1 := fun e => hcc (Subtype.ext e.symm)
    have hc2 : c'.1 ≠ Q.π c.1 := by
      intro e
      have h1 := c.2
      have h2 := c'.2
      rw [e, Q.invol] at h2
      exact lt_asymm h1 h2
    have hd := L.disj c.1 c'.1 hc1 hc2
    have hne : y ≠ y' := fun e => hd hy (e ▸ hy')
    
    have hyt : JD.D.splitProj j y = JD.D.t j := by
      by_contra hn
      have e1 : y = some (JD.D.splitProj j y) := PDisc.splitProj_eq_some rfl hn
      have hn' : JD.D.splitProj j y' ≠ JD.D.t j := by rw [hyy]; exact hn
      have e2 : y' = some (JD.D.splitProj j y') := PDisc.splitProj_eq_some rfl hn'
      exact hne (by rw [e1, e2, hyy])
    
    have hyterm : ∃ k, (JD.D.splitEnd j p hp).t k = y := by
      rcases PDisc.splitProj_eq_t_iff.1 hyt with rfl | rfl
      · exact ⟨j.succ, by rw [PDisc.splitEnd_t, PDisc.splitT_succ]⟩
      · exact ⟨Fin.castSucc j, by rw [PDisc.splitEnd_t, PDisc.splitT_castSucc]⟩
    obtain ⟨k, rfl⟩ := hyterm
    rcases wp_term_mem L c.1 k hy with rfl | rfl
    · left; show _ = _; rw [PDisc.splitEnd_t, PDisc.splitT_proj]
    · right; show _ = _; rw [PDisc.splitEnd_t, PDisc.splitT_proj]
  cover u hu := by
    obtain ⟨i, hi⟩ := JD.wp_cover_inner hp L hcov hu
    have hnf : Q.π i ≠ i := by
      intro hfix
      have hP := L.isPath i
      rw [hfix] at hP
      have hs := wl_single hP.1.2.2.1 hP.2.1 hP.2.2
      rw [hs] at hi
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hi
      rw [PDisc.splitEnd_t, PDisc.splitT_proj] at hi
      exact JD.wl_inner_not_term hu _ hi.symm
    rcases lt_or_gt_of_ne hnf with h | h
    · refine ⟨⟨Q.π i, ?_⟩, ?_⟩
      · rw [Q.invol]; exact h
      · show u ∈ (L.path (Q.π i)).map _
        rw [L.symm, List.map_reverse, List.mem_reverse]; exact hi
    · exact ⟨⟨i, h⟩, hi⟩
  slot cb := if cb.2 then sl (Q.π cb.1.1) else sl cb.1.1
  slot_vert cb := by
    rcases cb with ⟨c, b⟩
    cases b
    · exact hsv _ (ne_of_gt c.2)
    · exact hsv _ (by rw [Q.invol]; exact ne_of_lt c.2)
  slot_inj := by
    rintro ⟨c, b⟩ ⟨c', b'⟩ h
    have hc := c.2
    have hc' := c'.2
    have nf1 : Q.π c.1 ≠ c.1 := ne_of_gt hc
    have nf2 : Q.π c'.1 ≠ c'.1 := ne_of_gt hc'
    have nf3 : Q.π (Q.π c.1) ≠ Q.π c.1 := by rw [Q.invol]; exact ne_of_lt hc
    have nf4 : Q.π (Q.π c'.1) ≠ Q.π c'.1 := by rw [Q.invol]; exact ne_of_lt hc'
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at h
    · rw [Subtype.ext (hinj _ _ nf1 nf2 h)]
    · have e := hinj _ _ nf1 nf4 h
      rw [e, Q.invol] at hc
      exact absurd (lt_trans hc hc') (lt_irrefl _)
    · have e := hinj _ _ nf3 nf2 h
      rw [← e, Q.invol] at hc'
      exact absurd (lt_trans hc hc') (lt_irrefl _)
    · have e := hinj _ _ nf3 nf4 h
      have e' : c.1 = c'.1 := by rw [← Q.invol c.1, e, Q.invol]
      rw [Subtype.ext e']
  slot_range o := by
    constructor
    · rintro ⟨⟨c, b⟩, h⟩
      refine (hrange o).1 ?_
      cases b
      · exact ⟨c.1, ne_of_gt c.2, h⟩
      · exact ⟨Q.π c.1, by rw [Q.invol]; exact ne_of_lt c.2, h⟩
    · intro ho
      obtain ⟨i, hnf, hio⟩ := (hrange o).2 ho
      rcases lt_or_gt_of_ne hnf with h | h
      · refine ⟨(⟨Q.π i, by rw [Q.invol]; exact h⟩, true), ?_⟩
        show sl (Q.π (Q.π i)) = o
        rw [Q.invol]; exact hio
      · exact ⟨(⟨i, h⟩, false), hio⟩
  ends c := hends c.1 c.2

 

omit [Fintype V0] [DecidableEq V0] in
lemma wl_t_p {k : Fin JD.Sh.nT} {d : ℕ} (hd : d < JD.Sh.h) (hk : k.val = JD.Sh.bN + d) :
    JD.D.t k = JR.p (JR.r₁ + d) := by
  have e : k = ⟨JD.Sh.bN + d, by have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ := Fin.ext hk
  rw [e]; exact JD.wc_t_p hd

omit [Fintype V0] [DecidableEq V0] in
lemma wl_t_q {k : Fin JD.Sh.nT} {d : ℕ} (hd : d < JD.Sh.h) (hk : k.val = JD.Sh.nT - 1 - d) :
    JD.D.t k = JR.q (JR.r₁ + d) := by
  have e : k = ⟨JD.Sh.nT - 1 - d, by have := JD.Sh.hh; have := JD.Sh.wc_nT; omega⟩ := Fin.ext hk
  rw [e]; exact JD.wc_t_q hd

end RowGraph.JDisc

 

namespace RowGraph.JDisc

variable {Fr : CoverFrame Rg G}

 
theorem dlinks_plus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows (Rg.next Pm) (Rg.next Qm)} (JD : JDisc Fr JR)
    (hp0 : JR.p (Rg.row Pm) = Rg.next Pm) (hpt : JR.p (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (aP : Fin JR.h) (Lp : DLinks Fr JR (aP, false) (Rg.next Qm)),
      JR.r₁ + (aP : ℤ) = Rg.row Pm ∧
      (∀ i < Rg.k - 1, ∃ c, CEnds Lp.st Lp.en c (JR.p (Rg.row Pm + i + 1))
        (JR.q (Rg.row Pm + i))) ∧
      (∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → (r < Rg.row Pm ∨ Rg.row Qm < r) →
        ∃ c, CEnds Lp.st Lp.en c (JR.p r) (JR.q r)) := by
  obtain ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L, -, hπ, hfix, hcov⟩ :=
    JD.witness_plus hRP hG hp0 hpt hr1 hr2
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : 2 ≤ Rg.k := Rg.hk2
  have hbak : b - a = Rg.k - 1 := by omega
  have hh := JD.h_eq
  have hnT := JD.Sh.wc_nT
  have hbN := JD.Sh.bN_le
  have htN := JD.Sh.tN_le
  set bN := JD.Sh.bN with hbNdef
  set tN := JD.Sh.tN with htNdef
  set H := JD.Sh.h with hHdef
  set j : Fin JD.Sh.nT := ⟨bN + b, by omega⟩ with hjdef
  
  set σ : ℕ → ℕ := fun k => if k < a then bN + k else bN + k + 1 with hσdef
  set τ : ℕ → ℕ := fun m => bN + H + tN + 1 + m with hτdef
  have hσN : ∀ k, k < H → σ k < JD.Sh.nT + 1 := fun k hk => by
    simp only [hσdef]; split_ifs <;> omega
  have hτN : ∀ m, m < H → τ m < JD.Sh.nT + 1 := fun m hm => by simp only [hτdef]; omega
  have hπσ : ∀ k (hk : k < H), (Q.π ⟨σ k, hσN k hk⟩).val = τ (H - 1 - k) := by
    intro k hk
    have := hπ k hk
    simp only [hσdef, hτdef] at this ⊢
    exact this
  have hπτ : ∀ m (hm : m < H), (Q.π ⟨τ m, hτN m hm⟩).val = σ (H - 1 - m) := by
    intro m hm
    have e := hπσ (H - 1 - m) (by omega)
    rw [show H - 1 - (H - 1 - m) = m by omega] at e
    have e2 : Q.π ⟨σ (H - 1 - m), hσN _ (by omega)⟩ = ⟨τ m, hτN m hm⟩ := Fin.ext e
    rw [← e2, Q.invol]
  
  have hidx : ∀ i : Fin (JD.Sh.nT + 1), (PDisc.splitIdx j i).val =
      if i.val ≤ bN + b then i.val else i.val - 1 := fun i => FiveW.wm_idx j i
  
  have hst_src : ∀ k (hk : k < H), JD.D.t (PDisc.splitIdx j ⟨σ k, hσN k hk⟩) =
      JR.p (JR.r₁ + (if k < a then k else if k < b then k + 1 else k : ℕ)) := by
    intro k hk
    have hi := hidx ⟨σ k, hσN k hk⟩
    simp only [hσdef] at hi
    by_cases h1 : k < a
    · rw [if_pos h1]
      exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef, if_pos h1]; split_ifs <;> omega)
    · rw [if_neg h1]
      by_cases h2 : k < b
      · rw [if_pos h2]
        exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef, if_neg h1]; split_ifs <;> omega)
      · rw [if_neg h2]
        exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef, if_neg h1]; split_ifs <;> omega)
  have hst_snk : ∀ m (hm : m < H), JD.D.t (PDisc.splitIdx j ⟨τ m, hτN m hm⟩) =
      JR.q (JR.r₁ + (H - 1 - m : ℕ)) := by
    intro m hm
    have hi := hidx ⟨τ m, hτN m hm⟩
    exact JD.wl_t_q (by omega) (by rw [hi]; simp only [hτdef]; split_ifs <;> omega)
  
  set ρ : ℕ → ℕ := fun k => if k < a then k else if k < b then k + 1 else k with hρdef
  have hρH : ∀ k, k < H → ρ k < JR.h := fun k hk => by simp only [hρdef]; split_ifs <;> omega
  have hst_src' : ∀ k (hk : k < H), JD.D.t (PDisc.splitIdx j ⟨σ k, hσN k hk⟩) =
      JR.p (JR.r₁ + (ρ k : ℕ)) := fun k hk => hst_src k hk
  
  have hσlt : ∀ k m, k < H → m < H → σ k < τ m := fun k m hk hm => by
    simp only [hσdef, hτdef]; split_ifs <;> omega
  have hnfσ : ∀ k (hk : k < H), Q.π ⟨σ k, hσN k hk⟩ ≠ ⟨σ k, hσN k hk⟩ := by
    intro k hk e
    have h1 := hπσ k hk
    rw [e] at h1
    simp only at h1
    have := hσlt k (H - 1 - k) hk (by omega)
    omega
  have hnfτ : ∀ m (hm : m < H), Q.π ⟨τ m, hτN m hm⟩ ≠ ⟨τ m, hτN m hm⟩ := by
    intro m hm e
    have h1 := hπτ m hm
    rw [e] at h1
    simp only at h1
    have := hσlt (H - 1 - m) m (by omega) hm
    omega
  have hregion : ∀ i : Fin (JD.Sh.nT + 1), Q.π i ≠ i →
      (∃ k, ∃ hk : k < H, i = ⟨σ k, hσN k hk⟩) ∨ (∃ m, ∃ hm : m < H, i = ⟨τ m, hτN m hm⟩) := by
    intro i hnf
    have hiN := i.isLt
    have hnot : ¬ (i.val < bN ∨ i.val = bN + a ∨
        (bN + H + 1 ≤ i.val ∧ i.val < bN + H + 1 + tN)) := fun h => hnf (hfix i h)
    by_cases hlo : i.val ≤ bN + H
    · left
      refine ⟨if i.val < bN + a then i.val - bN else i.val - bN - 1, ?_, Fin.ext ?_⟩
      · split_ifs <;> omega
      · simp only [hσdef]; split_ifs <;> omega
    · right
      refine ⟨i.val - (bN + H + tN + 1), by omega, Fin.ext ?_⟩
      simp only [hτdef]; omega
  
  have hJh : 0 < JR.h := by have := JR.hh; omega
  let fh : ℕ → Fin JR.h := fun d => ⟨d % JR.h, Nat.mod_lt _ hJh⟩
  have hfh : ∀ d, d < JR.h → (fh d).val = d := fun d hd => Nat.mod_eq_of_lt hd
  let slN : ℕ → Option (ℕ × Bool) := fun i =>
    if bN ≤ i ∧ i ≤ bN + b then some (i - bN, false)
    else if i = bN + b + 1 then none
    else if bN + b + 2 ≤ i ∧ i ≤ bN + H then some (i - bN - 1, false)
    else if bN + H + tN + 1 ≤ i then some (JD.Sh.nT - i, true)
    else none
  let sl : Fin (JD.Sh.nT + 1) → Option (Fin JR.h × Bool) := fun i =>
    (slN i.val).map fun x => (fh x.1, x.2)
  have hslNσ : ∀ k, k < H → slN (σ k) = if k = b then none else some (ρ k, false) := by
    intro k hk
    simp only [slN, hσdef, hρdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslNτ : ∀ m, m < H → slN (τ m) = some (H - 1 - m, true) := by
    intro m hm
    simp only [slN, hτdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslσ : ∀ k (hk : k < H), sl ⟨σ k, hσN k hk⟩ =
      if k = b then none else some (fh (ρ k), false) := by
    intro k hk
    show (slN (σ k)).map _ = _
    rw [hslNσ k hk]
    split_ifs <;> rfl
  have hslτ : ∀ m (hm : m < H), sl ⟨τ m, hτN m hm⟩ = some (fh (H - 1 - m), true) := by
    intro m hm
    show (slN (τ m)).map _ = _
    rw [hslNτ m hm]; rfl
  have hQ : Q.π (Fin.castSucc j) ≠ j.succ := by
    have e : Fin.castSucc j = ⟨σ (b - 1), hσN _ (by omega)⟩ := Fin.ext (by
      simp only [hσdef, Fin.coe_castSucc, hjdef]; split_ifs <;> omega)
    intro h'
    have := congrArg Fin.val h'
    rw [e, hπσ _ (by omega)] at this
    simp only [hτdef, Fin.val_succ, hjdef] at this
    omega
  have hsv : ∀ i, Q.π i ≠ i → JD.D.t (PDisc.splitIdx j i) = slotV JR (Rg.next Qm) (sl i) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src' k hk, hslσ k hk]
      split_ifs with hkb
      · show _ = Rg.next Qm
        rw [show JR.r₁ + ((ρ k : ℕ) : ℤ) = Rg.row Qm by simp only [hρdef]; split_ifs <;> omega]
        exact hpt
      · show _ = JR.p (JR.r₁ + ((fh (ρ k)).val : ℤ))
        rw [hfh _ (hρH k hk)]
    · rw [hst_snk m hm, hslτ m hm]
      show _ = JR.q (JR.r₁ + ((fh (H - 1 - m)).val : ℤ))
      rw [hfh _ (by omega)]
  have hseg : ∀ i, Q.π i ≠ i → JR.Seg (JD.D.t (PDisc.splitIdx j i)) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src' k hk]
      have := hρH k hk
      exact JR.seg_p (by omega) (by omega)
    · rw [hst_snk m hm]
      exact JR.seg_q (by omega) (by omega)
  have hρinj : ∀ k k', k < H → k' < H → k ≠ b → k' ≠ b → ρ k = ρ k' → k = k' := by
    intro k k' hk hk' hkb hkb' e
    simp only [hρdef] at e
    split_ifs at e <;> omega
  have hinj : ∀ i i', Q.π i ≠ i → Q.π i' ≠ i' → sl i = sl i' → i = i' := by
    intro i i' hnf hnf' e
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩ <;>
      rcases hregion i' hnf' with ⟨k', hk', rfl⟩ | ⟨m', hm', rfl⟩
    · rw [hslσ k hk, hslσ k' hk'] at e
      have hkk : k = k' := by
        by_cases h1 : k = b <;> by_cases h2 : k' = b
        · rw [h1, h2]
        · rw [if_pos h1, if_neg h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_pos h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_neg h2] at e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH k hk), hfh _ (hρH k' hk')] at e'
          exact hρinj k k' hk hk' h1 h2 e'
      subst hkk; rfl
    · rw [hslσ k hk, hslτ m' hm'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslσ k' hk'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslτ m' hm'] at e
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
      have e' := congrArg Fin.val e
      rw [hfh _ (by omega), hfh _ (by omega)] at e'
      have : m = m' := by omega
      subst this; rfl
  have haH : a < JR.h := by omega
  have hrange : ∀ o, (∃ i, Q.π i ≠ i ∧ sl i = o) ↔ o ≠ some (⟨a, haH⟩, false) := by
    intro o
    constructor
    · rintro ⟨i, hnf, rfl⟩
      rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
      · rw [hslσ k hk]
        split_ifs with hkb
        · simp
        · intro e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH k hk)] at e'
          simp only [hρdef] at e'
          split_ifs at e' <;> omega
      · rw [hslτ m hm]; simp
    · intro ho
      rcases o with _ | ⟨⟨d, hd⟩, bb⟩
      · exact ⟨_, hnfσ b (by omega), by rw [hslσ b (by omega), if_pos rfl]⟩
      · cases bb
        · have hda : d ≠ a := fun e => ho (by subst e; rfl)
          set k := if d < a then d else if d ≤ b then d - 1 else d with hkdef
          have hk : k < H := by simp only [hkdef]; split_ifs <;> omega
          refine ⟨_, hnfσ k hk, ?_⟩
          rw [hslσ k hk]
          have hkb : k ≠ b := by simp only [hkdef]; split_ifs <;> omega
          rw [if_neg hkb]
          congr 2
          apply Fin.ext
          rw [hfh _ (hρH k hk)]
          simp only [hρdef, hkdef]
          split_ifs <;> omega
        · refine ⟨_, hnfτ (H - 1 - d) (by omega), ?_⟩
          rw [hslτ _ (by omega)]
          congr 2
          apply Fin.ext
          rw [hfh _ (by omega)]
          simp only
          omega
  have hends : ∀ i, i < Q.π i → ∃ r r' : Fin JR.h,
      CEnds (fun i : Fin (JD.Sh.nT + 1) => JD.D.t (PDisc.splitIdx j i))
        (fun i => JD.D.t (PDisc.splitIdx j (Q.π i))) i
        (JR.p (JR.r₁ + r)) (JR.q (JR.r₁ + r')) ∧ (r' = r ∨ r'.val + 1 = r.val) := by
    intro i hlt
    rcases hregion i (ne_of_gt hlt) with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · refine ⟨⟨ρ k, hρH k hk⟩, ⟨k, by omega⟩, Or.inl ⟨hst_src' k hk, ?_⟩, ?_⟩
      · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ k, hσN k hk⟩)) = _
        have e : Q.π ⟨σ k, hσN k hk⟩ = ⟨τ (H - 1 - k), hτN _ (by omega)⟩ := Fin.ext (hπσ k hk)
        rw [e, hst_snk _ (by omega)]
        congr 2
        push_cast
        omega
      · simp only [Fin.mk.injEq, hρdef]
        split_ifs <;> omega
    · exfalso
      have := congrArg Fin.val (show Q.π ⟨τ m, hτN m hm⟩ = Q.π ⟨τ m, hτN m hm⟩ from rfl)
      have h1 := hπτ m hm
      have h2 := hσlt (H - 1 - m) m (by omega) hm
      simp only [Fin.lt_def] at hlt
      omega
  set Lp := JD.mkLinks hp L hQ hcov sl hsv hseg hinj hrange hends with hLp
  refine ⟨⟨a, haH⟩, Lp, by simp only; omega, fun i hi => ?_, fun r hr1' hr2' hro => ?_⟩
  · have hk : a + i < H := by omega
    refine ⟨⟨⟨σ (a + i), hσN _ hk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ (a + i), hσN _ hk⟩ : Fin _).val < (Q.π ⟨σ (a + i), hσN _ hk⟩).val
      rw [hπσ _ hk]; exact hσlt _ _ hk (by omega)
    · show JD.D.t (PDisc.splitIdx j ⟨σ (a + i), hσN _ hk⟩) = _
      rw [hst_src' _ hk]
      congr 1
      simp only [hρdef]
      split_ifs <;> push_cast <;> omega
    · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ (a + i), hσN _ hk⟩)) = _
      have e : Q.π ⟨σ (a + i), hσN _ hk⟩ = ⟨τ (H - 1 - (a + i)), hτN _ (by omega)⟩ :=
        Fin.ext (hπσ _ hk)
      rw [e, hst_snk _ (by omega)]
      congr 1
      push_cast
      omega
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = r - JR.r₁ := ⟨(r - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hdk : d < H := by omega
    have hdab : d < a ∨ b < d := by omega
    refine ⟨⟨⟨σ d, hσN _ hdk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ d, hσN _ hdk⟩ : Fin _).val < (Q.π ⟨σ d, hσN _ hdk⟩).val
      rw [hπσ _ hdk]; exact hσlt _ _ hdk (by omega)
    · show JD.D.t (PDisc.splitIdx j ⟨σ d, hσN _ hdk⟩) = _
      rw [hst_src' _ hdk]
      congr 1
      simp only [hρdef]
      split_ifs <;> omega
    · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ d, hσN _ hdk⟩)) = _
      have e : Q.π ⟨σ d, hσN _ hdk⟩ = ⟨τ (H - 1 - d), hτN _ (by omega)⟩ := Fin.ext (hπσ _ hdk)
      rw [e, hst_snk _ (by omega)]
      congr 1
      push_cast
      omega

 
theorem dlinks_minus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows Pm Qm} (JD : JDisc Fr JR)
    (hq0 : JR.q (Rg.row Pm) = Rg.next Pm) (hqt : JR.q (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (bM : Fin JR.h) (Lm : DLinks Fr JR (bM, true) (Rg.next Pm)),
      JR.r₁ + (bM : ℤ) = Rg.row Qm ∧
      (∀ i < Rg.k - 1, ∃ c, CEnds Lm.st Lm.en c (JR.p (Rg.row Pm + i + 1))
        (JR.q (Rg.row Pm + i))) ∧
      (∃ c, CEnds Lm.st Lm.en c (JR.p (Rg.row Pm)) (JR.q (Rg.row Pm))) ∧
      (∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → (r < Rg.row Pm ∨ Rg.row Qm < r) →
        ∃ c, CEnds Lm.st Lm.en c (JR.p r) (JR.q r)) := by
  obtain ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L, -, hπ, hfix, hcov⟩ :=
    JD.witness_minus hRP hG hq0 hqt hr1 hr2
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : 2 ≤ Rg.k := Rg.hk2
  have hbak : b - a = Rg.k - 1 := by omega
  have hh := JD.h_eq
  have hnT := JD.Sh.wc_nT
  have hbN := JD.Sh.bN_le
  have htN := JD.Sh.tN_le
  set bN := JD.Sh.bN with hbNdef
  set tN := JD.Sh.tN with htNdef
  set H := JD.Sh.h with hHdef
  set w₀ := bN + H + tN with hw₀
  set j : Fin JD.Sh.nT := ⟨w₀ + (H - 1 - a), by omega⟩ with hjdef
  set σ : ℕ → ℕ := fun k => bN + k with hσdef
  set τ : ℕ → ℕ := fun m => if m < H - 1 - b then w₀ + m else w₀ + m + 1 with hτdef
  have hσN : ∀ k, k < H → σ k < JD.Sh.nT + 1 := fun k hk => by simp only [hσdef]; omega
  have hτN : ∀ m, m < H → τ m < JD.Sh.nT + 1 := fun m hm => by
    simp only [hτdef]; split_ifs <;> omega
  have hπσ : ∀ k (hk : k < H), (Q.π ⟨σ k, hσN k hk⟩).val = τ (H - 1 - k) := by
    intro k hk
    have := hπ k hk
    simp only [hσdef, hτdef] at this ⊢
    exact this
  have hπτ : ∀ m (hm : m < H), (Q.π ⟨τ m, hτN m hm⟩).val = σ (H - 1 - m) := by
    intro m hm
    have e := hπσ (H - 1 - m) (by omega)
    rw [show H - 1 - (H - 1 - m) = m by omega] at e
    have e2 : Q.π ⟨σ (H - 1 - m), hσN _ (by omega)⟩ = ⟨τ m, hτN m hm⟩ := Fin.ext e
    rw [← e2, Q.invol]
  have hidx : ∀ i : Fin (JD.Sh.nT + 1), (PDisc.splitIdx j i).val =
      if i.val ≤ w₀ + (H - 1 - a) then i.val else i.val - 1 := fun i => FiveW.wm_idx j i
  
  set ρ : ℕ → ℕ := fun m => if m < H - 1 - b then H - 1 - m
    else if m + 1 ≤ H - 1 - a then H - 2 - m else if m = H - 1 - a then a else H - 1 - m
    with hρdef
  have hρH : ∀ m, m < H → ρ m < JR.h := fun m hm => by simp only [hρdef]; split_ifs <;> omega
  have hst_src : ∀ k (hk : k < H), JD.D.t (PDisc.splitIdx j ⟨σ k, hσN k hk⟩) =
      JR.p (JR.r₁ + (k : ℕ)) := by
    intro k hk
    have hi := hidx ⟨σ k, hσN k hk⟩
    exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef]; split_ifs <;> omega)
  have hst_snk : ∀ m (hm : m < H), JD.D.t (PDisc.splitIdx j ⟨τ m, hτN m hm⟩) =
      JR.q (JR.r₁ + (ρ m : ℕ)) := by
    intro m hm
    have hi := hidx ⟨τ m, hτN m hm⟩
    exact JD.wl_t_q (by have := hρH m hm; omega)
      (by rw [hi]; simp only [hτdef, hρdef]; split_ifs <;> omega)
  have hσlt : ∀ k m, k < H → m < H → σ k < τ m := fun k m hk hm => by
    simp only [hσdef, hτdef]; split_ifs <;> omega
  have hnfσ : ∀ k (hk : k < H), Q.π ⟨σ k, hσN k hk⟩ ≠ ⟨σ k, hσN k hk⟩ := by
    intro k hk e
    have h1 := hπσ k hk
    rw [e] at h1
    simp only at h1
    have := hσlt k (H - 1 - k) hk (by omega)
    omega
  have hnfτ : ∀ m (hm : m < H), Q.π ⟨τ m, hτN m hm⟩ ≠ ⟨τ m, hτN m hm⟩ := by
    intro m hm e
    have h1 := hπτ m hm
    rw [e] at h1
    simp only at h1
    have := hσlt (H - 1 - m) m (by omega) hm
    omega
  have hregion : ∀ i : Fin (JD.Sh.nT + 1), Q.π i ≠ i →
      (∃ k, ∃ hk : k < H, i = ⟨σ k, hσN k hk⟩) ∨ (∃ m, ∃ hm : m < H, i = ⟨τ m, hτN m hm⟩) := by
    intro i hnf
    have hiN := i.isLt
    have hnot : ¬ (i.val < bN ∨ (bN + H ≤ i.val ∧ i.val < bN + H + tN) ∨
        i.val = w₀ + (H - 1 - b)) := fun h => hnf (hfix i h)
    by_cases hlo : i.val < bN + H
    · left
      exact ⟨i.val - bN, by omega, Fin.ext (by simp only [hσdef]; omega)⟩
    · right
      refine ⟨if i.val < w₀ + (H - 1 - b) then i.val - w₀ else i.val - w₀ - 1, ?_, Fin.ext ?_⟩
      · split_ifs <;> omega
      · simp only [hτdef]; split_ifs <;> omega
  
  have hJh : 0 < JR.h := by have := JR.hh; omega
  let fh : ℕ → Fin JR.h := fun d => ⟨d % JR.h, Nat.mod_lt _ hJh⟩
  have hfh : ∀ d, d < JR.h → (fh d).val = d := fun d hd => Nat.mod_eq_of_lt hd
  let slN : ℕ → Option (ℕ × Bool) := fun i =>
    if bN ≤ i ∧ i < bN + H then some (i - bN, false)
    else if w₀ ≤ i ∧ i < w₀ + (H - 1 - b) then some (H - 1 - (i - w₀), true)
    else if w₀ + (H - 1 - b) < i ∧ i ≤ w₀ + (H - 1 - a) then some (H - 1 - (i - w₀), true)
    else if i = w₀ + (H - 1 - a) + 1 then none
    else if w₀ + (H - 1 - a) + 1 < i then some (H - (i - w₀), true)
    else none
  let sl : Fin (JD.Sh.nT + 1) → Option (Fin JR.h × Bool) := fun i =>
    (slN i.val).map fun x => (fh x.1, x.2)
  have hslNσ : ∀ k, k < H → slN (σ k) = some (k, false) := by
    intro k hk
    simp only [slN, hσdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslNτ : ∀ m, m < H → slN (τ m) = if m = H - 1 - a then none else some (ρ m, true) := by
    intro m hm
    simp only [slN, hτdef, hρdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslσ : ∀ k (hk : k < H), sl ⟨σ k, hσN k hk⟩ = some (fh k, false) := by
    intro k hk
    show (slN (σ k)).map _ = _
    rw [hslNσ k hk]; rfl
  have hslτ : ∀ m (hm : m < H), sl ⟨τ m, hτN m hm⟩ =
      if m = H - 1 - a then none else some (fh (ρ m), true) := by
    intro m hm
    show (slN (τ m)).map _ = _
    rw [hslNτ m hm]
    split_ifs <;> rfl
  have hQ : Q.π (Fin.castSucc j) ≠ j.succ := by
    have e : Fin.castSucc j = ⟨τ (H - 2 - a), hτN _ (by omega)⟩ := Fin.ext (by
      simp only [hτdef, Fin.coe_castSucc, hjdef]; split_ifs <;> omega)
    intro h'
    have := congrArg Fin.val h'
    rw [e, hπτ _ (by omega)] at this
    simp only [hσdef, Fin.val_succ, hjdef] at this
    omega
  have hsv : ∀ i, Q.π i ≠ i → JD.D.t (PDisc.splitIdx j i) = slotV JR (Rg.next Pm) (sl i) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src k hk, hslσ k hk]
      show _ = JR.p (JR.r₁ + ((fh k).val : ℤ))
      rw [hfh _ (by omega)]
    · rw [hst_snk m hm, hslτ m hm]
      split_ifs with hma
      · show _ = Rg.next Pm
        rw [show JR.r₁ + ((ρ m : ℕ) : ℤ) = Rg.row Pm by simp only [hρdef]; split_ifs <;> omega]
        exact hq0
      · show _ = JR.q (JR.r₁ + ((fh (ρ m)).val : ℤ))
        rw [hfh _ (hρH m hm)]
  have hseg : ∀ i, Q.π i ≠ i → JR.Seg (JD.D.t (PDisc.splitIdx j i)) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src k hk]
      exact JR.seg_p (by omega) (by omega)
    · rw [hst_snk m hm]
      have := hρH m hm
      exact JR.seg_q (by omega) (by omega)
  have hρinj : ∀ m m', m < H → m' < H → m ≠ H - 1 - a → m' ≠ H - 1 - a → ρ m = ρ m' →
      m = m' := by
    intro m m' hm hm' h1 h2 e
    simp only [hρdef] at e
    split_ifs at e <;> omega
  have hinj : ∀ i i', Q.π i ≠ i → Q.π i' ≠ i' → sl i = sl i' → i = i' := by
    intro i i' hnf hnf' e
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩ <;>
      rcases hregion i' hnf' with ⟨k', hk', rfl⟩ | ⟨m', hm', rfl⟩
    · rw [hslσ k hk, hslσ k' hk'] at e
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
      have e' := congrArg Fin.val e
      rw [hfh _ (by omega), hfh _ (by omega)] at e'
      subst e'; rfl
    · rw [hslσ k hk, hslτ m' hm'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslσ k' hk'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslτ m' hm'] at e
      have hmm : m = m' := by
        by_cases h1 : m = H - 1 - a <;> by_cases h2 : m' = H - 1 - a
        · rw [h1, h2]
        · rw [if_pos h1, if_neg h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_pos h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_neg h2] at e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH m hm), hfh _ (hρH m' hm')] at e'
          exact hρinj m m' hm hm' h1 h2 e'
      subst hmm; rfl
  have hbH : b < JR.h := by omega
  have hrange : ∀ o, (∃ i, Q.π i ≠ i ∧ sl i = o) ↔ o ≠ some (⟨b, hbH⟩, true) := by
    intro o
    constructor
    · rintro ⟨i, hnf, rfl⟩
      rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
      · rw [hslσ k hk]; simp
      · rw [hslτ m hm]
        split_ifs with hma
        · simp
        · intro e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH m hm)] at e'
          simp only [hρdef] at e'
          split_ifs at e' <;> omega
    · intro ho
      rcases o with _ | ⟨⟨d, hd⟩, bb⟩
      · exact ⟨_, hnfτ (H - 1 - a) (by omega), by rw [hslτ _ (by omega), if_pos rfl]⟩
      · cases bb
        · refine ⟨_, hnfσ d (by omega), ?_⟩
          rw [hslσ d (by omega)]
          congr 2
          apply Fin.ext
          rw [hfh _ (by omega)]
        · have hdb : d ≠ b := fun e => ho (by subst e; rfl)
          set m := if b < d then H - 1 - d else if a ≤ d then H - 2 - d else H - 1 - d with hmdef
          have hm : m < H := by simp only [hmdef]; split_ifs <;> omega
          have hma : m ≠ H - 1 - a := by simp only [hmdef]; split_ifs <;> omega
          refine ⟨_, hnfτ m hm, ?_⟩
          rw [hslτ m hm, if_neg hma]
          congr 2
          apply Fin.ext
          rw [hfh _ (hρH m hm)]
          simp only [hρdef, hmdef]
          split_ifs <;> omega
  have hends : ∀ i, i < Q.π i → ∃ r r' : Fin JR.h,
      CEnds (fun i : Fin (JD.Sh.nT + 1) => JD.D.t (PDisc.splitIdx j i))
        (fun i => JD.D.t (PDisc.splitIdx j (Q.π i))) i
        (JR.p (JR.r₁ + r)) (JR.q (JR.r₁ + r')) ∧ (r' = r ∨ r'.val + 1 = r.val) := by
    intro i hlt
    rcases hregion i (ne_of_gt hlt) with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · refine ⟨⟨k, by omega⟩, ⟨ρ (H - 1 - k), hρH _ (by omega)⟩,
        Or.inl ⟨hst_src k hk, ?_⟩, ?_⟩
      · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ k, hσN k hk⟩)) = _
        have e : Q.π ⟨σ k, hσN k hk⟩ = ⟨τ (H - 1 - k), hτN _ (by omega)⟩ := Fin.ext (hπσ k hk)
        rw [e, hst_snk _ (by omega)]
      · simp only [Fin.mk.injEq, hρdef]
        split_ifs <;> omega
    · exfalso
      have h1 := hπτ m hm
      have h2 := hσlt (H - 1 - m) m (by omega) hm
      simp only [Fin.lt_def] at hlt
      omega
  set Lm := JD.mkLinks hp L hQ hcov sl hsv hseg hinj hrange hends with hLm
  have hpair : ∀ k (hk : k < H), Lm.en ⟨⟨σ k, hσN k hk⟩, by
      show (⟨σ k, hσN k hk⟩ : Fin _).val < (Q.π ⟨σ k, hσN k hk⟩).val
      rw [hπσ k hk]; exact hσlt _ _ hk (by omega)⟩ = JR.q (JR.r₁ + (ρ (H - 1 - k) : ℕ)) := by
    intro k hk
    show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ k, hσN k hk⟩)) = _
    have e : Q.π ⟨σ k, hσN k hk⟩ = ⟨τ (H - 1 - k), hτN _ (by omega)⟩ := Fin.ext (hπσ k hk)
    rw [e, hst_snk _ (by omega)]
  have hpst : ∀ k (hk : k < H) h', Lm.st ⟨⟨σ k, hσN k hk⟩, h'⟩ = JR.p (JR.r₁ + (k : ℕ)) :=
    fun k hk _ => hst_src k hk
  refine ⟨⟨b, hbH⟩, Lm, by simp only; omega, fun i hi => ?_, ?_, fun r hr1' hr2' hro => ?_⟩
  · have hk : a + i + 1 < H := by omega
    refine ⟨⟨⟨σ (a + i + 1), hσN _ hk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ (a + i + 1), hσN _ hk⟩ : Fin _).val < (Q.π ⟨σ (a + i + 1), hσN _ hk⟩).val
      rw [hπσ _ hk]; exact hσlt _ _ hk (by omega)
    · rw [hpst _ hk]; congr 1; push_cast; omega
    · rw [hpair _ hk]; congr 1; simp only [hρdef]; split_ifs <;> push_cast <;> omega
  · have hk : a < H := by omega
    refine ⟨⟨⟨σ a, hσN _ hk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ a, hσN _ hk⟩ : Fin _).val < (Q.π ⟨σ a, hσN _ hk⟩).val
      rw [hπσ _ hk]; exact hσlt _ _ hk (by omega)
    · rw [hpst _ hk]; congr 1; omega
    · rw [hpair _ hk]; congr 1; simp only [hρdef]; split_ifs <;> omega
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = r - JR.r₁ :=
      ⟨(r - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hdk : d < H := by omega
    have hdab : d < a ∨ b < d := by omega
    refine ⟨⟨⟨σ d, hσN _ hdk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ d, hσN _ hdk⟩ : Fin _).val < (Q.π ⟨σ d, hσN _ hdk⟩).val
      rw [hπσ _ hdk]; exact hσlt _ _ hdk (by omega)
    · rw [hpst _ hdk]; congr 1; omega
    · rw [hpair _ hdk]; congr 1; simp only [hρdef]; split_ifs <;> omega

 
lemma idxOf_of_add_eq {gs ge : Rg.X} {JR : Rg.JRows gs ge} {a : Fin JR.h} {r : ℤ}
    (h : JR.r₁ + (a : ℤ) = r) : GlueCover.idxOf JR r = a := by
  apply Fin.ext
  show (r - JR.r₁).toNat % JR.h = a.val
  rw [show r - JR.r₁ = (a.val : ℤ) by omega, Int.toNat_natCast, Nat.mod_eq_of_lt a.isLt]

end RowGraph.JDisc

end GNW.Five
end Source_TorusFiveDiscWLinks

section Source_DiscCor3Main
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

open C3

 
def Cor3S (V : Type*) (K : ℕ) : Prop :=
  ∀ (s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (D : PDisc V (2 * K)), D.NoFree →
    ∀ (Lp : D.Linkage (Pairing.direct K)) (Lf : D.Linkage (sfold K s e hs hse heK)),
      (∀ j : Fin (2 * K), ¬ InBlock K 0 s e j → Lp.path j = Lf.path j) →
      ∃ L : D.Linkage (sfold K s e hs hse heK), L.IsTutte ∧
        L.Ctrl ⟨2 * K - 1, by omega⟩ ∧ L.Ctrl ⟨K - 1, by omega⟩ ∧
        NoCommon L ⟨2 * K - 1, by omega⟩ ⟨K - 1, by omega⟩

lemma noCommon_comm {n : ℕ} {D : PDisc V n} {P : Pairing n} {L : D.Linkage P} {a b : Fin n}
    (h : NoCommon L a b) : NoCommon L b a :=
  fun u hu h1 h2 => h u hu h2 h1

 
theorem cor3S_full (K : ℕ) (hK : 2 ≤ K) (D : PDisc V (2 * K))
    (Lp : D.Linkage (Pairing.direct K)) (Lf : D.Linkage (sfold K 1 K le_rfl (by omega) le_rfl)) :
    ∃ L : D.Linkage (sfold K 1 K le_rfl (by omega) le_rfl), L.IsTutte ∧
      L.Ctrl ⟨2 * K - 1, by omega⟩ ∧ L.Ctrl ⟨K - 1, by omega⟩ ∧
      NoCommon L ⟨2 * K - 1, by omega⟩ ⟨K - 1, by omega⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  let Lf' : D.Linkage (Pairing.fold (j + 2) (by omega)) :=
    Lf.congrP (fun i => (sfold_full_π (j + 2) hK i).symm)
  obtain ⟨L, hT, hC1, hC2⟩ := lemma2_aux j D Lp Lf'
  have hNC : NoCommon L ⟨2 * (j + 2) - 1, by omega⟩ ⟨j + 2 - 1, by omega⟩ :=
    noCommon (by omega) D Lp L hT
  have h' : ∀ i, (sfold (j + 2) 1 (j + 2) le_rfl (by omega) le_rfl).π i =
      (Pairing.fold (j + 2) (by omega)).π i := fun i => sfold_full_π (j + 2) hK i
  refine ⟨L.congrP h', (L.congrP_isTutte h').2 hT, (L.congrP_ctrl h' _).2 hC1,
    (L.congrP_ctrl h' _).2 hC2, (L.congrP_noCommon h' _ _).2 hNC⟩

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

open C3

 
lemma c3_rot_val {n : ℕ} (k : Fin n) (i : Fin n) :
    (((finRotate n ^ (k : ℕ)) i : Fin n) : ℕ) = ((i : ℕ) + k) % n :=
  Pairing.val_rot _ i

lemma c3_rot_symm_eq {n : ℕ} (k : Fin n) {x y : Fin n} (h : ((y : ℕ) + k) % n = x) :
    (finRotate n ^ (k : ℕ)).symm x = y := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [c3_rot_val]; exact h.symm

 
theorem cor3S_outer (K' : ℕ) (ih : Cor3S V K') (s e : ℕ) (hs : 2 ≤ s) (hse : s < e)
    (heK : e ≤ K' + 1) (D : PDisc V (2 * (K' + 1))) (hfree : D.NoFree)
    (Lp : D.Linkage (Pairing.direct (K' + 1)))
    (Lf : D.Linkage (sfold (K' + 1) s e (by omega) hse heK))
    (hsame : ∀ j : Fin (2 * (K' + 1)), ¬ InBlock (K' + 1) 0 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (sfold (K' + 1) s e (by omega) hse heK), L.IsTutte ∧
      L.Ctrl ⟨2 * (K' + 1) - 1, by omega⟩ ∧ L.Ctrl ⟨K' + 1 - 1, by omega⟩ ∧
      NoCommon L ⟨2 * (K' + 1) - 1, by omega⟩ ⟨K' + 1 - 1, by omega⟩ := by
  have hK' : 2 ≤ K' := by omega
  have hm : 1 ≤ 2 * K' := by omega
  set r : Fin (2 * (K' + 1)) := ⟨1, by omega⟩ with hr
  set ρ := finRotate (2 * (K' + 1)) ^ ((r : Fin (2 * (K' + 1))) : ℕ) with hρ
  have hρv : ∀ i : Fin (2 * (K' + 1)), ((ρ i : Fin _) : ℕ) = ((i : ℕ) + 1) % (2 * (K' + 1)) :=
    fun i => c3_rot_val r i
  let Dr : PDisc V (2 * K' + 2) := D.rotate r
  have hfr : Dr.NoFree := noFree_rotate D r hfree
  
  let Pp : Pairing (2 * K') := Pairing.direct K'
  let Pf : Pairing (2 * K') := sfold K' (s - 1) (e - 1) (by omega) (by omega) (by omega)
  have hPp : ∀ i, Pp.extendLast.π i = ((Pairing.direct (K' + 1)).rotate r).π i :=
    fun i => (rot1_direct_π K' (by omega) i).symm
  have hPf : ∀ i, Pf.extendLast.π i = ((sfold (K' + 1) s e (by omega) hse heK).rotate r).π i :=
    fun i => (rot1_sfold_π K' s e hs hse heK i).symm
  let Lpr : Dr.Linkage Pp.extendLast := (Lp.rotate r).congrP hPp
  let Lfr : Dr.Linkage Pf.extendLast := (Lf.rotate r).congrP hPf
  have hLpr : ∀ i, Lpr.path i = Lp.path (ρ i) := fun i => rfl
  have hLfr : ∀ i, Lfr.path i = Lf.path (ρ i) := fun i => rfl
  
  have hleaf : Lpr.path ⟨2 * K', by omega⟩ = Lfr.path ⟨2 * K', by omega⟩ := by
    rw [hLpr, hLfr]
    apply hsame
    have hv : ((ρ ⟨2 * K', by omega⟩ : Fin _) : ℕ) = 2 * (K' + 1) - 1 := by
      rw [hρv]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hv]
    exact (outer_notInBlock (K' + 1) s e hs hse heK).1
  have hW : Dr.Γ.IsPathFT (Lpr.path ⟨2 * K', by omega⟩) (Dr.t ⟨2 * K', by omega⟩)
      (Dr.t ⟨2 * K' + 1, by omega⟩) := by
    have h := Lpr.isPath ⟨2 * K', by omega⟩
    rwa [Pairing.extendLast_m] at h
  obtain ⟨Pd, E, hO, hSide⟩ := outerPath' (m := 2 * K') hm Dr hfr hW (Lpr.avoid _)
    (Linkage.leaf_avoid_t Lpr)
  have hSide' : OuterSide Dr Pd E (Lfr.path ⟨2 * K', by omega⟩) := by rw [← hleaf]; exact hSide
  obtain ⟨P0, hP0⟩ := hO.restrictOld Lpr hSide
  obtain ⟨F0, hF0⟩ := hO.restrictOld Lfr hSide'
  have hsame0 : ∀ j : Fin (2 * K'), ¬ InBlock K' 0 (s - 1) (e - 1) j → P0.path j = F0.path j := by
    intro j hj
    rw [hP0, hF0, hLpr, hLfr]
    apply hsame
    have hv : ((ρ (Fin.castLE (by omega) j) : Fin _) : ℕ) = ((j : ℕ) + 1) % (2 * K' + 2) := by
      rw [hρv]; rfl
    rw [hv, rot1_inBlock K' s e hs hse heK j j.isLt]
    exact hj
  obtain ⟨P', hT, hC1, hC2, hNC⟩ :=
    ih (s - 1) (e - 1) (by omega) (by omega) (by omega) E.old (GNW.PDisc.noFree_old E) P0 F0 hsame0
  
  have hC1' : P'.Ctrl ⟨2 * K' - 1, by have := E.hm; omega⟩ := hC1
  obtain ⟨L, hsameL, hnew, hLT, hLC, -, -, -⟩ :=
    E.extend P' hT hC1' none (fun k0 hk0 => by simp at hk0) False False (fun h => h.elim)
      (fun h => h.elim) (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
  
  have hdir : (Pairing.direct K').π ⟨K' - 1, by omega⟩ = ⟨K', by omega⟩ := by
    apply Fin.ext; rw [direct_val]; simp only; omega
  have hR : E.old.Γ.IsPathFT (P0.path ⟨K' - 1, by omega⟩) (E.old.t ⟨K' - 1, by omega⟩)
      (E.old.t ⟨K', by omega⟩) := by
    have h := P0.isPath ⟨K' - 1, by omega⟩
    rwa [hdir] at h
  have hsep := sep_of_noCommon E P' ⟨K' - 1, by omega⟩ (by simp only; omega) hNC
    (a := ⟨K' - 1, by omega⟩) (b := ⟨K', by omega⟩) le_rfl (by simp only [Fin.mk_lt_mk]; omega)
    hR (P0.avoid _)
  have hLB : L.Ctrl (Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K'))) :=
    (GNW.PDisc.ctrl_far E) P' L hsameL hnew ⟨K' - 1, by omega⟩ (by simp only; omega) hC2 hsep
  
  obtain ⟨L2, hpath2, -, hTut, hctrl, -⟩ := hO.lift hfr L
  have hL2T : L2.IsTutte := hTut hLT
  have hL2A : L2.Ctrl ⟨2 * K', by omega⟩ := hctrl _ hLC
  have hL2B : L2.Ctrl (Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K'))) := hctrl _ hLB
  have hL2N : NoCommon L2 ⟨2 * K', by omega⟩
      (Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K'))) := by
    have hp : Dr.Γ.IsPathFT (L2.path ⟨2 * K', by omega⟩) (Dr.t ⟨2 * K', by omega⟩)
        (Dr.t ⟨2 * K' + 1, by omega⟩) := by
      have h := L2.isPath ⟨2 * K', by omega⟩
      rwa [Pairing.extendLast_m] at h
    exact noCommon_of_path L2 ⟨2 * K', by omega⟩ (by simp only [Fin.mk_lt_mk]; omega) hp
      ⟨le_rfl, by simp only [Fin.mk_lt_mk]; omega⟩
      (Or.inr (by simp only [Fin.lt_def, Fin.coe_castLE]; omega))
  
  have ht : ∀ i, D.t i = Dr.t (ρ.symm i) := by
    intro i; show D.t i = D.t (ρ (ρ.symm i)); rw [Equiv.apply_symm_apply]
  have hP : ∀ i, ρ.symm ((sfold (K' + 1) s e (by omega) hse heK).π i) =
      Pf.extendLast.π (ρ.symm i) := by
    intro i
    rw [hPf, Pairing.rotate_π, Equiv.apply_symm_apply]
  have eA : ρ.symm ⟨2 * (K' + 1) - 1, by omega⟩ = ⟨2 * K', by omega⟩ :=
    c3_rot_symm_eq r (by
      show (2 * K' + 1) % (2 * (K' + 1)) = 2 * (K' + 1) - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have eB : ρ.symm ⟨K' + 1 - 1, by omega⟩ =
      Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K')) :=
    c3_rot_symm_eq r (by
      show (K' - 1 + 1) % (2 * (K' + 1)) = K' + 1 - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  refine ⟨L2.relabel (D₂ := D) rfl rfl ρ.symm ht hP,
    (L2.relabel_isTutte (D₂ := D) rfl rfl ρ.symm ht hP).2 hL2T, ?_, ?_, ?_⟩
  · exact (L2.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eA]; exact hL2A)
  · exact (L2.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eB]; exact hL2B)
  · exact (L2.relabel_noCommon (D₂ := D) rfl rfl ρ.symm ht hP _ _).2
      (by rw [eA, eB]; exact hL2N)

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

open C3

 
theorem cor3S_inner (K' : ℕ) (ih : Cor3S V K') (e : ℕ) (hse : 1 < e) (he : e < K' + 1)
    (D : PDisc V (2 * (K' + 1))) (hfree : D.NoFree)
    (Lp : D.Linkage (Pairing.direct (K' + 1)))
    (Lf : D.Linkage (sfold (K' + 1) 1 e le_rfl hse he.le))
    (hsame : ∀ j : Fin (2 * (K' + 1)), ¬ InBlock (K' + 1) 0 1 e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (sfold (K' + 1) 1 e le_rfl hse he.le), L.IsTutte ∧
      L.Ctrl ⟨2 * (K' + 1) - 1, by omega⟩ ∧ L.Ctrl ⟨K' + 1 - 1, by omega⟩ ∧
      NoCommon L ⟨2 * (K' + 1) - 1, by omega⟩ ⟨K' + 1 - 1, by omega⟩ := by
  set r : Fin (2 * (K' + 1)) := ⟨(K' + 1), by omega⟩ with hr
  set ρ := finRotate (2 * (K' + 1)) ^ ((r : Fin (2 * (K' + 1))) : ℕ) with hρ
  have hρv : ∀ i : Fin (2 * (K' + 1)), ((ρ i : Fin _) : ℕ) = ((i : ℕ) + (K' + 1)) % (2 * (K' + 1)) :=
    fun i => c3_rot_val r i
  let DK : PDisc V (2 * (K' + 1)) := D.rotate r
  have hfK : DK.NoFree := noFree_rotate D r hfree
  have hs' : 2 ≤ (K' + 1) + 1 - e := by omega
  have hPp : ∀ i, (Pairing.direct (K' + 1)).π i = ((Pairing.direct (K' + 1)).rotate r).π i :=
    fun i => (rotK_direct_π (K' + 1) (by omega) i).symm
  have hPf : ∀ i, (sfold (K' + 1) ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) (by omega) (by omega) (by omega)).π i =
      ((sfold (K' + 1) 1 e le_rfl hse he.le).rotate r).π i :=
    fun i => (rotK_sfold_π (K' + 1) 1 e le_rfl hse he.le i).symm
  let LpK : DK.Linkage (Pairing.direct (K' + 1)) := (Lp.rotate r).congrP hPp
  let LfK : DK.Linkage (sfold (K' + 1) ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) (by omega) (by omega) (by omega)) :=
    (Lf.rotate r).congrP hPf
  have hsameK : ∀ j : Fin (2 * (K' + 1)), ¬ InBlock (K' + 1) 0 ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) j →
      LpK.path j = LfK.path j := by
    intro j hj
    show Lp.path (ρ j) = Lf.path (ρ j)
    apply hsame
    rw [hρv, rotK_inBlock (K' + 1) 1 e le_rfl hse he.le j j.isLt]
    exact hj
  obtain ⟨L, hT, hC1, hC2, hNC⟩ :=
    cor3S_outer K' ih ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) hs' (by omega) (by omega) DK hfK LpK LfK hsameK
  have ht : ∀ i, D.t i = DK.t (ρ.symm i) := by
    intro i; show D.t i = D.t (ρ (ρ.symm i)); rw [Equiv.apply_symm_apply]
  have hP : ∀ i, ρ.symm ((sfold (K' + 1) 1 e le_rfl hse he.le).π i) =
      (sfold (K' + 1) ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) (by omega) (by omega) (by omega)).π (ρ.symm i) := by
    intro i
    rw [hPf, Pairing.rotate_π, Equiv.apply_symm_apply]
  have eA : ρ.symm ⟨2 * (K' + 1) - 1, by omega⟩ = ⟨(K' + 1) - 1, by omega⟩ :=
    c3_rot_symm_eq r (by
      show ((K' + 1) - 1 + (K' + 1)) % (2 * (K' + 1)) = 2 * (K' + 1) - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have eB : ρ.symm ⟨(K' + 1) - 1, by omega⟩ = ⟨2 * (K' + 1) - 1, by omega⟩ :=
    c3_rot_symm_eq r (by
      show (2 * (K' + 1) - 1 + (K' + 1)) % (2 * (K' + 1)) = (K' + 1) - 1
      rw [show 2 * (K' + 1) - 1 + (K' + 1) = ((K' + 1) - 1) + 2 * (K' + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)])
  refine ⟨L.relabel (D₂ := D) rfl rfl ρ.symm ht hP,
    (L.relabel_isTutte (D₂ := D) rfl rfl ρ.symm ht hP).2 hT, ?_, ?_, ?_⟩
  · exact (L.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eA]; exact hC2)
  · exact (L.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eB]; exact hC1)
  · exact (L.relabel_noCommon (D₂ := D) rfl rfl ρ.symm ht hP _ _).2
      (by rw [eA, eB]; exact noCommon_comm hNC)

 
theorem cor3S_all : ∀ K, Cor3S V K := by
  intro K
  induction K with
  | zero => intro s e hs hse heK; omega
  | succ K' ih =>
    intro s e hs hse heK D hfree Lp Lf hsame
    by_cases h2 : 2 ≤ s
    · exact cor3S_outer K' ih s e h2 hse heK D hfree Lp Lf hsame
    · obtain rfl : s = 1 := by omega
      by_cases hek : e = K' + 1
      · subst hek
        exact cor3S_full (K' + 1) (by omega) D Lp Lf
      · exact cor3S_inner K' ih e hse (by omega) D hfree Lp Lf hsame

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

open C3

 
def Cor3T (V : Type*) (K e1 : ℕ) : Prop :=
  ∀ (s e : ℕ) (he1 : e1 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (D : PDisc V (2 * K + e1)), D.NoFree →
    ∀ (Lp : D.Linkage (Pairing.strip K e1 0 he1 (Nat.zero_le 1)))
      (Lf : D.Linkage (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK)),
      (∀ j : Fin (2 * K + e1), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) →
      ∃ L : D.Linkage (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK), L.IsTutte ∧
        L.Ctrl ⟨2 * K + e1 - 1, by omega⟩

theorem cor3T_zero (K : ℕ) : Cor3T V K 0 := by
  intro s e he1 hs hse heK D hfree Lp Lf hsame
  have h' : ∀ i, (Pairing.direct K).π i = (Pairing.strip K 0 0 he1 (Nat.zero_le 1)).π i :=
    fun i => (strip00_π K i).symm
  obtain ⟨L, hT, hC1, -, -⟩ := cor3S_all K s e hs hse heK D hfree (Lp.congrP h') Lf hsame
  exact ⟨L, hT, Linkage.ctrl_cast L (by simp) hC1⟩

theorem cor3T_one (K : ℕ) : Cor3T V K 1 := by
  intro s e he1 hs hse heK D hfree Lp Lf hsame
  have hK : 2 ≤ K := by omega
  have hm : 0 < 2 * K := by omega
  set r : Fin (2 * K + 1) := ⟨K + 1, by omega⟩ with hr
  set ρ := finRotate (2 * K + 1) ^ ((r : Fin (2 * K + 1)) : ℕ) with hρ
  have hρv : ∀ i : Fin (2 * K + 1), ((ρ i : Fin _) : ℕ) = ((i : ℕ) + (K + 1)) % (2 * K + 1) :=
    fun i => c3_rot_val r i
  let DB : PDisc V (2 * K + 1) := D.rotate r
  have hfB : DB.NoFree := noFree_rotate D r hfree
  let Pp := (Pairing.strip K 1 0 le_rfl (Nat.zero_le 1)).rotate r
  let Pf := (Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).rotate r
  have h1p : Pp.π ⟨2 * K, by omega⟩ = ⟨2 * K, by omega⟩ := strip_sB K (by omega)
  have h1f : Pf.π ⟨2 * K, by omega⟩ = ⟨2 * K, by omega⟩ := sfold_sB K s e hs hse heK
  obtain ⟨Lp0, hLp0⟩ := skip_restrict hm DB Pp h1p (Lp.rotate r)
  obtain ⟨Lf0, hLf0⟩ := skip_restrict hm DB Pf h1f (Lf.rotate r)
  have hPp : ∀ i, (Pairing.direct K).π i = (Pp.dropSelf h1p).π i :=
    fun i => (strip_dropB_π K (by omega) i).symm
  have hPf : ∀ i, (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π i =
      (Pf.dropSelf h1f).π i := fun i => (sfold_dropB_π K s e hs hse heK i).symm
  have hsame' : ∀ j : Fin (2 * K), ¬ InBlock K 0 (K + 1 - e) (K + 1 - s) j →
      (Lp0.congrP hPp).path j = (Lf0.congrP hPf).path j := by
    intro j hj
    rw [Linkage.congrP_path, Linkage.congrP_path, hLp0, hLf0]
    show Lp.path (ρ ⟨j, by omega⟩) = Lf.path (ρ ⟨j, by omega⟩)
    apply hsame
    rw [hρv]
    exact fun h => hj ((rotB_inBlock K s e hs hse heK j j.isLt).1 h)
  obtain ⟨L'', hT, hC1, hC2, hNC⟩ := cor3S_all K (K + 1 - e) (K + 1 - s) (by omega) (by omega)
    (by omega) (DB.skipDisc hm) (skipDisc_noFree hm DB) (Lp0.congrP hPp) (Lf0.congrP hPf) hsame'
  have hPf' : ∀ i, (Pf.dropSelf h1f).π i =
      (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π i :=
    fun i => (hPf i).symm
  let L3 := L''.congrP hPf'
  have hT3 : L3.IsTutte := (L''.congrP_isTutte hPf').2 hT
  have hC13 : L3.Ctrl ⟨2 * K - 1, by omega⟩ := (L''.congrP_ctrl hPf' _).2 hC1
  have hC23 : L3.Ctrl ⟨K - 1, by omega⟩ := (L''.congrP_ctrl hPf' _).2 hC2
  have hNC3 : NoCommon L3 ⟨2 * K - 1, by omega⟩ ⟨K - 1, by omega⟩ :=
    (L''.congrP_noCommon hPf' _ _).2 hNC
  obtain ⟨L4, hT4, -, hfar⟩ := skip_lift hm DB Pf h1f L3 hT3 hC13
  have hC4 : L4.Ctrl ⟨K - 1, by omega⟩ :=
    hfar ⟨K - 1, by omega⟩ (by simp only; omega) hC23 hNC3
  have ht : ∀ i, D.t i = DB.t (ρ.symm i) := by
    intro i; show D.t i = D.t (ρ (ρ.symm i)); rw [Equiv.apply_symm_apply]
  have hP : ∀ i, ρ.symm ((Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).π i) =
      Pf.π (ρ.symm i) := by
    intro i
    show _ = (finRotate (2 * K + 1) ^ ((r : Fin (2 * K + 1)) : ℕ)).symm _
    rw [Equiv.apply_symm_apply]
  have eA : ρ.symm ⟨2 * K + 1 - 1, by omega⟩ = ⟨K - 1, by omega⟩ :=
    c3_rot_symm_eq r (by
      show (K - 1 + (K + 1)) % (2 * K + 1) = 2 * K + 1 - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  refine ⟨L4.relabel (D₂ := D) rfl rfl ρ.symm ht hP,
    (L4.relabel_isTutte (D₂ := D) rfl rfl ρ.symm ht hP).2 hT4, ?_⟩
  exact (L4.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eA]; exact hC4)

theorem cor3T_all (K e1 : ℕ) (he1 : e1 ≤ 1) : Cor3T V K e1 := by
  obtain rfl | rfl : e1 = 0 ∨ e1 = 1 := by omega
  · exact cor3T_zero K
  · exact cor3T_one K

 
theorem cor3_noFree {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2)) (hfree : D.NoFree)
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK), L.IsTutte := by
  obtain rfl | rfl : e2 = 0 ∨ e2 = 1 := by omega
  · obtain ⟨L, hT, -⟩ := cor3T_all K e1 he1 s e he1 hs hse heK D hfree Lp Lf hsame
    exact ⟨L, hT⟩
  · have hm : 0 < 2 * K + e1 := by omega
    have h1p := strip_sT K e1 he1
    have h1f := sfold_sT K e1 s e he1 hs hse heK
    obtain ⟨Lp0, hLp0⟩ := skip_restrict hm D _ h1p Lp
    obtain ⟨Lf0, hLf0⟩ := skip_restrict hm D _ h1f Lf
    have hPp : ∀ i, (Pairing.strip K e1 0 he1 (Nat.zero_le 1)).π i =
        ((Pairing.strip K e1 1 he1 le_rfl).dropSelf h1p).π i :=
      fun i => (strip_dropT_π K e1 he1 i).symm
    have hPf : ∀ i, (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK).π i =
        ((Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).dropSelf h1f).π i :=
      fun i => (sfold_dropT_π K e1 s e he1 hs hse heK i).symm
    have hsame' : ∀ j : Fin (2 * K + e1), ¬ InBlock K e1 s e j →
        (Lp0.congrP hPp).path j = (Lf0.congrP hPf).path j := by
      intro j hj
      rw [Linkage.congrP_path, Linkage.congrP_path, hLp0, hLf0]
      exact hsame _ hj
    obtain ⟨L'', hT, hC⟩ := cor3T_all K e1 he1 s e he1 hs hse heK (D.skipDisc hm)
      (skipDisc_noFree hm D) (Lp0.congrP hPp) (Lf0.congrP hPf) hsame'
    have hPf' : ∀ i, ((Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).dropSelf h1f).π i =
        (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK).π i := fun i => (hPf i).symm
    obtain ⟨L, hLT, -, -⟩ := skip_lift hm D _ h1f (L''.congrP hPf')
      ((L''.congrP_isTutte hPf').2 hT) ((L''.congrP_ctrl hPf' _).2 hC)
    exact ⟨L, hLT⟩

 
theorem cor3_main {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2))
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK), L.IsTutte := by
  obtain ⟨D', hfree', -, -, -, hdown, hup⟩ := reduceFree (by omega) D
  obtain ⟨Lp', hLp'⟩ := hdown Lp
  obtain ⟨Lf', hLf'⟩ := hdown Lf
  obtain ⟨L', hT'⟩ := cor3_noFree he1 he2 hs hse heK D' hfree' Lp' Lf' (fun j hj => by
    rw [hLp', hLf']; exact hsame j hj)
  obtain ⟨L, -, hT, -⟩ := hup L'
  exact ⟨L, hT hT'⟩

end PDisc

end GNW
end Source_DiscCor3Main
