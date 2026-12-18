import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part040
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part041
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscOuterCore
open Classical

namespace GNW

namespace OuterP

variable {V : Type*}

 
noncomputable def delSub (G : PGraph V) (Pd : Finset V) : G.SubData where
  W := G.verts \ Pd
  K := fun u v => G.adj u v ∧ u ∈ G.verts \ Pd ∧ v ∈ G.verts \ Pd
  K_symm := fun ⟨h, hu, hv⟩ => ⟨G.adj_symm h, hv, hu⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := Finset.sdiff_subset

variable {G : PGraph V} {ω a b : V}

 
def Adm (G : PGraph V) (ω a b : V) (W Q : List V) : Prop :=
  G.IsPathFT Q a b ∧ ω ∉ Q ∧ ∀ x ∈ Q, x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
    ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x

 
noncomputable def mu (G : PGraph V) (ω a b : V) (Q : List V) : ℕ :=
  2 * (inSet G ω Q (sideOf G ω a b Q)).card + Q.length

lemma memAvoid {A : List V} {z : V} :
    z ∈ {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ A} ↔ (z ∈ G.verts ∧ z ≠ ω ∧ z ∉ A) := Iff.rfl

lemma getD_length_eq (Q : List V) (ω : V) : Q.getD Q.length ω = ω := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_refl _)]
  rfl

lemma getD_cons_pos {Q : List V} {ω : V} {j : ℕ} (hj : 0 < j) :
    (ω :: Q).getD j ω = Q.getD (j - 1) ω := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp

lemma getD_reverse_eq {Q : List V} {ω : V} {k : ℕ} (hk : k < Q.length) :
    Q.reverse.getD k ω = Q.getD (Q.length - 1 - k) ω := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hk]

 
lemma inSet_far (hrot : G.rot ω a = b) (hωa : G.adj ω a) (hωb : G.adj ω b) (hab : a ≠ b)
    {W : List V} (hWt : ∀ w, G.adj ω w → w ≠ a → w ≠ b → w ∉ W) {Q : List V}
    (hQ : G.IsPathFT Q a b)
    (hQW : ∀ x ∈ Q, x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
      ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x)
    {s : V → Prop} (hs : IsSide G ω a b Q s) {x : V} (hx : x ∈ inSet G ω Q s) :
    x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
      ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x := by
  obtain ⟨-, -, -, hns⟩ := (mem_inSet G ω).1 hx
  right
  intro w hw hwa hwb hr
  have hwQ : w ∉ Q := by
    intro hwQ
    rcases hQW w hwQ with h | h
    · exact hWt w hw hwa hwb h
    · exact h w hw hwa hwb Relation.ReflTransGen.refl
  have hr' : G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} w x := by
    refine reachIn_restrict G hr (memAvoid.2 ⟨G.adj_mem' hw, (G.adj_ne hw).symm, hwQ⟩) ?_
    intro z hz hwz
    obtain ⟨hzv, hzω, hzW⟩ := memAvoid.1 hz
    refine memAvoid.2 ⟨hzv, hzω, fun hzQ => ?_⟩
    rcases hQW z hzQ with h | h
    · exact hzW h
    · exact h w hw hwa hwb hwz
  have hsw : s w := hs.omega_nbr hωa hωb hab hrot hQ.first_mem hQ.last_mem hw hwQ
  exact hns ((hs.iff_of_reachIn (fun z hz => ⟨(memAvoid.1 hz).2.2, (memAvoid.1 hz).2.1⟩) hr').1 hsw)

 
theorem outerCore (hfree : Free G ω) (hrot : G.rot ω a = b) (hωa : G.adj ω a)
    (hωb : G.adj ω b) (hab : a ≠ b) {W : List V} (hW : G.IsPathFT W a b) (hWω : ω ∉ W)
    (hWt : ∀ w, G.adj ω w → w ≠ a → w ≠ b → w ∉ W) :
    ∃ (Q : List V) (Pd : Finset V),
      G.IsPathFT Q a b ∧ ω ∉ Q ∧
      (∀ x, (x ∈ Q ∨ x ∈ Pd) → x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
          ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x) ∧
      (∀ x ∈ Pd, x ∈ G.verts ∧ x ≠ ω ∧ x ∉ Q) ∧
      (∀ w, G.adj ω w → w ∉ Pd) ∧
      (∀ x ∈ Pd, ∃ r ∈ Q, ∀ y, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y →
          y ∈ Pd ∧ ∀ z, G.adj y z → z ∈ Pd ∨ z = r) ∧
      (∀ x ∈ Q, G.OnFace a ω x) ∧
      (∀ x, G.OnFace a ω x → x ≠ ω → x ∈ Q ∨ x ∈ Pd) ∧
      (∀ k < Q.length, (G.restrict (delSub G Pd)).faceSeq a ω (k + 2) = Q.reverse.getD k ω) ∧
      (G.restrict (delSub G Pd)).dartSeq a ω (Q.length + 1) = (a, ω) := by
  classical
  have hex : ∃ n, ∃ Q, Adm G ω a b W Q ∧ mu G ω a b Q = n :=
    ⟨_, W, ⟨hW, hWω, fun x hx => Or.inl hx⟩, rfl⟩
  obtain ⟨Q, ⟨hQ, hQω, hQW⟩, hQmu⟩ := Nat.find_spec hex
  have hmin : ∀ Q', Adm G ω a b W Q' → ¬ mu G ω a b Q' < mu G ω a b Q := by
    intro Q' h' hlt
    rw [hQmu] at hlt
    exact Nat.find_min hex hlt ⟨Q', h', rfl⟩
  have hs : IsSide G ω a b Q (sideOf G ω a b Q) :=
    sideOf_spec G ω a b (exists_isSide G ω a b hQ hQω hωa hωb hab)
  set s := sideOf G ω a b Q with hs_def
  have haQ : a ∈ Q := hQ.first_mem
  have hbQ : b ∈ Q := hQ.last_mem
  have hL2 : 2 ≤ Q.length := hQ.two_le_length hab
  have hωv : ω ∈ G.verts := G.adj_mem hωa
  have hQnd : Q.Nodup := hQ.isPath.nodup
  have hQ0 : Q.getD 0 ω = a := getD_zero_of_pathFT G hQ
  have hQL : Q.getD (Q.length - 1) ω = b := getD_last_of_pathFT G hQ
  have hQLω : Q.getD Q.length ω = ω := getD_length_eq Q ω
  
  have hshort : ∀ (P : List V) (i j : ℕ), i < j → j < Q.length →
      G.IsPathFT (splice Q P i j) a b →
      (∀ z ∈ P, z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q ∧ ¬ s z) → P.Nodup → (P ≠ [] ∨ i + 2 ≤ j) →
      (G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
          ((P ++ [Q.getD j ω]).getD 0 ω) ∨
        G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
          (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _))) → False := by
    intro P i j hij hj hQ' hP hPnd hne harc
    have hQ'ω : ω ∉ splice Q P i j := by
      intro h
      rcases mem_splice h with h | h
      · exact hQω h
      · exact (hP ω h).2.1 rfl
    have hadm : Adm G ω a b W (splice Q P i j) := by
      refine ⟨hQ', hQ'ω, fun x hx => ?_⟩
      rcases mem_splice hx with h | h
      · exact hQW x h
      · exact inSet_far hrot hωa hωb hab hWt hQ hQW hs ((mem_inSet G ω).2 (hP x h))
    have hs' := sideOf_spec G ω a b (exists_isSide G ω a b hQ' hQ'ω hωa hωb hab)
    refine hmin _ hadm ?_
    unfold mu
    exact shortcut hfree hrot hωa hωb hab hQ hQω hs hij hj hQ' hQ'ω hs' hP hPnd hne harc
  
  have htri : ∀ l < Q.length, G.adj (Q.getD l ω) ((ω :: Q).getD l ω) ∧
      G.adj (Q.getD l ω) (Q.getD (l + 1) ω) ∧ (ω :: Q).getD l ω ≠ Q.getD (l + 1) ω ∧
      Q.getD l ω ≠ ω ∧ ((ω :: Q).getD l ω = ω ∨ (ω :: Q).getD l ω ∈ Q) ∧
      (Q.getD (l + 1) ω = ω ∨ Q.getD (l + 1) ω ∈ Q) :=
    fun l hl => tri_props G hQ hQω hωa hωb hab (tri_index hl)
  
  have hM1 : ∀ l < Q.length, ∀ w, G.InArc (Q.getD l ω) (Q.getD (l + 1) ω) ((ω :: Q).getD l ω) w →
      w ∉ Q ∧ w ≠ ω := by
    intro l hl w hw
    obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri l hl
    have hwadj : G.adj (Q.getD l ω) w := inArc_adj hvn hw
    have hwn : w ≠ Q.getD (l + 1) ω := inArc_ne_left hvn hvp hpn.symm hw
    have hwp : w ≠ (ω :: Q).getD l ω := inArc_ne_right hw
    have hwω : w ≠ ω := by
      intro hw0
      rw [hw0] at hwadj hwn hwp
      have hv : Q.getD l ω = a ∨ Q.getD l ω = b := by
        by_contra hc
        push_neg at hc
        rcases hQW _ (getD_mem hl) with h | h
        · exact hWt _ (G.adj_symm hwadj) hc.1 hc.2 h
        · exact h _ (G.adj_symm hwadj) hc.1 hc.2 Relation.ReflTransGen.refl
      rcases hv with hv | hv
      · have h0 : l = 0 := index_inj hQnd hl (by omega) (hv.trans hQ0.symm)
        subst h0
        exact hwp (by simp)
      · have h0 : l = Q.length - 1 := index_inj hQnd hl (by omega) (hv.trans hQL.symm)
        apply hwn
        rw [h0, Nat.sub_add_cancel (by omega), hQLω]
    refine ⟨fun hwQ => ?_, hwω⟩
    obtain ⟨i, hi, rfl⟩ := exists_index_of_mem (ω := ω) hwQ
    have hil : i ≠ l := by
      rintro rfl
      exact G.adj_irrefl _ hwadj
    rcases Nat.lt_or_gt_of_ne hil with hlt | hgt
    · have hi2 : i + 2 ≤ l := by
        by_contra h
        have h1 : i + 1 = l := by omega
        apply hwp
        rw [getD_cons_pos (by omega), ← h1, Nat.add_sub_cancel]
      refine hshort [] i l hlt hl ?_ (by simp) List.nodup_nil (Or.inr hi2) (Or.inr ?_)
      · exact splice_isPathFT G hQ hlt hl (by simp) List.nodup_nil
          (by simpa using (G.adj_symm hwadj))
      · simpa using hw
    · have hl2 : l + 2 ≤ i := by
        by_contra h
        have h1 : l + 1 = i := by omega
        exact hwn (by rw [h1])
      refine hshort [] l i hgt hi ?_ (by simp) List.nodup_nil (Or.inr hl2) (Or.inl ?_)
      · exact splice_isPathFT G hQ hgt hi (by simp) List.nodup_nil (by simpa using hwadj)
      · simpa using hw
  have hsR : ∀ {x y}, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y → (s x ↔ s y) :=
    fun h => hs.iff_of_reachIn (fun z hz => ⟨(memAvoid.1 hz).2.2, (memAvoid.1 hz).2.1⟩) h
  
  have hM2 : ∀ y y' l l', y ∈ inSet G ω Q s → y' ∈ inSet G ω Q s → l < Q.length →
      l' < Q.length → G.adj y (Q.getD l ω) → G.adj y' (Q.getD l' ω) →
      G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' → l = l' := by
    have key : ∀ y y' l l', y ∈ inSet G ω Q s → y' ∈ inSet G ω Q s → l < l' →
        l' < Q.length → G.adj y (Q.getD l ω) → G.adj y' (Q.getD l' ω) →
        G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' → False := by
      intro y y' l l' hy hy' hll' hl' hya hya' hr
      obtain ⟨hyv, hyω, hyQ, hys⟩ := (mem_inSet G ω).1 hy
      obtain ⟨P, hP, hPA⟩ := G.exists_isPathFT_of_reachIn hr hyv (memAvoid.2 ⟨hyv, hyω, hyQ⟩)
      have hPz : ∀ z ∈ P, z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q ∧ ¬ s z := by
        intro z hz
        obtain ⟨hzv, hzω, hzQ⟩ := memAvoid.1 (hPA z hz)
        refine ⟨hzv, hzω, hzQ, fun hsz => hys ?_⟩
        obtain ⟨l₁, l₂, hPeq, hpre, -⟩ := hP.exists_split hz
        have hsub : ∀ u ∈ l₁ ++ [z], u ∈ P := by
          intro u hu
          rw [hPeq]
          simp only [List.mem_append, List.mem_singleton, List.mem_cons] at hu ⊢
          tauto
        have hr' : G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y z :=
          hpre.reachIn (fun u hu => hPA u (hsub u hu))
        exact (hsR hr').2 hsz
      have hl : l < Q.length := by omega
      have hQl'P : Q.getD l' ω ∉ P := fun h => (hPz _ h).2.2.1 (getD_mem hl')
      have hQlP : Q.getD l ω ∉ P := fun h => (hPz _ h).2.2.1 (getD_mem hl)
      have hP1 : G.IsPathFT (Q.getD l ω :: P) (Q.getD l ω) y' := hP.cons (G.adj_symm hya) hQlP
      have hll'ne : Q.getD l' ω ≠ Q.getD l ω := fun h => by
        have := index_inj hQnd hl' hl h
        omega
      have hP2 : G.IsPathFT ((Q.getD l ω :: P) ++ [Q.getD l' ω]) (Q.getD l ω) (Q.getD l' ω) :=
        hP1.concat hya' (by
          intro h
          rcases List.mem_cons.1 h with h | h
          · exact hll'ne h
          · exact hQl'P h)
      have hch : ((Q.getD l ω) :: (P ++ [Q.getD l' ω])).IsChain G.adj := by
        have := hP2.isPath.isChain
        rwa [List.cons_append] at this
      have hPne : P ≠ [] := hP.isPath.ne_nil
      have hhead : (P ++ [Q.getD l' ω]).getD 0 ω = y := by
        obtain ⟨p0, ps, rfl⟩ := List.exists_cons_of_ne_nil hPne
        have h := hP.2.1
        simp only [List.head?_cons, Option.some.injEq] at h
        simp [h]
      refine hshort P l l' hll' hl' (splice_isPathFT G hQ hll' hl'
        (fun z hz => ⟨(hPz z hz).1, (hPz z hz).2.2.1⟩) hP.isPath.nodup hch) hPz hP.isPath.nodup
        (Or.inl hPne) (Or.inl ?_)
      rw [hhead]
      exact hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hl) (G.adj_symm hya) hyQ hyω hys
    intro y y' l l' hy hy' hl hl' hya hya' hr
    rcases Nat.lt_trichotomy l l' with h | h | h
    · exact (key y y' l l' hy hy' h hl' hya hya' hr).elim
    · exact h
    · exact (key y' y l' l hy' hy h hl hya' hya (G.reachIn_symm hr)).elim
  
  have hPdR : ∀ x ∈ inSet G ω Q s, ∀ y, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y →
      y ∈ inSet G ω Q s := by
    intro x hx y hr
    obtain ⟨-, -, -, hxs⟩ := (mem_inSet G ω).1 hx
    by_cases hxy : x = y
    · rw [← hxy]; exact hx
    obtain ⟨hyA, -⟩ := G.reachIn_mem_right hr hxy
    obtain ⟨hyv, hyω, hyQ⟩ := memAvoid.1 hyA
    exact (mem_inSet G ω).2 ⟨hyv, hyω, hyQ, fun h => hxs ((hsR hr).2 h)⟩
  have hnbr : ∀ y ∈ inSet G ω Q s, ∀ z, G.adj y z → z ∈ inSet G ω Q s ∨ z ∈ Q := by
    intro y hy z hz
    obtain ⟨-, hyω, hyQ, hys⟩ := (mem_inSet G ω).1 hy
    by_cases hzQ : z ∈ Q
    · exact Or.inr hzQ
    by_cases hzω : z = ω
    · rw [hzω] at hz
      exact (hys (hs.omega_nbr hωa hωb hab hrot haQ hbQ (G.adj_symm hz) hyQ)).elim
    left
    exact (mem_inSet G ω).2 ⟨G.adj_mem' hz, hzω, hzQ,
      fun h => hys ((hs.adj_iff y z hz hyQ hyω hzQ hzω).2 h)⟩
  
  have hroot : ∀ x ∈ inSet G ω Q s, ∃ r ∈ Q, ∀ y,
      G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y →
      y ∈ inSet G ω Q s ∧ ∀ z, G.adj y z → z ∈ inSet G ω Q s ∨ z = r := by
    intro x hx
    by_cases h : ∃ y z, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y ∧ G.adj y z ∧ z ∈ Q
    · obtain ⟨y0, r, hy0, hr, hrQ⟩ := h
      refine ⟨r, hrQ, fun y hy => ⟨hPdR x hx y hy, fun z hz => ?_⟩⟩
      rcases hnbr y (hPdR x hx y hy) z hz with h | hzQ
      · exact Or.inl h
      · right
        obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) hzQ
        obtain ⟨l', hl', rfl⟩ := exists_index_of_mem (ω := ω) hrQ
        have := hM2 y y0 l l' (hPdR x hx y hy) (hPdR x hx y0 hy0) hl hl' hz hr
          (G.reachIn_trans (G.reachIn_symm hy) hy0)
        rw [this]
    · refine ⟨a, haQ, fun y hy => ⟨hPdR x hx y hy, fun z hz => ?_⟩⟩
      rcases hnbr y (hPdR x hx y hy) z hz with h' | hzQ
      · exact Or.inl h'
      · exact (h ⟨y, z, hy, hz, hzQ⟩).elim
  
  have hmarc : ∀ l < Q.length, ∀ w,
      G.InArc (Q.getD l ω) (Q.getD (l + 1) ω) ((ω :: Q).getD l ω) w →
      w ∈ inSet G ω Q s ∧ G.adj (Q.getD l ω) w := by
    intro l hl w hw
    obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri l hl
    have hwadj := inArc_adj hvn hw
    obtain ⟨hwQ, hwω⟩ := hM1 l hl w hw
    exact ⟨(mem_inSet G ω).2 ⟨G.adj_mem' hwadj, hwω, hwQ,
      (hs.arc _ _ _ (tri_index hl) w hwadj hwQ hwω).2 hw⟩, hwadj⟩
  
  have hK : ∀ u v, (delSub G (inSet G ω Q s)).K u v ↔
      (G.adj u v ∧ u ∈ G.verts \ inSet G ω Q s ∧ v ∈ G.verts \ inSet G ω Q s) :=
    fun _ _ => Iff.rfl
  have hnotPd : ∀ z, (z = ω ∨ z ∈ Q) → z ∈ G.verts \ inSet G ω Q s := by
    intro z hz
    rcases hz with hz | hz
    · rw [hz]
      exact Finset.mem_sdiff.2 ⟨hωv, fun h => ((mem_inSet G ω).1 h).2.1 rfl⟩
    · exact Finset.mem_sdiff.2 ⟨hQ.mem_verts hz, fun h => ((mem_inSet G ω).1 h).2.2.1 hz⟩
  set G' := G.restrict (delSub G (inSet G ω Q s)) with hG'
  have hrotQ : ∀ l < Q.length, G'.rot (Q.getD l ω) (Q.getD (l + 1) ω) = (ω :: Q).getD l ω := by
    intro l hl
    obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri l hl
    show G.subRot (delSub G (inSet G ω Q s)).K _ _ = _
    refine subRot_eq_of_arc G _ hvn hvp hpn.symm
      ((hK _ _).2 ⟨hvp, hnotPd _ (Or.inr (getD_mem hl)), hnotPd _ hp⟩) ?_
    intro w hw hKw
    exact (Finset.mem_sdiff.1 ((hK _ _).1 hKw).2.2).2 (hmarc l hl w hw).1
  have hrotω : G'.rot ω a = b := by
    show G.subRot (delSub G (inSet G ω Q s)).K ω a = b
    have hKb : (delSub G (inSet G ω Q s)).K ω (G.rot ω a) := by
      rw [hrot]
      exact (hK _ _).2 ⟨hωb, hnotPd ω (Or.inl rfl), hnotPd b (Or.inr hbQ)⟩
    rw [subRot_eq_rot G _ hKb, hrot]
  have hds : ∀ k, k < Q.length → G'.dartSeq a ω (k + 1) =
      ((if k = 0 then ω else Q.getD (Q.length - k) ω), Q.getD (Q.length - 1 - k) ω) := by
    intro k
    induction k with
    | zero =>
      intro _
      show (ω, G'.rot ω a) = _
      rw [hrotω, if_pos rfl, Nat.sub_zero, hQL]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      show ((G'.dartSeq a ω (k + 1)).2,
        G'.rot (G'.dartSeq a ω (k + 1)).2 (G'.dartSeq a ω (k + 1)).1) = _
      rw [ih']
      dsimp only
      have hj : Q.length - 1 - k < Q.length := by omega
      have hnx : (if k = 0 then ω else Q.getD (Q.length - k) ω) =
          Q.getD (Q.length - 1 - k + 1) ω := by
        split_ifs with h0
        · subst h0
          rw [show Q.length - 1 - 0 + 1 = Q.length by omega, hQLω]
        · rw [show Q.length - 1 - k + 1 = Q.length - k by omega]
      rw [hnx, hrotQ _ hj, getD_cons_pos (by omega), if_neg (Nat.succ_ne_zero k)]
      refine Prod.ext ?_ ?_
      · show Q.getD (Q.length - 1 - k) ω = Q.getD (Q.length - (k + 1)) ω
        congr 1
        omega
      · show Q.getD (Q.length - 1 - k - 1) ω = Q.getD (Q.length - 1 - (k + 1)) ω
        congr 1
  have hfac1 : ∀ k < Q.length, G'.faceSeq a ω (k + 2) = Q.reverse.getD k ω := by
    intro k hk
    show (G'.dartSeq a ω (k + 1)).2 = _
    rw [hds k hk, getD_reverse_eq hk]
  have hfac2 : G'.dartSeq a ω (Q.length + 1) = (a, ω) := by
    obtain ⟨L', hL'⟩ : ∃ L', Q.length = L' + 1 := ⟨Q.length - 1, by omega⟩
    have h := hds L' (by omega)
    rw [hL']
    show ((G'.dartSeq a ω (L' + 1)).2,
      G'.rot (G'.dartSeq a ω (L' + 1)).2 (G'.dartSeq a ω (L' + 1)).1) = (a, ω)
    rw [h, if_neg (by omega)]
    dsimp only
    rw [show Q.length - 1 - L' = 0 by omega, show Q.length - L' = 0 + 1 by omega,
      hrotQ 0 (by omega), hQ0]
    simp
  
  have hface_dart : ∀ d, d < Q.length →
      G.DartOnFace a ω (Q.getD (Q.length - 1 - d + 1) ω) (Q.getD (Q.length - 1 - d) ω) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨1, ?_⟩
      show (ω, G.rot ω a) = _
      rw [hrot, Nat.sub_zero, Nat.sub_add_cancel (by omega), hQLω, hQL]
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hjL : Q.length - 1 - d < Q.length := by omega
      have hexc : G.DartOnFace (Q.getD (Q.length - 1 - d + 1) ω) (Q.getD (Q.length - 1 - d) ω)
          (Q.getD (Q.length - 1 - d) ω) ((ω :: Q).getD (Q.length - 1 - d) ω) := by
        obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri _ hjL
        let S : Set V := {y | y ∈ inSet G ω Q s ∧ ∃ y',
          G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' ∧
            G.adj y' (Q.getD (Q.length - 1 - d) ω)}
        have hSmem : ∀ y, y ∈ S ↔ (y ∈ inSet G ω Q s ∧ ∃ y',
            G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' ∧
              G.adj y' (Q.getD (Q.length - 1 - d) ω)) := fun _ => Iff.rfl
        have hnotS : ∀ z, (z = ω ∨ z ∈ Q) → z ∉ S := by
          intro z hz hzS
          have := (mem_inSet G ω).1 ((hSmem z).1 hzS).1
          rcases hz with hz | hz
          · exact this.2.1 hz
          · exact this.2.2.1 hz
        have harcS : ∀ w, G.InArc (Q.getD (Q.length - 1 - d) ω)
            (Q.getD (Q.length - 1 - d + 1) ω) ((ω :: Q).getD (Q.length - 1 - d) ω) w → w ∈ S := by
          intro w hw
          obtain ⟨hwPd, hwadj⟩ := hmarc _ hjL w hw
          exact (hSmem w).2 ⟨hwPd, w, Relation.ReflTransGen.refl, G.adj_symm hwadj⟩
        refine excursion G S (G.adj_symm hvn) (hnotS _ hn) (hnotS _ (Or.inr (getD_mem hjL))) ?_ ?_
        · intro y hy z hz
          obtain ⟨hyPd, y', hyy', hy'v⟩ := (hSmem y).1 hy
          rcases hnbr y hyPd z hz with hzPd | hzQ
          · left
            refine (hSmem z).2 ⟨hzPd, y', ?_, hy'v⟩
            obtain ⟨hzv, hzω, hzQ, -⟩ := (mem_inSet G ω).1 hzPd
            obtain ⟨hyv, hyω, hyQ, -⟩ := (mem_inSet G ω).1 hyPd
            exact G.reachIn_trans (Relation.ReflTransGen.single
              ⟨G.adj_symm hz, memAvoid.2 ⟨hzv, hzω, hzQ⟩, memAvoid.2 ⟨hyv, hyω, hyQ⟩⟩) hyy'
          · right
            obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) hzQ
            have := hM2 y y' l _ hyPd (hPdR y hyPd y' hyy') hl hjL hz hy'v hyy'
            rw [this]
        · intro x hx
          rcases hx with rfl | ⟨hxS, hvx⟩
          · rcases rot_inArc_first hvn hvp hpn.symm with h | h
            · exact Or.inr h
            · exact Or.inl (harcS _ h)
          · obtain ⟨hxPd, -⟩ := (hSmem x).1 hxS
            obtain ⟨-, hxω, hxQ, hxs⟩ := (mem_inSet G ω).1 hxPd
            have hxarc := hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hjL) hvx hxQ hxω hxs
            rcases rot_inArc_succ hvn hvp hpn.symm hxarc with h | h
            · exact Or.inr h
            · exact Or.inl (harcS _ h)
      have h2 := G.dartOnFace_trans ih' hexc
      rw [getD_cons_pos (by omega)] at h2
      rw [show Q.length - 1 - (d + 1) + 1 = Q.length - 1 - d by omega,
        show Q.length - 1 - (d + 1) = Q.length - 1 - d - 1 by omega]
      exact h2
  have hface1 : ∀ x ∈ Q, G.OnFace a ω x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := exists_index_of_mem (ω := ω) hx
    obtain ⟨n, hn⟩ := hface_dart (Q.length - 1 - j) (by omega)
    rw [show Q.length - 1 - (Q.length - 1 - j) = j by omega] at hn
    refine ⟨n + 1, ?_⟩
    show (G.dartSeq a ω n).2 = _
    rw [hn]
  have hface2 : ∀ x, G.OnFace a ω x → x ≠ ω → x ∈ Q ∨ x ∈ inSet G ω Q s := by
    intro x hx hxω
    by_cases hxQ : x ∈ Q
    · exact Or.inl hxQ
    right
    obtain ⟨n, hn⟩ := hx
    have hxv : x ∈ G.verts := by
      have := G.dartSeq_adj (G.adj_symm hωa) n
      rw [← hn]
      exact G.adj_mem this
    exact (mem_inSet G ω).2 ⟨hxv, hxω, hxQ, hs.face x ⟨n, hn⟩ hxQ hxω⟩
  refine ⟨Q, inSet G ω Q s, hQ, hQω, ?_, ?_, ?_, hroot, hface1, hface2, hfac1, hfac2⟩
  · intro x hx
    rcases hx with hx | hx
    · exact hQW x hx
    · exact inSet_far hrot hωa hωb hab hWt hQ hQW hs hx
  · intro x hx
    obtain ⟨h1, h2, h3, -⟩ := (mem_inSet G ω).1 hx
    exact ⟨h1, h2, h3⟩
  · intro w hw hwPd
    obtain ⟨-, -, hwQ, hws⟩ := (mem_inSet G ω).1 hwPd
    exact hws (hs.omega_nbr hωa hωb hab hrot haQ hbQ hw hwQ)

end OuterP

end GNW
end Source_DiscOuterCore

section Source_EmbeddingBridgeModel
open Function Set

namespace GNW.Bridge


 

lemma exists_pos_le_of_finite {ι : Type*} [Finite ι] (Q : ι → ℝ → Prop)
    (hQ : ∀ i, ∃ c > 0, Q i c) (hdown : ∀ i c c', Q i c → 0 < c' → c' ≤ c → Q i c') :
    ∃ c > 0, ∀ i, Q i c := by
  choose c hc hQc using hQ
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_min c
    exact ⟨c i0, hc i0, fun i => hdown i (c i) (c i0) (hQc i) (hc i0) (hi0 i)⟩

lemma exists_pos_le_of_compact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ c > 0, ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    exact ⟨f x0, hpos x0 hx0, fun x hx => isMinOn_iff.1 hmin x hx⟩

 

section Drawing

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (Dr : TorusDrawing G)

lemma drawing_vsep : ∃ δ > 0, ∀ u v, u ≠ v → δ ≤ dist (Dr.pos u) (Dr.pos v) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_of_finite (ι := V × V)
    (fun i c => i.1 ≠ i.2 → c ≤ dist (Dr.pos i.1) (Dr.pos i.2))
    (fun i => by
      by_cases hi : i.1 = i.2
      · exact ⟨1, one_pos, fun h' => absurd hi h'⟩
      · exact ⟨dist (Dr.pos i.1) (Dr.pos i.2),
          dist_pos.2 (Dr.pos_injective.ne hi), fun _ => le_rfl⟩)
    (fun i c c' hc _ hle hi => hle.trans (hc hi))
  exact ⟨δ, hδ, fun u v huv => h (u, v) huv⟩

lemma arc_ne_pos (d : G.Dart) (w : V) (hw1 : w ≠ d.fst) (hw2 : w ≠ d.snd) (t : unitInterval) :
    Dr.arc d t ≠ Dr.pos w := by
  by_cases h0 : t = 0
  · subst h0
    rw [(Dr.arc d).source]
    exact Dr.pos_injective.ne (Ne.symm hw1)
  by_cases h1 : t = 1
  · subst h1
    rw [(Dr.arc d).target]
    exact Dr.pos_injective.ne (Ne.symm hw2)
  exact Dr.arc_avoid d t (lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0))
    (lt_of_le_of_ne unitInterval.le_one' h1) w

lemma drawing_avoid : ∃ ν > 0, ∀ (d : G.Dart) (w : V), w ≠ d.fst → w ≠ d.snd →
    ∀ t, ν ≤ dist (Dr.arc d t) (Dr.pos w) := by
  classical
  obtain ⟨ν, hν, h⟩ := exists_pos_le_of_finite (ι := G.Dart × V)
    (fun i c => i.2 ≠ i.1.fst → i.2 ≠ i.1.snd → ∀ t, c ≤ dist (Dr.arc i.1 t) (Dr.pos i.2))
    (fun i => by
      by_cases hi : i.2 ≠ i.1.fst ∧ i.2 ≠ i.1.snd
      · obtain ⟨c, hc, hc'⟩ := exists_pos_le_of_compact (K := (Set.univ : Set unitInterval))
          isCompact_univ ((Dr.arc i.1).continuous.dist continuous_const)
          (fun t _ => dist_pos.2 (arc_ne_pos Dr i.1 i.2 hi.1 hi.2 t))
        exact ⟨c, hc, fun _ _ t => hc' t (Set.mem_univ t)⟩
      · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩)
    (fun i c c' hc _ hle h1 h2 t => hle.trans (hc h1 h2 t))
  exact ⟨ν, hν, fun d w h1 h2 t => h (d, w) h1 h2 t⟩

lemma drawing_edge_sep (R : ℝ) (hR : 0 < R) : ∃ μ > 0, ∀ d f : G.Dart, d.edge ≠ f.edge →
    ∀ s t, R ≤ dist (Dr.arc d s) (Dr.pos d.fst) → R ≤ dist (Dr.arc d s) (Dr.pos d.snd) →
      μ ≤ dist (Dr.arc d s) (Dr.arc f t) := by
  classical
  obtain ⟨μ, hμ, h⟩ := exists_pos_le_of_finite (ι := G.Dart × G.Dart)
    (fun i c => i.1.edge ≠ i.2.edge → ∀ s t, R ≤ dist (Dr.arc i.1 s) (Dr.pos i.1.fst) →
      R ≤ dist (Dr.arc i.1 s) (Dr.pos i.1.snd) → c ≤ dist (Dr.arc i.1 s) (Dr.arc i.2 t))
    (fun i => by
      by_cases he : i.1.edge ≠ i.2.edge
      · let K : Set (unitInterval × unitInterval) :=
          {p | R ≤ dist (Dr.arc i.1 p.1) (Dr.pos i.1.fst) ∧
            R ≤ dist (Dr.arc i.1 p.1) (Dr.pos i.1.snd)}
        have hKc : IsClosed K := by
          change IsClosed ({p : unitInterval × unitInterval |
            R ≤ dist (Dr.arc i.1 p.1) (Dr.pos i.1.fst)} ∩
            {p : unitInterval × unitInterval |
              R ≤ dist (Dr.arc i.1 p.1) (Dr.pos i.1.snd)})
          apply IsClosed.inter
          · exact isClosed_le continuous_const
              (((Dr.arc i.1).continuous.comp continuous_fst).dist continuous_const)
          · exact isClosed_le continuous_const
              (((Dr.arc i.1).continuous.comp continuous_fst).dist continuous_const)
        obtain ⟨c, hc, hc'⟩ := exists_pos_le_of_compact hKc.isCompact
          (f := fun p : unitInterval × unitInterval => dist (Dr.arc i.1 p.1) (Dr.arc i.2 p.2))
          (((Dr.arc i.1).continuous.comp continuous_fst).dist
            ((Dr.arc i.2).continuous.comp continuous_snd))
          (by
            rintro ⟨s, t⟩ ⟨h1, h2⟩
            apply dist_pos.2
            have hs0 : s ≠ 0 := by
              rintro rfl
              rw [(Dr.arc i.1).source, dist_self] at h1
              linarith
            have hs1 : s ≠ 1 := by
              rintro rfl
              rw [(Dr.arc i.1).target, dist_self] at h2
              linarith
            exact Dr.arc_disjoint i.1 i.2 he s t
              (lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hs0))
              (lt_of_le_of_ne unitInterval.le_one' hs1))
        exact ⟨c, hc, fun _ s t h1 h2 => hc' (s, t) ⟨h1, h2⟩⟩
      · exact ⟨1, one_pos, fun h' => absurd h' he⟩)
    (fun i c c' hc _ hle he s t h1 h2 => hle.trans (hc he s t h1 h2))
  exact ⟨μ, hμ, fun d f he s t h1 h2 => h (d, f) he s t h1 h2⟩

end Drawing

 

lemma rtg_both {P : Type*} {r : P → P → Prop} {A : Set P} {a b : P} (ha : a ∈ A)
    (h : Relation.ReflTransGen (fun x y => r x y ∧ y ∈ A) a b) :
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ A ∧ y ∈ A) a b := by
  have key : Relation.ReflTransGen (fun x y => r x y ∧ x ∈ A ∧ y ∈ A) a b ∧ b ∈ A := by
    induction h with
    | refl => exact ⟨Relation.ReflTransGen.refl, ha⟩
    | @tail c d _ hcd ih => exact ⟨ih.1.tail ⟨hcd.1, ih.2, hcd.2⟩, hcd.2⟩
  exact key.1

 

 
theorem isToroidal_of_drawing {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (Dr : TorusDrawing G) : G.IsToroidal := by
  classical
  obtain ⟨δV, hδV, hsep⟩ := drawing_vsep Dr
  obtain ⟨ν, hν, havoid⟩ := drawing_avoid Dr
  set R1 : ℝ := min δV ν / 8 with hR1
  have hR1pos : 0 < R1 := by positivity
  have hR1δ : R1 * 8 ≤ δV := by rw [hR1]; linarith [min_le_left δV ν]
  have hR1ν : R1 * 8 ≤ ν := by rw [hR1]; linarith [min_le_right δV ν]
  obtain ⟨μ, hμ, hesep⟩ := drawing_edge_sep Dr (R1 / 2) (by positivity)
  set m := min R1 μ with hm
  have hmpos : 0 < m := lt_min hR1pos hμ
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / m + 2)
  have hNr : (2 : ℝ) < N := by
    have : 0 ≤ 8 / m := by positivity
    linarith
  have hN2 : 2 ≤ N := by exact_mod_cast hNr.le
  haveI : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < N := by linarith
  have h8m : 8 / (N : ℝ) < m := by
    rw [div_lt_iff₀ hNpos]
    have : 8 / m * m = 8 := div_mul_cancel₀ _ hmpos.ne'
    nlinarith
  have h8R : 8 / (N : ℝ) < R1 := lt_of_lt_of_le h8m (min_le_left _ _)
  have h8μ : 8 / (N : ℝ) < μ := lt_of_lt_of_le h8m (min_le_right _ _)
  have hinv : 0 < 1 / (N : ℝ) := by positivity
  have e2 : 2 / (N : ℝ) = 2 * (1 / N) := by ring
  have e4 : 4 / (N : ℝ) = 4 * (1 / N) := by ring
  have e8 : 8 / (N : ℝ) = 8 * (1 / N) := by ring
  
  let cpt : V → GPt N := fun u => rnd N (Dr.pos u)
  let S : V → Set (GPt N) := fun u => {p | dist (gpt p) (gpt (cpt u)) ≤ R1 + 1 / N}
  have hcpt : ∀ u, dist (gpt (cpt u)) (Dr.pos u) < 1 / N := by
    intro u; rw [dist_comm]; exact dist_rnd (Dr.pos u)
  have hcptS : ∀ u, cpt u ∈ S u := by
    intro u; show dist _ _ ≤ _; rw [dist_self]; positivity
  have hSdist : ∀ u p, p ∈ S u → dist (gpt p) (Dr.pos u) < R1 + 2 / N := by
    intro u p hp
    have := hcpt u
    have hp' : dist (gpt p) (gpt (cpt u)) ≤ R1 + 1 / N := hp
    calc dist (gpt p) (Dr.pos u) ≤ dist (gpt p) (gpt (cpt u)) + dist (gpt (cpt u)) (Dr.pos u) :=
          dist_triangle _ _ _
      _ < R1 + 2 / N := by rw [e2]; linarith
  have hSmem : ∀ u p, dist (gpt p) (Dr.pos u) ≤ R1 → p ∈ S u := by
    intro u p hp
    have := hcpt u
    show dist _ _ ≤ _
    calc dist (gpt p) (gpt (cpt u)) ≤ dist (gpt p) (Dr.pos u) + dist (Dr.pos u) (gpt (cpt u)) :=
          dist_triangle _ _ _
      _ ≤ R1 + 1 / N := by rw [dist_comm (Dr.pos u)]; linarith
  have hSconn : ∀ u p, p ∈ S u →
      Relation.ReflTransGen (fun a b => gstep N a b ∧ a ∈ S u ∧ b ∈ S u) (cpt u) p := by
    intro u p hp
    have hw := mono_walk p (cpt u)
    have hw' : Relation.ReflTransGen (fun a b => gstep N a b ∧ b ∈ S u) p (cpt u) := by
      refine rtg_mono hw ?_
      rintro a b ⟨hab, hb⟩
      exact ⟨hab, hb.trans hp⟩
    exact rtg_symm (fun x y ⟨hxy, hx, hy⟩ => ⟨gstep_symm N hxy, hy, hx⟩) (rtg_both hp hw')
  have hSdisj : ∀ u v p, u ≠ v → p ∈ S u → p ∉ S v := by
    intro u v p huv hu hv
    have h1 := hSdist u p hu
    have h2 := hSdist v p hv
    have h3 := hsep u v huv
    have : dist (Dr.pos u) (Dr.pos v) ≤ dist (gpt p) (Dr.pos u) + dist (gpt p) (Dr.pos v) :=
      dist_triangle_left _ _ _
    rw [e2] at h1 h2
    rw [e8] at h8R
    linarith
  
  let W : G.Dart → GPt N → Prop := fun d q => ∃ t, dist (gpt q) (Dr.arc d t) < 4 / N
  have hcross : ∀ d : G.Dart, ∃ Mid : Set (GPt N),
      (∀ x ∈ Mid, W d x ∧ x ∉ S d.fst ∧ x ∉ S d.snd) ∧
      (∀ x ∈ Mid, Relation.ReflTransGen (fun a b => gstep N a b ∧ (b ∈ S d.fst ∨ b ∈ Mid))
        (cpt d.fst) x) ∧
      ∃ x y, (x ∈ S d.fst ∨ x ∈ Mid) ∧ y ∈ S d.snd ∧ gstep N x y := by
    intro d
    exact exists_cross (gstep N) (W d) (S d.fst) (S d.snd)
      (fun p hp => hSdisj _ _ p d.adj.ne hp) (hcptS d.fst) (hcptS d.snd)
      (path_walk (Dr.arc d))
  choose Mid hMidW hMidconn hMidcross using hcross
  
  have hMidfar : ∀ d x, x ∈ Mid d → ∃ t, dist (gpt x) (Dr.arc d t) < 4 / N ∧
      R1 / 2 ≤ dist (Dr.arc d t) (Dr.pos d.fst) ∧ R1 / 2 ≤ dist (Dr.arc d t) (Dr.pos d.snd) := by
    intro d x hx
    obtain ⟨⟨t, ht⟩, hx1, hx2⟩ := hMidW d x hx
    have g1 : R1 < dist (gpt x) (Dr.pos d.fst) := by
      by_contra hc; exact hx1 (hSmem _ _ (not_lt.1 hc))
    have g2 : R1 < dist (gpt x) (Dr.pos d.snd) := by
      by_contra hc; exact hx2 (hSmem _ _ (not_lt.1 hc))
    have t1 : dist (gpt x) (Dr.pos d.fst) ≤ dist (gpt x) (Dr.arc d t) + dist (Dr.arc d t) (Dr.pos d.fst) :=
      dist_triangle _ _ _
    have t2 : dist (gpt x) (Dr.pos d.snd) ≤ dist (gpt x) (Dr.arc d t) + dist (Dr.arc d t) (Dr.pos d.snd) :=
      dist_triangle _ _ _
    rw [e4] at ht
    rw [e8] at h8R
    exact ⟨t, by rw [e4]; exact ht, by linarith, by linarith⟩
  have hMidS : ∀ d x w, x ∈ Mid d → w ≠ d.fst → w ≠ d.snd → x ∉ S w := by
    intro d x w hx hw1 hw2 hxw
    obtain ⟨⟨t, ht⟩, -, -⟩ := hMidW d x hx
    have h1 := hSdist w x hxw
    have h2 := havoid d w hw1 hw2 t
    have : dist (Dr.arc d t) (Dr.pos w) ≤ dist (gpt x) (Dr.arc d t) + dist (gpt x) (Dr.pos w) :=
      dist_triangle_left _ _ _
    rw [e4] at ht
    rw [e2] at h1
    rw [e8] at h8R
    linarith
  have hMidMid : ∀ d f x, d.edge ≠ f.edge → x ∈ Mid d → x ∉ Mid f := by
    intro d f x hdf hxd hxf
    obtain ⟨t, ht, ht1, ht2⟩ := hMidfar d x hxd
    obtain ⟨⟨s, hs⟩, -, -⟩ := hMidW f x hxf
    have h1 := hesep d f hdf t s ht1 ht2
    have : dist (Dr.arc d t) (Dr.arc f s) ≤ dist (gpt x) (Dr.arc d t) + dist (gpt x) (Dr.arc f s) :=
      dist_triangle_left _ _ _
    rw [e4] at ht hs
    rw [e8] at h8μ
    linarith
  
  let idx : V → ℕ := fun v => (Fintype.equivFin V v : ℕ)
  have hidx : Injective idx := fun a b h => (Fintype.equivFin V).injective (Fin.ext h)
  let chosen : G.Dart → Prop := fun d => idx d.fst < idx d.snd
  have hchosen_edge : ∀ d f, chosen d → chosen f → d ≠ f → d.edge ≠ f.edge := by
    intro d f hd hf hdf he
    rcases (SimpleGraph.dart_edge_eq_iff d f).1 he with h | h
    · exact hdf h
    · have h1 : d.fst = f.snd := by rw [h]; rfl
      have h2 : d.snd = f.fst := by rw [h]; rfl
      have hd' : idx d.fst < idx d.snd := hd
      have hf' : idx f.fst < idx f.snd := hf
      rw [h1, h2] at hd'
      omega
  
  let Seed : V → Set (GPt N) := fun u => S u ∪ {p | ∃ d, chosen d ∧ d.fst = u ∧ p ∈ Mid d}
  have hSeed_disj : ∀ u v p, u ≠ v → p ∈ Seed u → p ∉ Seed v := by
    have hSMid : ∀ u p d, p ∈ S u → d.fst ≠ u → p ∉ Mid d := by
      intro u p d hp hdu hpd
      by_cases hus : u = d.snd
      · subst hus
        exact (hMidW d p hpd).2.2 hp
      · exact hMidS d p u hpd (Ne.symm hdu) hus hp
    rintro u v p huv (hu | ⟨d, hd, hdu, hpd⟩) (hv | ⟨f, hf, hfv, hpf⟩)
    · exact hSdisj u v p huv hu hv
    · exact hSMid u p f hu (by rw [hfv]; exact Ne.symm huv) hpf
    · exact hSMid v p d hv (by rw [hdu]; exact huv) hpd
    · have hdf : d ≠ f := by rintro rfl; exact huv (hdu.symm.trans hfv)
      exact hMidMid d f p (hchosen_edge d f hd hf hdf) hpd hpf
  have hSeed_conn : ∀ u p, p ∈ Seed u →
      Relation.ReflTransGen (fun a b => gstep N a b ∧ a ∈ Seed u ∧ b ∈ Seed u) (cpt u) p := by
    intro u p hp
    rcases hp with hp | ⟨d, hdc, hdu, hpd⟩
    · refine rtg_mono (hSconn u p hp) ?_
      rintro a b ⟨hab, ha, hb⟩
      exact ⟨hab, Or.inl ha, Or.inl hb⟩
    · subst hdu
      have h1 := rtg_both (A := S d.fst ∪ Mid d) (Or.inl (hcptS d.fst)) (hMidconn d p hpd)
      refine rtg_mono h1 ?_
      rintro a b ⟨hab, ha, hb⟩
      refine ⟨hab, ?_, ?_⟩
      · rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr ⟨d, hdc, rfl, ha⟩
      · rcases hb with hb | hb
        · exact Or.inl hb
        · exact Or.inr ⟨d, hdc, rfl, hb⟩
  
  let seed : GPt N → Option V := fun p => if h : ∃ u, p ∈ Seed u then some h.choose else none
  have hseed_iff : ∀ p u, seed p = some u ↔ p ∈ Seed u := by
    intro p u
    constructor
    · intro hp
      by_cases h : ∃ u, p ∈ Seed u
      · have e : seed p = some h.choose := dif_pos h
        rw [e, Option.some_inj] at hp
        rw [← hp]
        exact h.choose_spec
      · have e : seed p = none := dif_neg h
        rw [e] at hp
        exact absurd hp (by simp)
    · intro hp
      have h : ∃ u, p ∈ Seed u := ⟨u, hp⟩
      have e : seed p = some h.choose := dif_pos h
      rw [e]
      by_contra hne
      have hne' : h.choose ≠ u := fun e' => hne (by rw [e'])
      exact hSeed_disj _ _ p hne' h.choose_spec hp
  obtain ⟨u0, v0, huv0⟩ := exists_pair_ne V
  have hp0 : (seed (cpt u0)).isSome := by
    rw [(hseed_iff _ u0).2 (Or.inl (hcptS u0))]; rfl
  obtain ⟨part, hpart, hpconn⟩ := exists_part_of_seed (gstep N) (fun a b h => gstep_symm N h)
    (gstep_reach N) seed (cpt u0) hp0 (by
      intro u p q hp hq
      have h1 := hSeed_conn u p ((hseed_iff p u).1 hp)
      have h2 := hSeed_conn u q ((hseed_iff q u).1 hq)
      have hsym : ∀ x y, (fun a b => gstep N a b ∧ a ∈ Seed u ∧ b ∈ Seed u) x y →
          (fun a b => gstep N a b ∧ a ∈ Seed u ∧ b ∈ Seed u) y x :=
        fun x y ⟨hxy, hx, hy⟩ => ⟨gstep_symm N hxy, hy, hx⟩
      refine rtg_mono ((rtg_symm hsym h1).trans h2) ?_
      rintro a b ⟨hab, ha, hb⟩
      exact ⟨hab, (hseed_iff a u).2 ha, (hseed_iff b u).2 hb⟩)
  have hpartSeed : ∀ u p, p ∈ Seed u → part p = u :=
    fun u p hp => hpart p u ((hseed_iff p u).2 hp)
  let Mo : GridModel G N :=
    { part := part
      surj := fun u => ⟨cpt u, hpartSeed u _ (Or.inl (hcptS u))⟩
      conn := hpconn
      adj := by
        intro u v huv
        let d : G.Dart := ⟨(u, v), huv⟩
        by_cases hd : chosen d
        · obtain ⟨x, y, hx, hy, ⟨k, hk⟩⟩ := hMidcross d
          refine ⟨x, k, ?_, ?_⟩
          · apply hpartSeed u x
            rcases hx with hx | hx
            · exact Or.inl hx
            · exact Or.inr ⟨d, hd, rfl, hx⟩
          · rw [← hk]; exact hpartSeed v y (Or.inl hy)
        · have hds : chosen d.symm := by
            have hne : idx u ≠ idx v := fun h => (G.ne_of_adj huv) (hidx h)
            have hnd : ¬ idx u < idx v := hd
            show idx v < idx u
            omega
          obtain ⟨x, y, hx, hy, ⟨k, hk⟩⟩ := hMidcross d.symm
          refine ⟨y, k + 2, hpartSeed u y (Or.inl hy), ?_⟩
          have hyx : y + dir N (k + 2) = x := by rw [hk, dir_add_two]; abel
          rw [hyx]
          apply hpartSeed v x
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr ⟨d.symm, hds, rfl, hx⟩ }
  exact isToroidal_of_gridModel hN2 ⟨u0, v0, huv0⟩ Mo

end GNW.Bridge
end Source_EmbeddingBridgeModel

section Source_PlanarTYFinal
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} {P : PGraph V}

namespace TYSet

variable (X : P.TYSet)

 

lemma fin_arc_sub {m : ℕ} (hm : X.IsCut m) (him : X.i < m) {z : V}
    (hz : z ∈ X.arc (X.nxt m) m) : z ∈ X.S := by
  obtain ⟨t, h1, h2, rfl⟩ := X.mem_arc.1 hz
  have := (X.nxt_cut hm him).2
  exact X.c_mem_S (by omega) (by have := hm.2.1; omega)

lemma fin_pathOf_mem (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    {z : V} (hz : z ∈ X.pathOf m) : z ∈ X.arc (X.nxt m) m ∨ z ∈ X.GComp (X.nxt m) m := by
  have hs := X.pathOf_spec hm him hg hJ
  have hW : z ∈ X.Wg (X.nxt m) m := hs.1.mem_verts hz
  have hU : z ∉ X.U (X.nxt m) m := fun h => hs.2.1 z h hz
  rcases X.mem_Wg.1 hW with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hU

lemma GComp_not_R {a m : ℕ} {z : V} (h : z ∈ X.GComp a m) : z ∉ X.R :=
  (Finset.mem_sdiff.1 (X.mem_GComp.1 h).1).2

 

 
noncomputable def L : List V := X.T ++ X.tile X.j

lemma mem_L {z : V} : z ∈ X.L ↔ z ∈ X.T ∨ z ∈ X.tile X.j := by
  unfold L; exact List.mem_append

lemma mem_L_toFinset {z : V} : z ∈ X.L.toFinset ↔ z ∈ X.T ∨ z ∈ X.tile X.j := by
  rw [List.mem_toFinset]; exact X.mem_L

lemma tile_not_T (hJ : X.GrpOK) {z : V} (hz : z ∈ X.tile X.j) : z ∉ X.T := by
  intro hT
  have hS := X.T_not_S hT
  rcases (X.tile_spec hJ X.cut_j).2.1 z hz with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
  · exact hS (X.c_mem_S hy.1 hy.2.1)
  · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with h | h
    · exact hS (X.fin_arc_sub hm' him' h)
    · exact X.GComp_not_R h (X.mem_R.2 (Or.inr hT))

theorem L_path (hJ : X.GrpOK) : P.IsPathFT X.L (X.c 0) (X.c X.i) :=
  P.tyf_isPathFT_append_edge X.hT (X.tile_spec hJ X.cut_j).1 (P.adj_symm (X.c_adj X.j))
    (fun _ hz hz' => X.tile_not_T hJ hz' hz)

theorem L_usesEdge (hJ : X.GrpOK) : UsesEdge X.L (X.c X.j) (X.c (X.j + 1)) := by
  have h := usesEdge_append_of_getLast_head X.hT.getLast? (X.tile_spec hJ X.cut_j).1.head?
  exact h.symm

 

 
def OnTile (m : ℕ) : Prop :=
  X.IsCut m ∧ X.i < m ∧ (X.grp m).Nonempty ∧ ∀ z ∈ X.pathOf m, z ∈ X.tile X.j

 
lemma onTile_of_cut (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty) :
    X.OnTile m := by
  refine ⟨hm, him, hg, ?_⟩
  rcases (X.tile_spec hJ X.cut_j).2.2 m hm.1 hm.2.1 with ⟨-, -, hh⟩ | ⟨m'', -, -, -, hg'', h1, h2, -⟩
  · exact hh him hg
  · exact absurd hm (X.not_cut_inside hg'' h1 h2)

 
lemma fin_inter (hJ : X.GrpOK) {m : ℕ} (hm : X.OnTile m) :
    X.L.toFinset ∩ X.Wg (X.nxt m) m = (X.pathOf m).toFinset ∪ X.U (X.nxt m) m := by
  obtain ⟨hcut, him, hg, hsub⟩ := hm
  have hs := X.pathOf_spec hcut him hg hJ
  have tspec := X.tile_spec hJ X.cut_j
  have hnm := X.nxt_lt (show 0 < m by omega)
  ext z
  rw [Finset.mem_inter, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
  constructor
  · rintro ⟨hzL, hzW⟩
    rcases X.mem_L.1 hzL with hzT | hzt
    · right
      rcases X.mem_Wg.1 hzW with h | h | h
      · exact absurd (X.fin_arc_sub hcut him h) (X.T_not_S hzT)
      · exact absurd (X.mem_R.2 (Or.inr hzT)) (X.GComp_not_R h)
      · exact h
    · left
      rcases tspec.2.1 z hzt with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
      · have hyS : X.c y ∈ X.S := X.c_mem_S hy.1 hy.2.1
        rcases X.mem_Wg.1 hzW with h | h | h
        · obtain ⟨t, ht1, ht2, ht⟩ := X.mem_arc.1 h
          have hty : t = y := (X.c_eq_iff (by have := hcut.2.1; omega) hy.2.1).1 ht
          subst hty
          rcases Nat.lt_or_ge (X.nxt m) t with h1 | h1
          · rcases Nat.lt_or_ge t m with h2 | h2
            · exact absurd hy (X.not_cut_inside hg h1 h2)
            · have : t = m := by omega
              subst this; exact hs.1.last_mem
          · have : t = X.nxt m := by omega
            rw [this]; exact hs.1.first_mem
        · exact absurd (X.mem_R.2 (Or.inl hyS)) (X.GComp_not_R h)
        · exact absurd hyS (X.T_not_S (X.U_sub_T h))
      · by_cases hmm : m' = m
        · subst hmm; exact hz'
        · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with hA | hG
          · rcases X.mem_Wg.1 hzW with hA2 | hG2 | hU2
            · obtain ⟨t, ht1, ht2, rfl⟩ := X.mem_arc.1 hA
              obtain ⟨s, hs1, hs2, hst⟩ := X.mem_arc.1 hA2
              have hm'j := hm'.2.1
              have hmj := hcut.2.1
              have hts : s = t := (X.c_eq_iff (by omega) (by omega)).1 hst
              subst hts
              rcases Nat.lt_or_gt_of_ne hmm with hlt | hgt
              · have := X.cut_le_nxt hm' hg hlt
                have : s = X.nxt m := by omega
                rw [this]; exact hs.1.first_mem
              · have := X.cut_le_nxt hcut hg' hgt
                have : s = m := by omega
                rw [this]; exact hs.1.last_mem
            · exact absurd (X.mem_R.2 (Or.inl (X.fin_arc_sub hm' him' hA))) (X.GComp_not_R hG2)
            · exact absurd (X.fin_arc_sub hm' him' hA) (X.T_not_S (X.U_sub_T hU2))
          · exfalso
            rcases X.mem_Wg.1 hzW with hA2 | hG2 | hU2
            · exact X.GComp_not_R hG (X.mem_R.2 (Or.inl (X.fin_arc_sub hcut him hA2)))
            · obtain ⟨-, h1, ⟨y0, hy0⟩, -, -⟩ := X.mem_GComp.1 hG
              obtain ⟨-, h1', -, h3', h4'⟩ := X.mem_GComp.1 hG2
              rcases Nat.lt_or_gt_of_ne hmm with hlt | hgt
              · have hle := X.cut_le_nxt hm' hg hlt
                apply h3'
                rw [Finset.eq_singleton_iff_unique_mem]
                have key : ∀ y ∈ X.SAtt z, y = X.nxt m := by
                  intro y hy
                  have a1 := Finset.mem_Icc.1 (h1 hy)
                  have a2 := Finset.mem_Icc.1 (h1' hy)
                  omega
                exact ⟨key y0 hy0 ▸ hy0, key⟩
              · have hle := X.cut_le_nxt hcut hg' hgt
                apply h4'
                rw [Finset.eq_singleton_iff_unique_mem]
                have key : ∀ y ∈ X.SAtt z, y = m := by
                  intro y hy
                  have a1 := Finset.mem_Icc.1 (h1 hy)
                  have a2 := Finset.mem_Icc.1 (h1' hy)
                  omega
                exact ⟨key y0 hy0 ▸ hy0, key⟩
            · exact X.GComp_not_R hG (X.mem_R.2 (Or.inr (X.U_sub_T hU2)))
  · rintro (hz | hz)
    · have hzW : z ∈ X.Wg (X.nxt m) m := hs.1.mem_verts hz
      exact ⟨X.mem_L.2 (Or.inr (hsub z hz)), hzW⟩
    · exact ⟨X.mem_L.2 (Or.inl (X.U_sub_T hz)), X.mem_Wg.2 (Or.inr (Or.inr hz))⟩

 
lemma fin_face_cases {w : V} (hw : w ∈ P.faceSeg X.u0 X.v0 X.i X.n) (hwR : w ∉ X.R) :
    ∃ t, X.j + 1 < t ∧ t < X.n ∧ w = X.c t := by
  obtain ⟨t, h1, h2, rfl⟩ := hw
  refine ⟨t, ?_, ?_, rfl⟩
  · by_contra h
    rcases Nat.lt_or_ge t (X.j + 1) with h3 | h3
    · exact hwR (X.mem_R.2 (Or.inl (X.c_mem_S h1 (by omega))))
    · have : t = X.j + 1 := by omega
      subst this
      exact hwR (X.mem_R.2 (Or.inr X.hT.last_mem))
  · by_contra h
    have : t = X.n := by omega
    subst this
    have h0 : X.c X.n ∈ X.T := by rw [X.c_n]; exact X.hT.first_mem
    exact hwR (X.mem_R.2 (Or.inr h0))

 

lemma fin_caseA (hJ : X.GrpOK) {m : ℕ} (hm : X.OnTile m) {u : V} (huW : u ∈ X.Wg (X.nxt m) m)
    (huL : u ∉ X.L.toFinset) :
    (P.att X.L.toFinset u).card ≤ 3 ∧
      ((∃ w ∈ P.comp X.L.toFinset u, w ∈ P.faceSeg X.u0 X.v0 X.i X.n) →
        (P.att X.L.toFinset u).card ≤ 2) := by
  have hm' := hm
  obtain ⟨hcut, him, hg, hsub⟩ := hm
  have hs := X.pathOf_spec hcut him hg hJ
  set a := X.nxt m with ha
  set Xb : Finset V := insert (X.c a) (insert (X.c m) (X.U a m)) with hXb
  have hXW : Xb ⊆ X.Wg a m := by
    intro z hz
    rw [hXb, Finset.mem_insert, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact X.mem_Wg.2 (Or.inl (X.c_mem_arc le_rfl (X.nxt_lt (by omega)).le))
    · exact X.mem_Wg.2 (Or.inl (X.c_mem_arc (X.nxt_lt (by omega)).le le_rfl))
    · exact X.mem_Wg.2 (Or.inr (Or.inr hz))
  have hbd : ∀ {x y : V}, P.adj x y → x ∈ (X.Jd a m).W → x ∉ Xb → (X.Jd a m).K x y :=
    fun hxy hx hxX => ⟨hxy, hx, X.Wg_closed hcut him hg hx hxX hxy⟩
  have hXL : Xb ⊆ X.L.toFinset := by
    intro z hz
    rw [hXb, Finset.mem_insert, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact X.mem_L_toFinset.2 (Or.inr (hsub _ hs.1.first_mem))
    · exact X.mem_L_toFinset.2 (Or.inr (hsub _ hs.1.last_mem))
    · exact X.mem_L_toFinset.2 (Or.inl (X.U_sub_T hz))
  obtain ⟨hc, hatt⟩ := P.comp_att_restrict (X.Jd a m) Xb hXW hbd hXL
    (u := u) (Finset.mem_sdiff.2 ⟨huW, huL⟩)
  have e : X.L.toFinset ∩ (X.Jd a m).W = (X.pathOf m).toFinset ∪ X.U a m := X.fin_inter hJ hm'
  rw [e] at hc hatt
  have huS' : u ∈ (X.J a m).verts \ ((X.pathOf m).toFinset ∪ X.U a m) := by
    refine Finset.mem_sdiff.2 ⟨huW, fun h => huL ?_⟩
    have : u ∈ X.L.toFinset ∩ X.Wg a m := by rw [X.fin_inter hJ hm']; exact h
    exact (Finset.mem_inter.1 this).1
  refine ⟨?_, ?_⟩
  · rw [hatt]; exact hs.2.2.1 u huS'
  · rintro ⟨w, hw, hwF⟩
    rw [hatt]
    apply hs.2.2.2 u huS'
    have hwJ : w ∈ (X.J a m).comp ((X.pathOf m).toFinset ∪ X.U a m) u := by
      rw [hc] at hw; exact hw
    refine ⟨w, hwJ, ?_⟩
    have hwW : w ∈ X.Wg a m := (Finset.mem_sdiff.1 ((X.J a m).comp_subset _ _ hwJ)).1
    have hwL : w ∉ X.L.toFinset := P.not_mem_of_mem_comp hw
    rcases X.mem_Wg.1 hwW with h | h | h
    · obtain ⟨t, h1, h2, rfl⟩ := X.mem_arc.1 h
      exact Or.inl ⟨t, h1, h2, rfl⟩
    · exfalso
      have hwR := X.GComp_not_R h
      obtain ⟨t, ht1, ht2, rfl⟩ := X.fin_face_cases hwF hwR
      obtain ⟨hwv, -, hne, -, -⟩ := X.mem_GComp.1 h
      exact X.far_not_mem hwv hne ht1 ht2 (P.mem_comp_self hwv)
    · exact absurd (X.mem_L_toFinset.2 (Or.inl (X.U_sub_T h))) hwL

lemma fin_caseB (hJ : X.GrpOK) {u : V} (huv : u ∈ P.verts) (huL : u ∉ X.L.toFinset)
    (hno : ∀ m, X.OnTile m → u ∉ X.Wg (X.nxt m) m) :
    (P.att X.L.toFinset u).card ≤ 3 ∧
      ((∃ w ∈ P.comp X.L.toFinset u, w ∈ P.faceSeg X.u0 X.v0 X.i X.n) →
        (P.att X.L.toFinset u).card ≤ 2) := by
  have tspec := X.tile_spec hJ X.cut_j
  have cov := tspec.2.2
  have huT : u ∉ X.T := fun h => huL (X.mem_L_toFinset.2 (Or.inl h))
  have hutile : u ∉ X.tile X.j := fun h => huL (X.mem_L_toFinset.2 (Or.inr h))
  have huS : u ∉ X.S := by
    intro hS
    obtain ⟨y, hy1, hy2, rfl⟩ := X.mem_S.1 hS
    rcases cov y hy1 hy2 with ⟨-, hin, -⟩ | ⟨m', hm', him', -, hg', h1, h2, hsub⟩
    · exact hutile hin
    · exact hno m' ⟨hm', him', hg', hsub⟩ (X.mem_Wg.2 (Or.inl (X.c_mem_arc h1.le h2.le)))
  have huR : u ∈ P.verts \ X.R :=
    Finset.mem_sdiff.2 ⟨huv, fun h => (X.mem_R.1 h).elim huS huT⟩
  
  have hSA : ∀ y ∈ X.SAtt u, X.IsCut y ∧ X.c y ∈ X.tile X.j ∧
      (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile X.j) := by
    intro y hy
    obtain ⟨hy1, hy2, -⟩ := X.mem_SAtt.1 hy
    rcases cov y hy1 hy2 with h | ⟨m', hm', him', -, hg', h1, h2, hsub⟩
    · exact h
    · exfalso
      have hcut' := (X.nxt_cut hm' him').1
      have hsubI := X.SAtt_sub_of_between hcut' hm' huR hy h1 h2
      apply hno m' ⟨hm', him', hg', hsub⟩
      refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, hsubI, ⟨y, hy⟩, ?_, ?_⟩)))
      · intro h; rw [h, Finset.mem_singleton] at hy; omega
      · intro h; rw [h, Finset.mem_singleton] at hy; omega
  
  have hlt : ∀ p ∈ X.SAtt u, ∀ q ∈ X.SAtt u, p < q → False := by
    intro p hp q hq hpq
    obtain ⟨hcq, -, hgrpq⟩ := hSA q hq
    have hpi := (X.mem_SAtt.1 hp).1
    have hpg : p ∈ X.grp q := X.mem_grp.2 ⟨hpi, hpq, u, huR, hp, hq⟩
    have hg : (X.grp q).Nonempty := ⟨p, hpg⟩
    have hiq : X.i < q := by omega
    have hsub := hgrpq hiq hg
    have hnp : X.nxt q ≤ p := X.nxt_le_of_mem_grp hpg
    have hnq := X.nxt_lt (show 0 < q by omega)
    have hcutn := (X.nxt_cut hcq hiq).1
    have hS : X.SAtt u ⊆ Finset.Icc (X.nxt q) q := by
      intro y hy
      rw [Finset.mem_Icc]
      constructor
      · by_contra h
        exact hcutn.2.2 u huR y hy q hq ⟨by omega, hnq⟩
      · by_contra h
        exact hcq.2.2 u huR p hp y hy ⟨hpq, by omega⟩
    apply hno q ⟨hcq, hiq, hg, hsub⟩
    refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, hS, ⟨q, hq⟩, ?_, ?_⟩)))
    · intro h; rw [h, Finset.mem_singleton] at hq; omega
    · intro h; rw [h, Finset.mem_singleton] at hp; omega
  have hcard1 : (X.SAtt u).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rcases lt_trichotomy p q with h | h | h
    · exact (hlt p hp q hq h).elim
    · exact h
    · exact (hlt q hq p hp h).elim
  
  have hattL : P.att X.R u ⊆ X.L.toFinset := by
    intro p hp
    rcases X.att_cases hp with ⟨y, hy, rfl⟩ | hpT
    · exact X.mem_L_toFinset.2 (Or.inr (hSA y hy).2.1)
    · exact X.mem_L_toFinset.2 (Or.inl (X.TAtt_mem_T hpT))
  have hdisj : ∀ z ∈ X.L.toFinset, z ∉ P.comp X.R u := by
    intro z hz hzc
    have hzR : z ∉ X.R := P.not_mem_of_mem_comp hzc
    rcases X.mem_L_toFinset.1 hz with hzT | hzt
    · exact hzR (X.mem_R.2 (Or.inr hzT))
    · rcases tspec.2.1 z hzt with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
      · exact hzR (X.mem_R.2 (Or.inl (X.c_mem_S hy.1 hy.2.1)))
      · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with h | h
        · exact hzR (X.mem_R.2 (Or.inl (X.fin_arc_sub hm' him' h)))
        · apply hno m' (X.onTile_of_cut hJ hm' him' hg')
          have hSAz := X.SAtt_eq_of_mem_comp hzc
          obtain ⟨-, h1, h2, h3, h4⟩ := X.mem_GComp.1 h
          rw [hSAz] at h1 h2 h3 h4
          exact X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, h1, h2, h3, h4⟩)))
  obtain ⟨hcompeq, hatteq⟩ := P.tyf_comp_att_eq_of_att_subset huR hattL hdisj
  
  have hsplit : P.att X.R u ⊆ (X.SAtt u).image X.c ∪ X.TAtt u := by
    intro p hp
    rcases X.att_cases hp with ⟨y, hy, rfl⟩ | hpT
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
    · exact Finset.mem_union_right _ hpT
  have hcard : (P.att X.R u).card ≤ (X.SAtt u).card + (X.TAtt u).card :=
    (Finset.card_le_card hsplit).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
  have hT1 : (X.TAtt u).card ≤ 3 := X.hT1 u huR
  rw [hatteq, hcompeq]
  refine ⟨?_, ?_⟩
  · rcases (X.SAtt u).eq_empty_or_nonempty with h | ⟨p, hp⟩
    · rw [h, Finset.card_empty] at hcard; omega
    · have hT2 : (X.TAtt u).card ≤ 2 := by
        apply X.hT2 u huR
        obtain ⟨-, -, hpatt⟩ := X.mem_SAtt.1 hp
        obtain ⟨-, w, hw, hwp⟩ := P.mem_att.1 hpatt
        exact ⟨w, hw, Or.inl ⟨X.c p, X.c_mem_S (X.mem_SAtt.1 hp).1 (X.mem_SAtt.1 hp).2.1, hwp⟩⟩
      omega
  · rintro ⟨w, hw, hwF⟩
    obtain ⟨t, ht1, ht2, rfl⟩ := X.fin_face_cases hwF (P.not_mem_of_mem_comp hw)
    have hempty : X.SAtt u = ∅ := by
      by_contra hne
      exact X.far_not_mem huR (Finset.nonempty_iff_ne_empty.2 hne) ht1 ht2 hw
    have hT2 : (X.TAtt u).card ≤ 2 := X.hT2 u huR ⟨X.c t, hw, Or.inr ⟨t, ht1, ht2, rfl⟩⟩
    rw [hempty, Finset.card_empty] at hcard
    omega

 
theorem fin_tutte_controls (hJ : X.GrpOK) :
    P.IsTutte X.L.toFinset ∧ P.Controls X.L.toFinset (P.faceSeg X.u0 X.v0 X.i X.n) := by
  have key : ∀ u ∈ P.verts \ X.L.toFinset, (P.att X.L.toFinset u).card ≤ 3 ∧
      ((∃ w ∈ P.comp X.L.toFinset u, w ∈ P.faceSeg X.u0 X.v0 X.i X.n) →
        (P.att X.L.toFinset u).card ≤ 2) := by
    intro u hu
    obtain ⟨huv, huL⟩ := Finset.mem_sdiff.1 hu
    by_cases h : ∃ m, X.OnTile m ∧ u ∈ X.Wg (X.nxt m) m
    · obtain ⟨m, hm, huW⟩ := h
      exact X.fin_caseA hJ hm huW huL
    · push_neg at h
      exact X.fin_caseB hJ huv huL h
  exact ⟨fun u hu => (key u hu).1, fun u hu hw => (key u hu).2 hw⟩

end TYSet

 

 
noncomputable def tyDelD (P : PGraph V) (Z : Finset V) : P.SubData where
  W := P.verts \ Z
  K := fun u v => P.adj u v ∧ u ∉ Z ∧ v ∉ Z
  K_symm := fun ⟨h, hu, hv⟩ => ⟨P.adj_symm h, hv, hu⟩
  K_adj := fun h => h.1
  K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨P.adj_mem h, hu⟩
  W_sub := Finset.sdiff_subset

lemma deleteVerts_eq_tyDelD (P : PGraph V) (Z : Finset V) :
    P.deleteVerts Z = P.restrict (P.tyDelD Z) := rfl


end PGraph

end GNW
end Source_PlanarTYFinal
