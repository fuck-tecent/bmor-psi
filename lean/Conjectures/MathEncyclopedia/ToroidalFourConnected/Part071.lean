import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part007
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part028
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part056
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part060
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part069
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscPeel
open Classical

namespace GNW

namespace PGraph

variable {V : Type*}

 
lemma peel_reachIn_of_forall {G : PGraph V} {A B : Set V} {u v : V} (h : G.ReachIn A u v)
    (hB : ∀ w, G.ReachIn A u w → w ∈ B) : G.ReachIn B u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    exact Relation.ReflTransGen.tail ih ⟨hbc.1, hB b hab, hB c (hab.tail hbc)⟩

 
lemma peel_reach_prefix {G : PGraph V} {l : List V} {x y z : V} (h : G.IsPathFT l x y)
    (hz : z ∈ l) {B : Set V} (hB : ∀ w ∈ l, w ∈ B) : G.ReachIn B x z := by
  obtain ⟨l₁, l₂, hl, h1, -⟩ := h.exists_split hz
  refine h1.reachIn fun w hw => hB w ?_
  rw [hl]
  simp only [List.mem_append, List.mem_cons] at hw ⊢
  tauto

end PGraph

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

lemma peel_mem_Lset {x : V} : x ∈ E.Lset ↔ x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ E.Q ∧
    ∃ i : Fin (m + 2), (i : ℕ) < m ∧ E.D.ReachOff {z | z ∈ E.Q} (E.D.t i) x := by
  unfold Lset; rw [Finset.mem_filter]

lemma peel_mem_W {x : V} : x ∈ E.W ↔ x = E.D.ω ∨ x ∈ E.Lset := by
  unfold W; exact Finset.mem_insert

lemma peel_Lset_verts {x : V} (hx : x ∈ E.Lset) : x ∈ E.D.Γ.verts := (E.peel_mem_Lset.1 hx).1

lemma peel_Lset_ne {x : V} (hx : x ∈ E.Lset) : x ≠ E.D.ω := (E.peel_mem_Lset.1 hx).2.1

lemma peel_Lset_not_Q {x : V} (hx : x ∈ E.Lset) : x ∉ E.Q := (E.peel_mem_Lset.1 hx).2.2.1

 
lemma peel_Lset_adj {x y : V} (hx : x ∈ E.Lset) (h : E.D.Γ.adj x y) (hyω : y ≠ E.D.ω)
    (hyQ : y ∉ E.Q) : y ∈ E.Lset := by
  obtain ⟨hxv, hxω, hxQ, i, hi, hr⟩ := E.peel_mem_Lset.1 hx
  exact E.peel_mem_Lset.2 ⟨E.D.Γ.adj_mem' h, hyω, hyQ, i, hi,
    Relation.ReflTransGen.tail hr ⟨h, ⟨hxv, hxω, hxQ⟩, ⟨E.D.Γ.adj_mem' h, hyω, hyQ⟩⟩⟩

lemma peel_t_mem_Lset (i : Fin (m + 2)) (hi : (i : ℕ) < m) : E.D.t i ∈ E.Lset :=
  (E.peel_mem_W.1 ((E.t_mem_W i).2 hi)).resolve_left (E.D.Γ.adj_ne (E.D.t_adj i)).symm

 
lemma peel_hcon : ∀ x ∈ E.W, x ≠ E.D.ω → ∃ i : Fin (m + 2), (i : ℕ) < m ∧
    E.D.Γ.ReachIn {z | z ∈ E.W ∧ z ≠ E.D.ω} (E.D.t i) x := by
  intro x hx hxω
  have hxL : x ∈ E.Lset := (E.peel_mem_W.1 hx).resolve_left hxω
  obtain ⟨-, -, -, i, hi, hr⟩ := E.peel_mem_Lset.1 hxL
  refine ⟨i, hi, PGraph.peel_reachIn_of_forall hr fun w hw => ?_⟩
  have hti : E.D.t i ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}} :=
    ⟨E.D.Γ.adj_mem' (E.D.t_adj i), (E.D.Γ.adj_ne (E.D.t_adj i)).symm, E.hQt i hi⟩
  have hwA := E.D.Γ.reachIn_mem_of_mem hw hti
  exact ⟨E.peel_mem_W.2 (Or.inr (E.peel_mem_Lset.2 ⟨hwA.1, hwA.2.1, hwA.2.2, i, hi, hw⟩)),
    hwA.2.1⟩

 
lemma peel_sel_Lset {π' : Pairing m} (P' : E.old.Linkage π') {x : V} (hx : x ∈ P'.sel) :
    x ∈ E.Lset := by
  have h1 : x ∈ E.W := P'.sel_verts hx
  have h2 : x ≠ E.D.ω := by
    rintro rfl
    exact P'.ω_not_mem_sel hx
  exact (E.peel_mem_W.1 h1).resolve_left h2

lemma peel_old_inducedIn : E.old.Γ.InducedIn E.D.Γ :=
  E.D.sub_inducedIn E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W

 
lemma peel_old_noFree : E.old.NoFree := by
  intro x hx hxω
  obtain ⟨i, hi, hr⟩ := E.peel_hcon x hx hxω
  refine ⟨⟨i, hi⟩, ?_⟩
  have ht : E.old.t ⟨i, hi⟩ = E.D.t i := congrArg E.D.t (Fin.ext rfl)
  rw [ht]
  have h2 := E.peel_old_inducedIn.reachIn_of hr (fun z hz => hz.1)
  refine E.old.Γ.reachIn_mono ?_ h2
  intro z hz
  exact ⟨hz.1, hz.2, fun h => h⟩

end ExtData

namespace PDisc

variable {V : Type*}

private lemma peel_extendLast_lt {m : ℕ} (P : Pairing m) (i : Fin m) :
    P.extendLast.π (Fin.castLE (by omega) i) = Fin.castLE (by omega) (P.π i) := by
  have hi : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m := i.isLt
  show (if h : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m then
      Fin.castLE (by omega) (P.π ⟨_, h⟩)
    else if ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) = m then
      (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
  simp only [hi, ↓reduceDIte]
  rfl

private lemma peel_extendLast_m {m : ℕ} (P : Pairing m) :
    P.extendLast.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
  show (if h : m < m then Fin.castLE (by omega) (P.π ⟨m, h⟩)
    else if m = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
  simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]

private lemma peel_extendLast_val {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    ((P.extendLast.π i : Fin (m + 2)) : ℕ) < m := by
  have e : i = Fin.castLE (by omega) (⟨i, hi⟩ : Fin m) := Fin.ext rfl
  rw [e, peel_extendLast_lt]
  simp

 
theorem peel {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree) (π' : Pairing m)
    (L0 : D.Linkage π'.extendLast) :
    ∃ (D' : PDisc V m) (L0' : D'.Linkage π'),
      D'.NoFree ∧ D'.ω = D.ω ∧ (∀ i : Fin m, D'.t i = D.t (Fin.castLE (by omega) i)) ∧
      D'.Γ.verts ⊆ D.Γ.verts ∧ (∀ u v, D'.Γ.adj u v → D.Γ.adj u v) ∧
      ∀ P' : D'.Linkage π', P'.IsTutte → P'.Ctrl ⟨m - 1, by omega⟩ →
        ∃ L : D.Linkage π'.extendLast, L.IsTutte ∧ L.Ctrl ⟨m, by omega⟩ ∧
          (∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i) ∧
          (∀ j : Fin m, (j : ℕ) + 1 < m → P'.Ctrl j →
            (∀ x ∈ D.seg (Fin.castLE (by omega) j), x ∉ P'.sel →
              ¬ D.ReachOff {z | z ∈ P'.sel} x (D.t ⟨m, by omega⟩)) →
            L.Ctrl (Fin.castLE (by omega) j)) := by
   
  have hW : D.Γ.IsPathFT (L0.path ⟨m, by omega⟩) (D.t ⟨m, by omega⟩) (D.t ⟨m + 1, by omega⟩) := by
    have h := L0.isPath ⟨m, by omega⟩
    rwa [peel_extendLast_m] at h
  have hmi : ∀ i : Fin (m + 2), (i : ℕ) < m →
      (⟨m, by omega⟩ : Fin (m + 2)) ≠ i ∧ (⟨m, by omega⟩ : Fin (m + 2)) ≠ π'.extendLast.π i := by
    intro i hi
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : m = (i : ℕ) := congrArg Fin.val h
      omega
    · have h1 : m = ((π'.extendLast.π i : Fin (m + 2)) : ℕ) := congrArg Fin.val h
      have h2 := peel_extendLast_val π' i hi
      omega
  have hWt : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ∉ L0.path ⟨m, by omega⟩ := fun i hi =>
    L0.not_mem_of_mem (hmi i hi).1 (hmi i hi).2 (L0.t_mem_path i)
  obtain ⟨Pd, E, hEΓ, hEω, hEt, hPd, hPdt, hroot, hside, -, hsegQ⟩ :=
    outerPath hm D hfree hW (L0.avoid _) hWt
   
  have hEv : ∀ x, x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts ∧ x ∉ Pd := by
    intro x; rw [hEΓ]; exact Finset.mem_sdiff
  have hEa : ∀ u v, E.D.Γ.adj u v ↔ D.Γ.adj u v ∧ u ∉ Pd ∧ v ∉ Pd := by
    intro u v; rw [hEΓ]
    show D.Γ.adj u v ∧ u ∈ D.Γ.verts \ Pd ∧ v ∈ D.Γ.verts \ Pd ↔ _
    constructor
    · rintro ⟨h, hu, hv⟩; exact ⟨h, (Finset.mem_sdiff.1 hu).2, (Finset.mem_sdiff.1 hv).2⟩
    · rintro ⟨h, hu, hv⟩
      exact ⟨h, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h, hu⟩, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' h, hv⟩⟩
  have hEind : E.D.Γ.InducedIn D.Γ := by
    refine ⟨fun x hx => ((hEv x).1 hx).1, fun u v => ?_⟩
    rw [hEa, hEv, hEv]
    constructor
    · rintro ⟨h, hu, hv⟩; exact ⟨h, ⟨D.Γ.adj_mem h, hu⟩, ⟨D.Γ.adj_mem' h, hv⟩⟩
    · rintro ⟨h, ⟨-, hu⟩, ⟨-, hv⟩⟩; exact ⟨h, hu, hv⟩
  have hQv : ∀ q ∈ E.Q, q ∈ D.Γ.verts ∧ q ≠ D.ω ∧ q ∉ Pd := by
    intro q hq
    have h := (hEv q).1 (E.hQ.mem_verts hq)
    exact ⟨h.1, fun h' => E.hQω (by rw [hEω, ← h']; exact hq), h.2⟩
  have hLv : ∀ x ∈ E.Lset, x ∈ D.Γ.verts ∧ x ∉ Pd := fun x hx =>
    (hEv x).1 (E.peel_Lset_verts hx)
  have hLadj : ∀ x ∈ E.Lset, ∀ y, D.Γ.adj x y → y ≠ D.ω → y ∉ E.Q → y ∉ Pd → y ∈ E.Lset := by
    intro x hx y hxy hyω hyQ hyP
    exact E.peel_Lset_adj hx ((hEa x y).2 ⟨hxy, (hLv x hx).2, hyP⟩) (by rw [hEω]; exact hyω) hyQ
   
  have hold : ∀ i : Fin m, ∀ x ∈ L0.path (Fin.castLE (by omega) i), x ∈ E.Lset := by
    intro i
    have hiim : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m := i.isLt
    have hA0 : ∀ y ∈ L0.path (Fin.castLE (by omega) i),
        y ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ L0.path ⟨m, by omega⟩}} := by
      intro y hy
      refine ⟨(L0.isPath _).mem_verts hy, fun h => L0.avoid _ (h ▸ hy), ?_⟩
      exact L0.not_mem_of_mem (hmi _ hiim).1 (hmi _ hiim).2 hy
    have hnQP : ∀ y ∈ L0.path (Fin.castLE (by omega) i), y ∉ E.Q ∧ y ∉ Pd := by
      intro y hy
      have hr : D.ReachOff {z | z ∈ L0.path ⟨m, by omega⟩} (D.t (Fin.castLE (by omega) i)) y :=
        PGraph.peel_reach_prefix (L0.isPath _) hy hA0
      have hyW : y ∉ L0.path ⟨m, by omega⟩ := (hA0 y hy).2.2
      refine ⟨fun hq => ?_, fun hp => ?_⟩
      · rcases hside y (Or.inl hq) with h | h
        · exact hyW h
        · exact h _ hiim hr
      · rcases hside y (Or.inr hp) with h | h
        · exact hyW h
        · exact h _ hiim hr
    intro x hx
    have hr : D.Γ.ReachIn {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}}
        (D.t (Fin.castLE (by omega) i)) x :=
      PGraph.peel_reach_prefix (L0.isPath _) hx fun y hy =>
        ⟨(hEv y).2 ⟨(L0.isPath _).mem_verts hy, (hnQP y hy).2⟩,
          by rw [hEω]; exact fun h => L0.avoid _ (h ▸ hy), (hnQP y hy).1⟩
    have hr' := hEind.reachIn_of hr (fun z hz => hz.1)
    rw [← hEt] at hr'
    exact E.peel_mem_Lset.2 ⟨(hEv x).2 ⟨(L0.isPath _).mem_verts hx, (hnQP x hx).2⟩,
      by rw [hEω]; exact fun h => L0.avoid _ (h ▸ hx), (hnQP x hx).1, _, hiim, hr'⟩
   
  have hOI : E.old.Γ.InducedIn E.D.Γ := E.peel_old_inducedIn
  have hOD : E.old.Γ.InducedIn D.Γ := hOI.trans hEind
  have hot : ∀ i : Fin m, E.old.t i = D.t (Fin.castLE (by omega) i) := by
    intro i; show E.D.t _ = _; rw [hEt]
  let L0' : E.old.Linkage π' :=
    { path := fun i => L0.path (Fin.castLE (by omega) i)
      isPath := fun i => by
        rw [hot, hot]
        have h := L0.isPath (Fin.castLE (by omega) i)
        rw [peel_extendLast_lt] at h
        exact hOD.isPathFT_of h fun z hz => E.peel_mem_W.2 (Or.inr (hold i z hz))
      symm := fun i => by
        have h := L0.symm (Fin.castLE (by omega) i)
        rw [peel_extendLast_lt] at h
        exact h
      avoid := fun i => by
        show E.D.ω ∉ _
        rw [hEω]; exact L0.avoid _
      disj := fun i j hji hjπ => by
        refine L0.disj (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) ?_ ?_
        · exact fun h => hji (Fin.castLE_injective _ h)
        · rw [peel_extendLast_lt]; exact fun h => hjπ (Fin.castLE_injective _ h) }
  refine ⟨E.old, L0', E.peel_old_noFree, hEω, hot, fun x hx => hOD.1 hx,
    fun u v h => hOD.adj h, ?_⟩
   
  intro P' hT hC
  obtain ⟨L, hLold, hLnew, hLT, hLC, -, -, -⟩ := E.extend P' hT hC none
    (fun k0 hk0 => by simp at hk0) False False (fun h => h.elim) (fun h => h.elim)
    (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
  let L' : D.Linkage π'.extendLast := L.transfer hEω (fun i => by rw [hEt]) hEind
  have hL'S : L'.S = L.S := Linkage.transfer_S L hEω _ hEind
   
  obtain ⟨rt, hrt⟩ : ∃ rt : V → V, ∀ y ∈ Pd, rt y ∈ E.Q ∧ ∀ y', D.ReachOff {z | z ∈ E.Q} y y' →
      y' ∈ Pd ∧ ∀ z, D.Γ.adj y' z → z ∈ Pd ∨ z = rt y := by
    refine ⟨fun y => if h : y ∈ Pd then Classical.choose (hroot y h) else y, fun y hy => ?_⟩
    dsimp only
    simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec (hroot y hy)
  have hhang : D.Γ.HangsOn (↑Pd : Set V) rt := by
    intro y hy
    obtain ⟨hq, hP⟩ := hrt y hy
    refine ⟨fun h => (hPd _ h).2.2 hq, fun y' hr z hz => (hP y' ?_).2 z hz⟩
    refine D.Γ.reachIn_mono ?_ hr
    intro w hw
    exact ⟨(hPd w hw).1, (hPd w hw).2.1, (hPd w hw).2.2⟩
  have hHv : ∀ x ∈ D.Γ.verts, x ∈ E.D.Γ.verts ↔ x ∉ (↑Pd : Set V) := fun x hx =>
    ⟨fun h => ((hEv x).1 h).2, fun h => (hEv x).2 ⟨hx, h⟩⟩
  have hSPd : ∀ s ∈ L.S, s ∉ (↑Pd : Set V) := fun s hs => ((hEv s).1 (L.S_verts hs)).2
  have hQsegE : ∀ q ∈ E.Q, q ∈ E.D.seg ⟨m, by omega⟩ := by
    intro q hq
    refine ⟨fun h => E.hQω (h ▸ hq), ?_⟩
    obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem (List.mem_reverse.2 hq)
    refine ⟨k + 2, ?_⟩
    rw [E.facial.1 k (by simpa using hk), List.getD_eq_getElem _ _ hk]
    exact hkq
  refine ⟨L', ?_, ?_, fun i => hLold i, ?_⟩
  · show D.Γ.IsTutte L'.S
    rw [hL'S]
    exact hhang.isTutte hEind hHv hSPd hLT
  · show D.Γ.Controls L'.S (D.seg ⟨m, by omega⟩)
    rw [hL'S]
    refine hhang.controls hEind hHv hSPd hLC ?_ ?_
    · intro y hy hyP
      rcases hsegQ y hy with h | h
      · exact Or.inl (hQsegE y h)
      · exact absurd h hyP
    · intro y _ hyP
      exact Or.inl (hQsegE _ (hrt y hyP).1)
   
  intro j hj hCj hsep
  show D.Γ.Controls L'.S (D.seg (Fin.castLE (by omega) j))
  rw [hL'S, PGraph.controls_iff]
  intro x hxseg hxS
  have hselL : ∀ p ∈ P'.sel, p ∈ E.Lset := fun p hp => E.peel_sel_Lset P' hp
  have hselS : ∀ p ∈ P'.sel, p ∈ L.S := by
    intro p hp
    obtain ⟨i, hi⟩ := P'.mem_sel.1 hp
    exact L.mem_S.2 (Or.inr (L.mem_sel.2 ⟨Fin.castLE (by omega) i, by rw [hLold i]; exact hi⟩))
  have hSdesc : ∀ s ∈ L.S, s = D.ω ∨ s ∈ P'.sel ∨ s ∈ L.path ⟨m, by omega⟩ := by
    intro s hs
    rcases L.mem_S.1 hs with h | h
    · exact Or.inl (h.trans hEω)
    obtain ⟨i, hi⟩ := L.mem_sel.1 h
    by_cases him : (i : ℕ) < m
    · right; left
      have e : i = Fin.castLE (by omega) (⟨i, him⟩ : Fin m) := Fin.ext rfl
      rw [e, hLold] at hi
      exact P'.mem_sel.2 ⟨_, hi⟩
    · right; right
      by_cases him' : (i : ℕ) = m
      · have e : i = ⟨m, by omega⟩ := Fin.ext him'
        rw [e] at hi; exact hi
      · have e : i = ⟨m + 1, by omega⟩ := by
          apply Fin.ext; show (i : ℕ) = m + 1; have := i.isLt; omega
        rw [e] at hi
        have h2 := L.symm ⟨m, by omega⟩
        rw [peel_extendLast_m] at h2
        rw [h2] at hi
        exact List.mem_reverse.1 hi
  have hselQ : ∀ p ∈ P'.sel, p ∉ E.Q := fun p hp => E.peel_Lset_not_Q (hselL p hp)
  have htm : D.t ⟨m, by omega⟩ ∈ E.Q := by rw [← hEt]; exact E.hQ.first_mem
  have hQR : ∀ q ∈ E.Q, D.ReachOff {z | z ∈ P'.sel} q (D.t ⟨m, by omega⟩) := by
    intro q hq
    have h1 := hEind.isPathFT E.hQ
    rw [hEt] at h1
    exact D.Γ.reachIn_symm (PGraph.peel_reach_prefix h1 hq fun y hy =>
      ⟨(hQv y hy).1, (hQv y hy).2.1, fun h => hselQ y h hy⟩)
  have hA'tm : D.t ⟨m, by omega⟩ ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P'.sel}} :=
    ⟨(hQv _ htm).1, (hQv _ htm).2.1, fun h => hselQ _ h htm⟩
  have hRmem : ∀ y, D.ReachOff {z | z ∈ P'.sel} y (D.t ⟨m, by omega⟩) →
      y ∈ D.Γ.verts ∧ y ≠ D.ω ∧ y ∉ P'.sel := fun y hy =>
    D.Γ.reachIn_mem_of_mem (D.Γ.reachIn_symm hy) hA'tm
  have hRadj : ∀ y z, D.Γ.adj y z → z ≠ D.ω → z ∉ P'.sel →
      D.ReachOff {z | z ∈ P'.sel} y (D.t ⟨m, by omega⟩) →
      D.ReachOff {z | z ∈ P'.sel} z (D.t ⟨m, by omega⟩) := by
    intro y z hyz hzω hzs hy
    exact D.Γ.reachIn_trans (D.Γ.reachIn_of_adj (D.Γ.adj_symm hyz)
      (show z ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P'.sel}} from
        ⟨D.Γ.adj_mem' hyz, hzω, hzs⟩) (hRmem y hy)) hy
  have hxv : x ∈ D.Γ.verts := (Finset.mem_sdiff.1 hxS).1
  have hxnS : x ∉ L.S := (Finset.mem_sdiff.1 hxS).2
  have hxR : ¬ D.ReachOff {z | z ∈ P'.sel} x (D.t ⟨m, by omega⟩) :=
    hsep x hxseg (fun h => hxnS (hselS x h))
  have hωS : D.ω ∈ L.S := by rw [← hEω]; exact L.ω_mem_S
  have hCA : ∀ w ∈ D.Γ.comp L.S x, D.ReachOff {z | z ∈ P'.sel} x w := by
    intro w hw
    refine D.Γ.reachIn_mono ?_ (D.Γ.mem_comp.1 hw).2
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
    exact ⟨hz1, fun h => hz2 (h ▸ hωS), fun h => hz2 (hselS z h)⟩
  have hCR : ∀ w ∈ D.Γ.comp L.S x, ¬ D.ReachOff {z | z ∈ P'.sel} w (D.t ⟨m, by omega⟩) :=
    fun w hw h => hxR (D.Γ.reachIn_trans (hCA w hw) h)
  by_cases hxPd : x ∈ Pd
  · 
    rcases hhang.att_of_mem hSPd (show x ∈ (↑Pd : Set V) from hxPd) with h | h
    · exact (Finset.card_le_card h).trans (by simp)
    · exact absurd (hQR _ (hrt x hxPd).1) (hCR _ h)
   
  have hxL : x ∈ E.Lset := by
    obtain ⟨i, hi⟩ := hfree x hxv (fun h => hxnS (h ▸ hωS))
    have key : ∀ y, D.ReachOff ∅ (D.t i) y →
        D.ReachOff {z | z ∈ P'.sel} y (D.t ⟨m, by omega⟩) ∨ y ∈ E.Lset ∨ y ∈ Pd := by
      intro y hy
      unfold PDisc.ReachOff PGraph.ReachIn at hy
      induction hy with
      | refl =>
        by_cases him : (i : ℕ) < m
        · exact Or.inr (Or.inl (by rw [← hEt]; exact E.peel_t_mem_Lset i him))
        · left
          apply hQR
          have hi2 := i.isLt
          rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
          · have e' : i = ⟨m, by omega⟩ := Fin.ext e
            rw [e', ← hEt]; exact E.hQ.first_mem
          · have e' : i = ⟨m + 1, by omega⟩ := Fin.ext e
            rw [e', ← hEt]; exact E.hQ.last_mem
      | @tail b c _ hbc ih =>
        obtain ⟨hbcadj, -, hc⟩ := hbc
        have hcω : c ≠ D.ω := hc.2.1
        rcases ih with hb | hb | hb
        · by_cases hcs : c ∈ P'.sel
          · exact Or.inr (Or.inl (hselL c hcs))
          · exact Or.inl (hRadj b c hbcadj hcω hcs hb)
        · by_cases hcQ : c ∈ E.Q
          · exact Or.inl (hQR c hcQ)
          by_cases hcP : c ∈ Pd
          · exact Or.inr (Or.inr hcP)
          exact Or.inr (Or.inl (hLadj b hb c hbcadj hcω hcQ hcP))
        · by_cases hcP : c ∈ Pd
          · exact Or.inr (Or.inr hcP)
          rcases ((hrt b hb).2 b (D.Γ.reachIn_refl _ _)).2 c hbcadj with h | h
          · exact absurd h hcP
          · left; rw [h]; exact hQR _ (hrt b hb).1
    rcases key x hi with h | h | h
    · exact absurd h hxR
    · exact h
    · exact absurd h hxPd
   
  have hCL : ∀ w, D.Γ.ReachIn ↑(D.Γ.verts \ L.S) x w → w ∈ E.Lset := by
    intro w hr
    unfold PGraph.ReachIn at hr
    induction hr with
    | refl => exact hxL
    | @tail b c hb hbc ih =>
      have hcC : c ∈ D.Γ.comp L.S x :=
        D.Γ.mem_comp.2 ⟨hbc.2.2, Relation.ReflTransGen.tail hb hbc⟩
      obtain ⟨-, hcS⟩ := Finset.mem_sdiff.1 hbc.2.2
      have hcω : c ≠ D.ω := fun h => hcS (h ▸ hωS)
      have hcQ : c ∉ E.Q := fun h => hCR c hcC (hQR c h)
      have hcP : c ∉ Pd := by
        intro hcP
        rcases ((hrt c hcP).2 c (D.Γ.reachIn_refl _ _)).2 b (D.Γ.adj_symm hbc.1) with h | h
        · exact (hLv b ih).2 h
        · exact E.peel_Lset_not_Q ih (by rw [h]; exact (hrt c hcP).1)
      exact hLadj b ih c hbc.1 hcω hcQ hcP
  have hxW : x ∈ E.W := E.peel_mem_W.2 (Or.inr hxL)
  have hP'S : ∀ z, z ∈ P'.S ↔ z = E.D.ω ∨ z ∈ P'.sel := fun z => P'.mem_S
  have hxP'S : x ∉ P'.S := by
    intro h
    rcases (hP'S x).1 h with h | h
    · exact E.peel_Lset_ne hxL h
    · exact hxnS (hselS x h)
   
  have hatt : D.Γ.att L.S x ⊆ E.old.Γ.att P'.S x := by
    intro p hp
    obtain ⟨hpS, w, hwC, hwp⟩ := D.Γ.mem_att.1 hp
    have hwL : w ∈ E.Lset := hCL w (D.Γ.mem_comp.1 hwC).2
    have hwA : w ∈ D.Γ.verts ∧ w ≠ D.ω ∧ w ∉ P'.sel := by
      obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 (D.Γ.comp_subset _ _ hwC)
      exact ⟨hw1, fun h => hw2 (h ▸ hωS), fun h => hw2 (hselS w h)⟩
    have hpsel : p ∈ P'.sel := by
      rcases hSdesc p hpS with h | h | h
      · exfalso
        apply L'.ω_not_mem_att x
        rw [hL'S, ← h]; exact hp
      · exact h
      · by_contra hpn
        apply hCR w hwC
        have hpv : p ∈ E.D.Γ.verts := (L.isPath ⟨m, by omega⟩).mem_verts h
        have hpω : p ≠ D.ω := by rw [← hEω]; exact fun e => L.avoid _ (e ▸ h)
        have hRp : D.ReachOff {z | z ∈ P'.sel} p (D.t ⟨m, by omega⟩) := by
          by_cases hpQ : p ∈ E.Q
          · exact hQR p hpQ
          rcases hLnew p h with hq | hnL | ⟨-, w', hw', q, hq, hw'q⟩
          · exact absurd hq hpQ
          · exact absurd (hLadj w hwL p hwp hpω hpQ ((hEv p).1 hpv).2) hnL
          · have hr := hOD.reachIn (E.old.Γ.mem_comp.1 hw').2
            have hr' : D.ReachOff {z | z ∈ P'.sel} p w' := by
              refine D.Γ.reachIn_mono ?_ hr
              intro z hz
              obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
              exact ⟨hOD.1 hz1, fun e => hz2 ((hP'S z).2 (Or.inl (e.trans hEω.symm))),
                fun e => hz2 ((hP'S z).2 (Or.inr e))⟩
            have hw'A : w' ∈ D.Γ.verts ∧ w' ≠ D.ω ∧ w' ∉ P'.sel :=
              D.Γ.reachIn_mem_of_mem hr'
                (show p ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P'.sel}} from
                  ⟨((hEv p).1 hpv).1, hpω, hpn⟩)
            exact D.Γ.reachIn_trans hr'
              (hRadj q w' (D.Γ.adj_symm (hEind.adj hw'q)) hw'A.2.1 hw'A.2.2 (hQR q hq))
        exact hRadj p w (D.Γ.adj_symm hwp) hwA.2.1 hwA.2.2 hRp
    have hpL := hselL p hpsel
    refine E.old.Γ.mem_att.2 ⟨(hP'S p).2 (Or.inr hpsel), w, ?_, ?_⟩
    · have hCW : ∀ z ∈ D.Γ.comp L.S x, z ∈ E.old.Γ.verts \ P'.S := by
        intro z hz
        have hzL := hCL z (D.Γ.mem_comp.1 hz).2
        refine Finset.mem_sdiff.2 ⟨E.peel_mem_W.2 (Or.inr hzL), fun h => ?_⟩
        rcases (hP'S z).1 h with h | h
        · exact E.peel_Lset_ne hzL h
        · exact (D.Γ.not_mem_of_mem_comp hz) (hselS z h)
      refine E.old.Γ.mem_comp.2 ⟨hCW w hwC, ?_⟩
      have h1 := D.Γ.reachIn_comp (D.Γ.mem_comp.1 hwC).2
      have h2 := hOD.reachIn_of h1 (fun z hz => (Finset.mem_sdiff.1 (hCW z hz)).1)
      exact E.old.Γ.reachIn_mono (fun z hz => hCW z hz) h2
    · exact (hOI.2 w p).2 ⟨(hEa w p).2 ⟨hwp, (hLv w hwL).2, (hLv p hpL).2⟩,
        E.peel_mem_W.2 (Or.inr hwL), E.peel_mem_W.2 (Or.inr hpL)⟩
   
  have hxsegE : x ∈ E.D.seg (Fin.castLE (by omega) j) := by
    obtain ⟨hxω, hxf⟩ := hxseg
    have hjm : ((Fin.castLE (by omega) j : Fin (m + 2)) : ℕ) < m := j.isLt
    obtain ⟨w0, hw0⟩ := E.D.sub_deg E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon hxW
      (E.peel_Lset_ne hxL)
    have hxdeg : ∃ w, E.D.Γ.adj x w := ⟨w0, hw0.1⟩
    have hconn : E.D.Γ.ReachIn ↑E.D.Γ.verts (E.D.t (Fin.castLE (by omega) j)) x := by
      have h1 := E.D.Γ.reachIn_of_restrict _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W
        E.peel_hcon ((E.t_mem_W (Fin.castLE (by omega) j)).2 hjm))
      have h2 := E.D.Γ.reachIn_of_restrict _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W
        E.peel_hcon hxW)
      exact E.D.Γ.reachIn_mono (fun z hz => E.W_sub hz)
        (E.D.Γ.reachIn_trans h1 (E.D.Γ.reachIn_symm h2))
    refine ⟨by rw [hEω]; exact hxω, ?_⟩
    show E.D.Γ.OnFace (E.D.t (Fin.castLE (by omega) j)) E.D.ω x
    rw [hEΓ] at hconn hxdeg ⊢
    rw [hEt] at hconn ⊢
    rw [hEω]
    have h0 : D.Γ.adj (D.t (Fin.castLE (by omega) j)) D.ω := D.Γ.adj_symm (D.t_adj _)
    have hωP : D.ω ∉ Pd := fun h => (hPd _ h).2.1 rfl
    obtain ⟨u, hu⟩ := D.Γ.onFace_merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) h0 hxf
    exact D.Γ.merged_onFace _ h0
      ⟨h0, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h0, hPdt _⟩, Finset.mem_sdiff.2 ⟨D.ω_mem, hωP⟩⟩
      PGraph.Merged.base hu (Finset.mem_sdiff.2 ⟨hxv, hxPd⟩) hxdeg hconn
  have hxold : x ∈ E.old.seg j :=
    E.D.sub_seg_lt E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W
      E.peel_hcon hxW (Fin.castLE (by omega) j) hj hxsegE
  exact (Finset.card_le_card hatt).trans
    ((E.old.Γ.controls_iff.1 hCj) x hxold (Finset.mem_sdiff.2 ⟨hxW, hxP'S⟩))

end PDisc

end GNW
end Source_DiscPeel

section Source_DiscLemma1ThreeTwo
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

lemma val_finRotate_l3 {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

 
lemma l3_mod_two {x m : ℕ} (h : x < 2 * m) : (x % m = x ∧ x < m) ∨ (x % m = x - m ∧ m ≤ x) := by
  by_cases hx : x < m
  · exact Or.inl ⟨Nat.mod_eq_of_lt hx, hx⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma l3_tN_inj {m : ℕ} (D : PDisc V m) (hm : 0 < m) {i j : ℕ} (h : D.tN hm i = D.tN hm j) :
    i % m = j % m := by
  unfold tN at h
  exact congrArg Fin.val (D.t_inj h)

lemma l3_t_ne_ω {m : ℕ} (D : PDisc V m) (i : Fin m) : D.t i ≠ D.ω :=
  (D.Γ.adj_ne (D.t_adj i)).symm

 
noncomputable def l3Data {m : ℕ} (D : PDisc V m) (b₁ a₂ : V) : D.Γ.SubData where
  W := D.Γ.verts
  K u v := D.Γ.adj u v ∧ (u = D.ω → v = b₁ ∨ v = a₂) ∧ (v = D.ω → u = b₁ ∨ u = a₂)
  K_symm := fun h => ⟨D.Γ.adj_symm h.1, h.2.2, h.2.1⟩
  K_adj := fun h => h.1
  K_mem := fun h => D.Γ.adj_mem h.1
  W_sub := subset_rfl

lemma l3_adj {m : ℕ} (D : PDisc V m) {b₁ a₂ u v : V}
    (h : (D.Γ.restrict (D.l3Data b₁ a₂)).adj u v) :
    D.Γ.adj u v ∧ (u = D.ω → v = b₁ ∨ v = a₂) ∧ (v = D.ω → u = b₁ ∨ u = a₂) := h

 
lemma l3_path {m : ℕ} (D : PDisc V m) {b₁ a₂ : V} {l : List V} {x y : V}
    (h : D.Γ.IsPathFT l x y) (hω : D.ω ∉ l) :
    (D.Γ.restrict (D.l3Data b₁ a₂)).IsPathFT l x y := by
  refine ⟨(PGraph.restrict_isPath_iff _ _).2 ⟨h.1, fun z hz => h.mem_verts hz, fun a b hab => ?_⟩,
    h.2.1, h.2.2⟩
  have ha : a ∈ l := hab.subset (by simp)
  have hb : b ∈ l := hab.subset (by simp)
  exact ⟨h.1.adj_of_usesEdge (Or.inl hab), fun e => absurd (e ▸ ha) hω, fun e => absurd (e ▸ hb) hω⟩

 
lemma l3_reach {m : ℕ} (D : PDisc V m) {b₁ a₂ : V} {A : Set V} {x y : V}
    (h : D.Γ.ReachIn A x y) (hA : ∀ z ∈ A, z ≠ D.ω) :
    (D.Γ.restrict (D.l3Data b₁ a₂)).ReachIn ↑D.Γ.verts x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hadj, hb, hc⟩ := hbc
    exact Relation.ReflTransGen.tail ih
      ⟨⟨hadj, fun e => absurd e (hA _ hb), fun e => absurd e (hA _ hc)⟩,
        D.Γ.adj_mem hadj, D.Γ.adj_mem' hadj⟩

 
lemma l3_chain {m : ℕ} (D : PDisc V m) (hm : 0 < m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    ∀ d, d + 2 ≤ m → D.Γ.Merged (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)) (D.tN hm k) D.ω
      (D.tN hm (k + d)) D.ω := by
  intro d
  induction d with
  | zero => intro _; exact PGraph.Merged.base
  | succ d ih =>
    intro hd
    have h1 := PGraph.Merged.step (ih (by omega))
    rw [D.rot_tN] at h1
    have hne : ¬ (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)).K D.ω (D.tN hm (k + d + 1)) := by
      intro hK
      have hK' : D.Γ.adj D.ω (D.tN hm (k + d + 1)) ∧
          (D.ω = D.ω → D.tN hm (k + d + 1) = D.tN hm (k - 1) ∨ D.tN hm (k + d + 1) = D.tN hm k) ∧
          (D.tN hm (k + d + 1) = D.ω → D.ω = D.tN hm (k - 1) ∨ D.ω = D.tN hm k) := hK
      rcases hK'.2.1 rfl with e | e
      · have h2 := l3_tN_inj D hm e
        rw [Nat.mod_eq_of_lt (show k - 1 < m by omega)] at h2
        rcases l3_mod_two (x := k + d + 1) (m := m) (by omega) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rw [e1] at h2 <;> omega
      · have h2 := l3_tN_inj D hm e
        rw [Nat.mod_eq_of_lt hkm] at h2
        rcases l3_mod_two (x := k + d + 1) (m := m) (by omega) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rw [e1] at h2 <;> omega
    exact PGraph.Merged.cross h1 hne

 
lemma l3_last {m : ℕ} (D : PDisc V m) (hm : 0 < m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    D.Γ.Merged (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)) (D.tN hm k) D.ω D.ω (D.tN hm (k - 1)) := by
  have h1 := PGraph.Merged.step (l3_chain D hm hk1 hkm (m - 2) (by omega))
  rw [D.rot_tN, D.tN_eq_of_mod hm (show (k + (m - 2) + 1) % m = (k - 1) % m by
    rw [show k + (m - 2) + 1 = (k - 1) + m by omega, Nat.add_mod_right])] at h1
  exact h1

 
lemma l3_seg {m : ℕ} (D : PDisc V m) (hm : 0 < m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (j : Fin m) (hj : (j : ℕ) ≠ k - 1) :
    D.Γ.Merged (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)) (D.tN hm k) D.ω (D.t j) D.ω := by
  have hj' := j.isLt
  rw [← D.tN_val hm j]
  by_cases hkj : k ≤ (j : ℕ)
  · have h := l3_chain D hm hk1 hkm ((j : ℕ) - k) (by omega)
    rwa [show k + ((j : ℕ) - k) = (j : ℕ) by omega] at h
  · have h := l3_chain D hm hk1 hkm ((j : ℕ) + m - k) (by omega)
    rwa [D.tN_eq_of_mod hm (show (k + ((j : ℕ) + m - k)) % m = (j : ℕ) % m by
      rw [show k + ((j : ℕ) + m - k) = (j : ℕ) + m by omega, Nat.add_mod_right])] at h

 

 
def l3Path (k : ℕ) (p q : List V) (i : ℕ) : List V :=
  if i < k then (if i = 0 then p else p.reverse) else (if i = k then q else q.reverse)

lemma mem_l3Path {k : ℕ} {p q : List V} {i : ℕ} {x : V} (h : x ∈ l3Path k p q i) :
    (i < k ∧ x ∈ p) ∨ (¬ i < k ∧ x ∈ q) := by
  unfold l3Path at h
  by_cases h1 : i < k
  · rw [if_pos h1] at h
    left
    refine ⟨h1, ?_⟩
    split_ifs at h
    · exact h
    · exact List.mem_reverse.1 h
  · rw [if_neg h1] at h
    right
    refine ⟨h1, ?_⟩
    split_ifs at h
    · exact h
    · exact List.mem_reverse.1 h

 
lemma l3_π_cases {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1) (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1)
    (i : Fin m) :
    ((i : ℕ) = 0 ∧ (π'.π i : ℕ) = k - 1) ∨ ((i : ℕ) = k - 1 ∧ (π'.π i : ℕ) = 0) ∨
      ((i : ℕ) = k ∧ (π'.π i : ℕ) = m - 1) ∨ ((i : ℕ) = m - 1 ∧ (π'.π i : ℕ) = k) := by
  have hm0 : 0 < m := by omega
  have hk1m : k - 1 < m := by omega
  have hm1 : m - 1 < m := by omega
  have e0 : π'.π ⟨0, hm0⟩ = ⟨k - 1, hk1m⟩ := Fin.ext h0
  have ek : π'.π ⟨k, hkm⟩ = ⟨m - 1, hm1⟩ := Fin.ext hk
  have hi := i.isLt
  rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = k - 1 ∨ (i : ℕ) = k ∨ (i : ℕ) = m - 1 by omega) with
    e | e | e | e
  · obtain rfl : i = ⟨0, hm0⟩ := Fin.ext e
    exact Or.inl ⟨rfl, h0⟩
  · obtain rfl : i = ⟨k - 1, hk1m⟩ := Fin.ext e
    have := π'.invol ⟨0, hm0⟩
    rw [e0] at this
    exact Or.inr (Or.inl ⟨rfl, congrArg Fin.val this⟩)
  · obtain rfl : i = ⟨k, hkm⟩ := Fin.ext e
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hk⟩))
  · obtain rfl : i = ⟨m - 1, hm1⟩ := Fin.ext e
    have := π'.invol ⟨k, hkm⟩
    rw [ek] at this
    exact Or.inr (Or.inr (Or.inr ⟨rfl, congrArg Fin.val this⟩))

 
noncomputable def l3Link {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (D : PDisc V m) (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1)
    (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1) (p q : List V)
    (hp : D.Γ.IsPathFT p (D.t ⟨0, by omega⟩) (D.t ⟨k - 1, by omega⟩))
    (hq : D.Γ.IsPathFT q (D.t ⟨k, hkm⟩) (D.t ⟨m - 1, by omega⟩))
    (hpω : D.ω ∉ p) (hqω : D.ω ∉ q) (hpq : List.Disjoint p q) : D.Linkage π' where
  path i := l3Path k p q i
  isPath i := by
    have hc := l3_π_cases hk1 hk2 hkm hmk π' h0 hk i
    have hi := i.isLt
    show D.Γ.IsPathFT (l3Path k p q i) (D.t i) (D.t (π'.π i))
    unfold l3Path
    by_cases h1 : (i : ℕ) < k
    · rw [if_pos h1]
      by_cases h2 : (i : ℕ) = 0
      · rw [if_pos h2]
        have e1 : D.t i = D.t ⟨0, by omega⟩ := congrArg D.t (Fin.ext h2)
        have e2 : D.t (π'.π i) = D.t ⟨k - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = k - 1 by omega))
        rw [e1, e2]
        exact hp
      · rw [if_neg h2]
        have e1 : D.t i = D.t ⟨k - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (i : ℕ) = k - 1 by omega))
        have e2 : D.t (π'.π i) = D.t ⟨0, by omega⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = 0 by omega))
        rw [e1, e2]
        exact hp.reverse
    · rw [if_neg h1]
      by_cases h2 : (i : ℕ) = k
      · rw [if_pos h2]
        have e1 : D.t i = D.t ⟨k, hkm⟩ := congrArg D.t (Fin.ext h2)
        have e2 : D.t (π'.π i) = D.t ⟨m - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = m - 1 by omega))
        rw [e1, e2]
        exact hq
      · rw [if_neg h2]
        have e1 : D.t i = D.t ⟨m - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (i : ℕ) = m - 1 by omega))
        have e2 : D.t (π'.π i) = D.t ⟨k, hkm⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = k by omega))
        rw [e1, e2]
        exact hq.reverse
  symm i := by
    have hc := l3_π_cases hk1 hk2 hkm hmk π' h0 hk i
    have hi := i.isLt
    have hpi := (π'.π i).isLt
    have hp1 : k = 1 → p = p.reverse := by
      intro e
      have e1 : D.t ⟨k - 1, by omega⟩ = D.t ⟨0, by omega⟩ :=
        congrArg D.t (Fin.ext (show k - 1 = 0 by omega))
      rw [e1] at hp
      rw [hp.eq_singleton, List.reverse_singleton]
    have hq1 : m - 1 = k → q = q.reverse := by
      intro e
      have e1 : D.t ⟨m - 1, by omega⟩ = D.t ⟨k, hkm⟩ :=
        congrArg D.t (Fin.ext (show m - 1 = k by omega))
      rw [e1] at hq
      rw [hq.eq_singleton, List.reverse_singleton]
    show l3Path k p q (π'.π i) = (l3Path k p q i).reverse
    unfold l3Path
    split_ifs <;> first
      | rfl
      | omega
      | exact hp1 (by omega)
      | exact hq1 (by omega)
      | simp only [List.reverse_reverse]
  avoid i := by
    show D.ω ∉ l3Path k p q i
    intro h
    rcases mem_l3Path h with ⟨-, h⟩ | ⟨-, h⟩
    · exact hpω h
    · exact hqω h
  disj i j hji hjπ := by
    have hci := l3_π_cases hk1 hk2 hkm hmk π' h0 hk i
    have hcj := l3_π_cases hk1 hk2 hkm hmk π' h0 hk j
    have hv1 : (j : ℕ) ≠ i := fun e => hji (Fin.ext e)
    have hv2 : (j : ℕ) ≠ π'.π i := fun e => hjπ (Fin.ext e)
    intro x hx1 hx2
    rcases mem_l3Path hx1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
      rcases mem_l3Path hx2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · omega
    · exact hpq b1 b2
    · exact hpq b2 b1
    · omega

lemma l3Link_S {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (D : PDisc V m) (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1)
    (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1) (p q : List V)
    (hp : D.Γ.IsPathFT p (D.t ⟨0, by omega⟩) (D.t ⟨k - 1, by omega⟩))
    (hq : D.Γ.IsPathFT q (D.t ⟨k, hkm⟩) (D.t ⟨m - 1, by omega⟩))
    (hpω : D.ω ∉ p) (hqω : D.ω ∉ q) (hpq : List.Disjoint p q) (x : V) :
    x ∈ (l3Link hk1 hk2 hkm hmk D π' h0 hk p q hp hq hpω hqω hpq).S ↔
      x = D.ω ∨ x ∈ p ∨ x ∈ q := by
  simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
    true_and, List.mem_toFinset]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · rcases mem_l3Path hi with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · refine Or.inr ⟨⟨0, by omega⟩, ?_⟩
      show x ∈ l3Path k p q 0
      unfold l3Path
      rw [if_pos (show (0 : ℕ) < k by omega), if_pos rfl]
      exact h
    · refine Or.inr ⟨⟨k, hkm⟩, ?_⟩
      show x ∈ l3Path k p q k
      unfold l3Path
      rw [if_neg (show ¬ k < k by omega), if_pos rfl]
      exact h

 

 

set_option maxHeartbeats 1000000 in
theorem l3_blocks {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (D : PDisc V m) (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1)
    (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1) (hfree : D.NoFree) (L : D.Linkage π') :
    ∃ P' : D.Linkage π', P'.IsTutte ∧ ∀ j : Fin m, (j : ℕ) ≠ k - 1 → P'.Ctrl j := by
  have hm : 0 < m := by omega
  have eb1 : D.tN hm (k - 1) = D.t ⟨k - 1, by omega⟩ := D.tN_of_lt hm (by omega)
  have ea2 : D.tN hm k = D.t ⟨k, hkm⟩ := D.tN_of_lt hm hkm
  have hseg := l3_seg D hm hk1 hkm
  have hlast := l3_last D hm hk1 hkm
  rw [eb1, ea2] at hseg hlast
  set b1 := D.t ⟨k - 1, by omega⟩ with hb1
  set a2 := D.t ⟨k, hkm⟩ with ha2
  set a1 := D.t ⟨0, hm⟩ with ha1
  set b2 := D.t ⟨m - 1, by omega⟩ with hb2
  set K := D.l3Data b1 a2 with hK
  set G' := D.Γ.restrict K with hG'
  have hωv : D.ω ∈ D.Γ.verts := D.ω_mem
  have htv : ∀ i, D.t i ∈ D.Γ.verts := fun i => D.Γ.adj_mem' (D.t_adj i)
  have hadj0 : D.Γ.adj a2 D.ω := D.Γ.adj_symm (D.t_adj _)
  have hKa2 : G'.adj a2 D.ω := ⟨hadj0, fun e => Or.inr e.symm, fun _ => Or.inr rfl⟩
  have hKb1 : G'.adj D.ω b1 := ⟨D.t_adj _, fun _ => Or.inl rfl, fun e => Or.inl e.symm⟩
  
  have e0 : π'.π ⟨0, hm⟩ = ⟨k - 1, by omega⟩ := Fin.ext h0
  have ek : π'.π ⟨k, hkm⟩ = ⟨m - 1, by omega⟩ := Fin.ext hk
  have hp0 : D.Γ.IsPathFT (L.path ⟨0, hm⟩) a1 b1 := by
    have := L.isPath ⟨0, hm⟩
    rw [e0] at this
    exact this
  have hpk : D.Γ.IsPathFT (L.path ⟨k, hkm⟩) a2 b2 := by
    have := L.isPath ⟨k, hkm⟩
    rw [ek] at this
    exact this
  have hdisj : List.Disjoint (L.path ⟨0, hm⟩) (L.path ⟨k, hkm⟩) := by
    apply L.disj
    · intro e
      exact absurd (congrArg Fin.val e) (show k ≠ 0 by omega)
    · intro e
      rw [e0] at e
      exact absurd (congrArg Fin.val e) (show k ≠ k - 1 by omega)
  have hp0' : G'.IsPathFT (L.path ⟨0, hm⟩) a1 b1 := l3_path D hp0 (L.avoid _)
  have hpk' : G'.IsPathFT (L.path ⟨k, hkm⟩) a2 b2 := l3_path D hpk (L.avoid _)
  
  have hR : ∀ x ∈ D.Γ.verts, G'.ReachIn ↑D.Γ.verts a2 x := by
    have r1 : G'.ReachIn ↑D.Γ.verts a2 D.ω := G'.reachIn_of_adj hKa2 (htv _) hωv
    have r2 : G'.ReachIn ↑D.Γ.verts a2 b1 :=
      G'.reachIn_trans r1 (G'.reachIn_of_adj hKb1 hωv (htv _))
    have r3 : G'.ReachIn ↑D.Γ.verts a2 a1 :=
      G'.reachIn_trans r2 (hp0'.reverse.reachIn
        (fun z hz => hp0.mem_verts (List.mem_reverse.1 hz)))
    have r4 : G'.ReachIn ↑D.Γ.verts a2 b2 := hpk'.reachIn (fun z hz => hpk.mem_verts hz)
    have rt : ∀ i : Fin m, G'.ReachIn ↑D.Γ.verts a2 (D.t i) := by
      intro i
      have hi := i.isLt
      rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = k - 1 ∨ (i : ℕ) = k ∨ (i : ℕ) = m - 1 by omega) with
        e | e | e | e
      · rw [show i = ⟨0, hm⟩ from Fin.ext e]; exact r3
      · rw [show i = ⟨k - 1, by omega⟩ from Fin.ext e]; exact r2
      · rw [show i = ⟨k, hkm⟩ from Fin.ext e]; exact G'.reachIn_refl _ _
      · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext e]; exact r4
    intro x hx
    by_cases hxω : x = D.ω
    · rw [hxω]; exact r1
    obtain ⟨i, hi⟩ := hfree x hx hxω
    exact G'.reachIn_trans (rt i) (l3_reach D hi (fun z hz => hz.2.1))
  have hdeg : ∀ x ∈ D.Γ.verts, ∃ w, K.K x w := by
    intro x hx
    by_cases hxa : x = a2
    · rw [hxa]; exact ⟨D.ω, hKa2⟩
    · obtain ⟨w, hw, -, -⟩ := PGraph.reachIn_last_adj (hR x hx) (Ne.symm hxa)
      exact ⟨w, K.K_symm hw⟩
  
  have hon : ∀ j : Fin m, (j : ℕ) ≠ k - 1 → ∀ x, D.Γ.OnFace (D.t j) D.ω x →
      G'.OnFace a2 D.ω x := by
    intro j hj x hx
    obtain ⟨u, hu⟩ := D.Γ.onFace_merged K (D.Γ.adj_symm (D.t_adj j)) hx
    have hu' := PGraph.merged_trans K (hseg j hj) hu
    have hxv : x ∈ D.Γ.verts := D.Γ.adj_mem' (D.Γ.merged_adj K hadj0 hu')
    exact D.Γ.merged_onFace K hadj0 hKa2 PGraph.Merged.base hu' hxv (hdeg x hxv) (hR x hxv)
  
  have hfr : finRotate m ⟨m - 1, by omega⟩ = ⟨0, hm⟩ := by
    apply Fin.ext
    rw [val_finRotate_l3]
    show (m - 1 + 1) % m = 0
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  have hx : G'.OnFace a2 D.ω a1 := by
    have h := D.t_succ_mem_seg ⟨m - 1, by omega⟩
    rw [hfr] at h
    exact hon ⟨m - 1, by omega⟩ (by show m - 1 ≠ k - 1; omega) _ h.2
  have hab : G'.DartOnFace a2 D.ω D.ω b1 :=
    D.Γ.merged_sameFace K hadj0 hKa2 hKb1 PGraph.Merged.base hlast
      (G'.reachIn_of_adj hKa2 (htv _) hωv)
  have hy : b2 ∈ G'.verts := htv _
  
  have hyf : G'.OnFace a2 D.ω b2 :=
    hon ⟨m - 1, by omega⟩ (by show m - 1 ≠ k - 1; omega) _ (D.t_mem_seg ⟨m - 1, by omega⟩).2
  have hxy : a1 ≠ b2 := fun e =>
    absurd (congrArg Fin.val (D.t_inj e)) (show (0 : ℕ) ≠ m - 1 by omega)
  have hpath : ∃ l, G'.IsPathFT l a1 b2 ∧ UsesEdge l D.ω b1 := by
    refine ⟨L.path ⟨0, hm⟩ ++ D.ω :: L.path ⟨k, hkm⟩, ?_, ?_⟩
    · have h1 := hp0'.concat (G'.adj_symm hKb1) (L.avoid _)
      have h2 := hpk'.cons (G'.adj_symm hKa2) (L.avoid _)
      have h3 := G'.isPathFT_append h1 h2 (by
        intro z hz1 hz2
        rcases List.mem_append.1 hz1 with hz1 | hz1
        · rcases List.mem_cons.1 hz2 with hz2 | hz2
          · exact hz2
          · exact (hdisj hz1 hz2).elim
        · exact List.mem_singleton.1 hz1)
      have e : (L.path ⟨0, hm⟩ ++ [D.ω]) ++ (D.ω :: L.path ⟨k, hkm⟩).tail =
          L.path ⟨0, hm⟩ ++ D.ω :: L.path ⟨k, hkm⟩ := by simp
      rw [e] at h3
      exact h3
    · exact (usesEdge_append_of_getLast_head hp0.getLast? rfl).symm
  obtain ⟨l, hl, hlu, hT, hC⟩ := G'.ozeki_I hKa2 hx hy hyf hxy hab hpath
  
  obtain ⟨l₁, l₂, rfl, -, -⟩ := hl.exists_split hlu.mem_left
  obtain ⟨p', y1, rfl⟩ : ∃ p' y1, l₁ = p' ++ [y1] := by
    cases h : l₁.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at h
      subst h
      exfalso
      have := hl.2.1
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
      exact l3_t_ne_ω D _ this.symm
    | some y1 =>
      obtain ⟨p', hp'⟩ := List.getLast?_eq_some_iff.1 h
      exact ⟨p', y1, hp'⟩
  obtain ⟨y2, q', rfl⟩ : ∃ y2 q', l₂ = y2 :: q' := by
    cases l₂ with
    | nil =>
      exfalso
      have := hl.2.2
      simp at this
      exact l3_t_ne_ω D _ this.symm
    | cons y2 q' => exact ⟨y2, q', rfl⟩
  have hy1 : y1 = b1 ∨ y1 = a2 := by
    have hu : UsesEdge (p' ++ [y1] ++ D.ω :: y2 :: q') y1 D.ω := Or.inl ⟨p', y2 :: q', by simp⟩
    exact (l3_adj D (hl.1.adj_of_usesEdge hu)).2.2 rfl
  have hy2 : y2 = b1 ∨ y2 = a2 := by
    have hu : UsesEdge (p' ++ [y1] ++ D.ω :: y2 :: q') D.ω y2 :=
      Or.inl ⟨p' ++ [y1], q', by simp⟩
    exact (l3_adj D (hl.1.adj_of_usesEdge hu)).2.1 rfl
  have hl' : G'.IsPathFT (p' ++ y1 :: (D.ω :: y2 :: q')) a1 b2 := by simpa using hl
  have hP : G'.IsPathFT (p' ++ [y1]) a1 y1 := hl'.split.1
  have hl'' : G'.IsPathFT ((p' ++ [y1] ++ [D.ω]) ++ y2 :: q') a1 b2 := by simpa using hl
  have hQ : G'.IsPathFT (y2 :: q') y2 b2 := hl''.split.2
  have hdj : List.Disjoint (p' ++ [y1]) (D.ω :: y2 :: q') := List.disjoint_of_nodup_append hl.1.nodup
  have hωp : D.ω ∉ p' ++ [y1] := fun h => hdj h (by simp)
  have hωq : D.ω ∉ y2 :: q' := (List.nodup_cons.1 (List.Nodup.of_append_right hl.1.nodup)).1
  have hpq : List.Disjoint (p' ++ [y1]) (y2 :: q') := by
    intro x h1 h2
    exact hdj h1 (List.mem_cons_of_mem _ h2)
  have hy12 : y1 ≠ y2 := fun e => hpq (show y1 ∈ p' ++ [y1] by simp) (by rw [e]; simp)
  rcases hy1 with hy1 | hy1 <;> rcases hy2 with hy2 | hy2
  · exact absurd (hy1.trans hy2.symm) hy12
  · 
    subst y1
    subst y2
    have hp : D.Γ.IsPathFT (p' ++ [b1]) (D.t ⟨0, hm⟩) (D.t ⟨k - 1, by omega⟩) := hP.of_restrict
    have hq : D.Γ.IsPathFT (a2 :: q') (D.t ⟨k, hkm⟩) (D.t ⟨m - 1, by omega⟩) := hQ.of_restrict
    obtain ⟨P', hP'S⟩ : ∃ P' : D.Linkage π',
        ∀ x, x ∈ P'.S ↔ x = D.ω ∨ x ∈ p' ++ [b1] ∨ x ∈ a2 :: q' :=
      ⟨_, l3Link_S hk1 hk2 hkm hmk D π' h0 hk _ _ hp hq hωp hωq hpq⟩
    have hS : P'.S = (p' ++ [b1] ++ D.ω :: a2 :: q').toFinset := by
      ext x
      rw [hP'S, List.mem_toFinset]
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hSv : P'.S ⊆ K.W := fun x hx => P'.S_verts hx
    have hbd : ∀ {a b : V}, D.Γ.adj a b → a ∈ K.W → a ∉ P'.S → K.K a b := by
      intro a b hab _ haS
      refine ⟨hab, fun e => absurd (show a ∈ P'.S by rw [e]; exact P'.ω_mem_S) haS, fun e => ?_⟩
      exfalso
      obtain ⟨i, hi⟩ := D.t_all a (by rw [← e]; exact D.Γ.adj_symm hab)
      exact haS (hi ▸ P'.t_mem_S i)
    have hatt : ∀ u ∈ D.Γ.verts \ P'.S, D.Γ.att P'.S u = G'.att P'.S u := by
      intro u hu
      have h := (D.Γ.comp_att_restrict K P'.S hSv hbd (Finset.Subset.refl _) hu).2
      rwa [Finset.inter_eq_left.2 hSv] at h
    refine ⟨P', ?_, ?_⟩
    · show D.Γ.IsTutte P'.S
      intro u hu
      rw [hatt u hu]
      rw [hS] at hu ⊢
      exact hT u hu
    · intro j hj
      show D.Γ.Controls P'.S (D.seg j)
      rw [PGraph.controls_iff]
      intro x hx hxS
      rw [hatt x hxS]
      rw [hS] at hxS ⊢
      exact (PGraph.controls_iff _).1 hC x (hon j hj x hx.2) hxS
  · 
    exfalso
    subst y1
    subst y2
    have ha1p : a1 ∈ p' ++ [a2] := hP.first_mem
    have hb2q : b2 ∈ b1 :: q' := hQ.last_mem
    by_cases hk1' : k = 1
    · have e : b1 = a1 := congrArg D.t (Fin.ext (show k - 1 = 0 by omega))
      exact hpq ha1p (by rw [← e]; simp)
    by_cases hmk' : m - 1 = k
    · have e : b2 = a2 := congrArg D.t (Fin.ext (show m - 1 = k by omega))
      exact hpq (show b2 ∈ p' ++ [a2] by rw [e]; simp) hb2q
    exact D.crossing (a := ⟨0, hm⟩) (b := ⟨k - 1, by omega⟩) (c := ⟨k, hkm⟩)
      (e := ⟨m - 1, by omega⟩) (Fin.lt_def.2 (show (0 : ℕ) < k - 1 by omega))
      (Fin.lt_def.2 (show k - 1 < k by omega)) (Fin.lt_def.2 (show k < m - 1 by omega))
      hP.of_restrict hQ.of_restrict hωp hωq hpq
  · exact absurd (hy1.trans hy2.symm) hy12

end PDisc

end GNW
end Source_DiscLemma1ThreeTwo

section Source_DiscBase2
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

 

 
abbrev b2off (G : PGraph V) (r : V) : Set V := {y | y ∈ G.verts ∧ y ≠ r}

lemma b2_fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

 
lemma b2_reach_avoid {G : PGraph V} {X : Finset V} {r : V} {A B : Set V}
    (hX : ∀ y ∈ X, ∀ c, G.adj y c → c ∈ X ∨ c = r)
    (hAB : ∀ y ∈ A, y ∉ X → y ∈ B) {a b : V} (h : G.ReachIn A a b) (ha : a ∉ X) (hb : b ∉ X) :
    G.ReachIn B a b := by
  have key : ∀ c, G.ReachIn A a c → (c ∉ X ∧ G.ReachIn B a c) ∨ (c ∈ X ∧ G.ReachIn B a r) := by
    intro c hc
    unfold PGraph.ReachIn at hc
    induction hc with
    | refl => exact Or.inl ⟨ha, G.reachIn_refl _ _⟩
    | @tail b' c' _ hbc ih =>
      rcases ih with ⟨hbX, hb'⟩ | ⟨hbX, hr⟩
      · by_cases hcX : c' ∈ X
        · rcases hX c' hcX b' (G.adj_symm hbc.1) with h' | h'
          · exact absurd h' hbX
          · subst h'; exact Or.inr ⟨hcX, hb'⟩
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hb'
            ⟨hbc.1, hAB _ hbc.2.1 hbX, hAB _ hbc.2.2 hcX⟩⟩
      · by_cases hcX : c' ∈ X
        · exact Or.inr ⟨hcX, hr⟩
        · rcases hX b' hbX c' hbc.1 with h' | h'
          · exact absurd h' hcX
          · subst h'; exact Or.inl ⟨hcX, hr⟩
  rcases key b h with ⟨-, h'⟩ | ⟨h', -⟩
  · exact h'
  · exact absurd h' hb

 
lemma b2_hang (G : PGraph V) (r s : V) :
    ∀ y ∈ G.verts.filter (fun x => x ≠ r ∧ ¬ G.ReachIn (b2off G r) s x), ∀ c, G.adj y c →
      c ∈ G.verts.filter (fun x => x ≠ r ∧ ¬ G.ReachIn (b2off G r) s x) ∨ c = r := by
  intro y hy c hyc
  by_cases hcr : c = r
  · exact Or.inr hcr
  · left
    obtain ⟨hyv, hyr, hys⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨G.adj_mem' hyc, hcr, fun hc => hys ?_⟩
    exact Relation.ReflTransGen.tail hc ⟨G.adj_symm hyc, ⟨G.adj_mem' hyc, hcr⟩, ⟨hyv, hyr⟩⟩

 
lemma b2_att_insert (G : PGraph V) {S : Finset V} {z u : V} (hz : ∀ y, G.adj z y → y ∈ S)
    (hu : u ≠ z) : G.att (insert z S) u = G.att S u := by
  refine (G.comp_att_eq_of_disjoint (Finset.subset_insert z S) ?_).2
  intro y hy hyc
  rcases Finset.mem_insert.1 hy with hyz | hyS
  · subst hyz
    obtain ⟨-, hr⟩ := G.mem_comp.1 hyc
    obtain ⟨w, hw, hwA, -⟩ := PGraph.reachIn_last_adj hr hu
    exact (Finset.mem_sdiff.1 hwA).2 (hz w (G.adj_symm hw))
  · exact G.not_mem_comp_of_mem hyS hyc

lemma b2_infix_three {a b x y z : V} (h : [a, b] <:+: [x, y, z]) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = z) := by
  obtain ⟨s, t, hst⟩ := h
  rcases s with _ | ⟨s0, _ | ⟨s1, s⟩⟩
  · simp at hst
    exact Or.inl ⟨hst.1, hst.2.1⟩
  · simp at hst
    exact Or.inr ⟨hst.2.1, hst.2.2.1⟩
  · have := congrArg List.length hst
    simp at this
    omega

 
lemma b2_tail_eq {G : PGraph V} {l₁ l₂ : List V} {x y z : V} (h : G.IsPathFT (l₁ ++ z :: l₂) x y)
    (hzx : z ≠ x) (hzy : z ≠ y) (hnb : ∀ a, G.adj z a → a = x ∨ a = y) : l₂ = [y] := by
  have h2 := h.split.2
  cases l₂ with
  | nil =>
    exfalso
    have := h2.2.2
    simp at this
    exact hzy this
  | cons b t =>
    have hzb : G.adj z b := (List.isChain_cons_cons.1 h2.1.isChain).1
    have hb : G.IsPathFT (b :: t) b y :=
      ⟨h2.1.subsegment (List.suffix_cons z (b :: t)).isInfix (by simp), rfl,
        by rw [← h2.2.2, List.getLast?_cons_cons]⟩
    rcases hnb b hzb with hbx | hby
    · exfalso
      subst hbx
      have hhead := h.2.1
      cases l₁ with
      | nil =>
        simp at hhead
        exact hzx hhead
      | cons c l₁' =>
        simp at hhead
        subst hhead
        have hnd : (c :: (l₁' ++ z :: c :: t)).Nodup := h.1.nodup
        exact (List.nodup_cons.1 hnd).1 (by simp)
    · subst hby
      exact hb.eq_singleton

 
lemma b2_eq_three {G : PGraph V} {l : List V} {x y z : V} (h : G.IsPathFT l x y) (hz : z ∈ l)
    (hzx : z ≠ x) (hzy : z ≠ y) (hnb : ∀ a, G.adj z a → a = x ∨ a = y) : l = [x, z, y] := by
  obtain ⟨l₁, l₂, rfl, -, -⟩ := h.exists_split hz
  have h2 := b2_tail_eq h hzx hzy hnb
  have hr : G.IsPathFT (l₂.reverse ++ z :: l₁.reverse) y x := by
    have := h.reverse
    simpa using this
  have h1 := b2_tail_eq hr hzy hzx (fun a ha => (hnb a ha).symm)
  have h1' : l₁ = [x] := by
    have := congrArg List.reverse h1
    simpa using this
  subst h2; subst h1'; rfl

lemma b2_usesEdge_mem {l : List V} {a b : V} (h : UsesEdge l a b) : a ∈ l ∧ b ∈ l := by
  rcases h with h | h
  · exact ⟨h.subset (by simp), h.subset (by simp)⟩
  · exact ⟨h.subset (by simp), h.subset (by simp)⟩

 

lemma b2_seg_verts {n : ℕ} (D : PDisc V n) {i : Fin n} {x : V} (hx : x ∈ D.seg i) :
    x ∈ D.Γ.verts := by
  obtain ⟨-, k, rfl⟩ := hx
  exact D.Γ.adj_mem (D.Γ.adj_faceSeq (D.Γ.adj_symm (D.t_adj i)) k)

 
lemma b2_seg_root {n : ℕ} (D : PDisc V n) (i : Fin n) {X : Finset V} {r : V}
    (hX : ∀ y ∈ X, ∀ c, D.Γ.adj y c → c ∈ X ∨ c = r) (htX : ∀ j, D.t j ∉ X) {u : V}
    (huX : u ∈ X) (hu : u ∈ D.seg i) : r ∈ D.seg i := by
  obtain ⟨-, k, hk⟩ := hu
  have hex : ∃ k, D.Γ.faceSeq (D.t i) D.ω k ∈ X := ⟨k, by rw [hk]; exact huX⟩
  have hk0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hk0
    exact htX i hk0
  obtain ⟨k1, hk1⟩ : ∃ k1, Nat.find hex = k1 + 1 := Nat.exists_eq_succ_of_ne_zero hpos
  have hprev : D.Γ.faceSeq (D.t i) D.ω k1 ∉ X := Nat.find_min hex (by omega)
  rw [hk1] at hk0
  have hadj := D.Γ.adj_faceSeq (D.Γ.adj_symm (D.t_adj i)) k1
  rcases hX _ hk0 _ (D.Γ.adj_symm hadj) with h | h
  · exact absurd h hprev
  · refine ⟨?_, k1, h⟩
    intro hrω
    rw [h, hrω] at hadj
    obtain ⟨j, hj⟩ := D.t_all _ hadj
    exact htX j (by rw [hj]; exact hk0)

 

 
noncomputable def b2Link (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (l : List V)
    (hl : D.Γ.IsPathFT l (D.t 1) (D.t 0)) (hω : D.ω ∉ l) : D.Linkage π where
  path i := if i = 0 then l.reverse else l
  isPath i := by
    have hπ1 : π.π 1 = 0 := by have := π.invol 0; rwa [hπ] at this
    rcases b2_fin2 i with rfl | rfl
    · rw [if_pos rfl, hπ]; exact hl.reverse
    · rw [if_neg (by decide), hπ1]; exact hl
  symm i := by
    have hπ1 : π.π 1 = 0 := by have := π.invol 0; rwa [hπ] at this
    rcases b2_fin2 i with rfl | rfl
    · rw [hπ, if_neg (by decide), if_pos rfl, List.reverse_reverse]
    · rw [hπ1, if_pos rfl, if_neg (by decide)]
  avoid i := by
    split_ifs
    · simpa using hω
    · exact hω
  disj i j h1 h2 := by
    exfalso
    have hπ1 : π.π 1 = 0 := by have := π.invol 0; rwa [hπ] at this
    rcases b2_fin2 i with rfl | rfl <;> rcases b2_fin2 j with rfl | rfl
    · exact h1 rfl
    · exact h2 hπ.symm
    · exact h2 hπ1.symm
    · exact h1 rfl

lemma b2Link_sel (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (l : List V)
    (hl : D.Γ.IsPathFT l (D.t 1) (D.t 0)) (hω : D.ω ∉ l) :
    (b2Link D hπ l hl hω).sel = l.toFinset := by
  ext x
  rw [Linkage.mem_sel]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.mem_toFinset]
    change x ∈ (if i = 0 then l.reverse else l) at hi
    split_ifs at hi
    · exact List.mem_reverse.1 hi
    · exact hi
  · intro hx
    refine ⟨1, ?_⟩
    change x ∈ (if (1 : Fin 2) = 0 then l.reverse else l)
    rw [if_neg (by decide)]
    exact List.mem_toFinset.1 hx

 
theorem b2_twoConn (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (h2 : D.Γ.TwoConnected)
    {u w : V} (hu : u ∈ D.seg 1) (hw : w ∈ D.seg 1) :
    ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ u ∈ L.sel ∧ w ∈ L.sel := by
  have htω : ∀ j, D.t j ≠ D.ω := fun j => (D.Γ.adj_ne (D.t_adj j)).symm
  have hadj : D.Γ.adj (D.t 1) D.ω := D.Γ.adj_symm (D.t_adj 1)
  obtain ⟨n, hC⟩ := D.Γ.twoConnected_faceCycle h2 hadj
  have hn3 := hC.three_le
  have hc1 : D.Γ.faceSeq (D.t 1) D.ω 1 = D.ω := rfl
  have hc2 : D.Γ.faceSeq (D.t 1) D.ω 2 = D.t 0 := by
    show D.Γ.rot D.ω (D.t 1) = D.t 0
    rw [D.t_rot]
    congr 1
  
  have hidx : ∀ x ∈ D.seg 1, ∃ j, 2 ≤ j ∧ j < n ∧
      (x = D.Γ.faceSeq (D.t 1) D.ω j ∨ x = D.Γ.faceSeq (D.t 1) D.ω (j + 1)) := by
    intro x hx
    obtain ⟨hxω, hxf⟩ := hx
    obtain ⟨a, ha, rfl⟩ := (hC.onFace_iff x).1 hxf
    rcases Nat.lt_or_ge a 2 with h | h
    · interval_cases a
      · refine ⟨n - 1, by omega, by omega, Or.inr ?_⟩
        rw [show n - 1 + 1 = n by omega, hC.seq_n]
      · exact absurd hc1 hxω
    · exact ⟨a, h, ha, Or.inl rfl⟩
  have hne : ∀ j, 2 ≤ j → j < n → D.Γ.faceSeq (D.t 1) D.ω j ≠ D.ω ∧
      D.Γ.faceSeq (D.t 1) D.ω (j + 1) ≠ D.ω := by
    intro j hj2 hjn
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← hc1] at e
      have := hC.seq_inj hjn (by omega) e
      omega
    · rcases Nat.lt_or_ge (j + 1) n with h | h
      · rw [← hc1] at e
        have := hC.seq_inj h (by omega) e
        omega
      · rw [show j + 1 = n by omega, hC.seq_n] at e
        exact htω 1 e
  obtain ⟨j1, hj1, hj1n, hju⟩ := hidx u hu
  obtain ⟨j2, hj2, hj2n, hjw⟩ := hidx w hw
  obtain ⟨l, hl, he1, he2, hlt, hlc⟩ := PGraph.thomasYu_2_6 D.Γ h2 hC (i := 2) (j := min j1 j2)
    (k := max j1 j2) (by norm_num) (le_min hj1 hj2) (min_le_max) (max_lt hj1n hj2n)
  rw [hc2] at hl
  have huse : ∀ j, (j = j1 ∨ j = j2) →
      UsesEdge l (D.Γ.faceSeq (D.t 1) D.ω j) (D.Γ.faceSeq (D.t 1) D.ω (j + 1)) := by
    rintro j (rfl | rfl)
    · rcases le_total j j2 with h | h
      · rw [min_eq_left h] at he1; exact he1
      · rw [max_eq_left h] at he2; exact he2
    · rcases le_total j1 j with h | h
      · rw [max_eq_right h] at he2; exact he2
      · rw [min_eq_right h] at he1; exact he1
  have hωnb : ∀ a, D.Γ.adj D.ω a → a = D.t 1 ∨ a = D.t 0 := by
    intro a ha
    obtain ⟨i, rfl⟩ := D.t_all a ha
    rcases b2_fin2 i with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hωl : D.ω ∉ l := by
    intro hωl
    have h3 := b2_eq_three hl hωl (htω 1).symm (htω 0).symm hωnb
    have hu1 := huse j1 (Or.inl rfl)
    rw [h3] at hu1
    obtain ⟨hn1, hn2⟩ := hne j1 hj1 hj1n
    rcases hu1 with h | h <;> rcases b2_infix_three h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hn2 e2
    · exact hn1 e1
    · exact hn1 e2
    · exact hn2 e1
  have hmem : ∀ x ∈ D.seg 1, ∀ j, 2 ≤ j → j < n → (j = j1 ∨ j = j2) →
      (x = D.Γ.faceSeq (D.t 1) D.ω j ∨ x = D.Γ.faceSeq (D.t 1) D.ω (j + 1)) → x ∈ l := by
    intro x _ j _ _ hj hx
    have := b2_usesEdge_mem (huse j hj)
    rcases hx with rfl | rfl
    · exact this.1
    · exact this.2
  let L : D.Linkage π := b2Link D hπ l hl hωl
  have hsel : L.sel = l.toFinset := b2Link_sel D hπ l hl hωl
  have hS : L.S = insert D.ω l.toFinset := by
    show insert D.ω L.sel = _
    rw [hsel]
  have hωS : ∀ y, D.Γ.adj D.ω y → y ∈ l.toFinset := by
    intro y hy
    rw [List.mem_toFinset]
    rcases hωnb y hy with rfl | rfl
    · exact hl.first_mem
    · exact hl.last_mem
  have hout : ∀ x, x ∈ D.Γ.verts \ L.S → x ≠ D.ω ∧ x ∈ D.Γ.verts \ l.toFinset := by
    intro x hx
    rw [hS] at hx
    obtain ⟨hxv, hxS⟩ := Finset.mem_sdiff.1 hx
    exact ⟨fun e => hxS (e ▸ Finset.mem_insert_self _ _),
      Finset.mem_sdiff.2 ⟨hxv, fun h => hxS (Finset.mem_insert_of_mem h)⟩⟩
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · show D.Γ.IsTutte L.S
    intro x hx
    obtain ⟨hxω, hx'⟩ := hout x hx
    rw [hS, b2_att_insert D.Γ hωS hxω]
    exact hlt x hx'
  · show D.Γ.Controls L.S (D.seg 1)
    rw [D.Γ.controls_iff]
    intro x hxs hx
    obtain ⟨hxω, hx'⟩ := hout x hx
    rw [hS, b2_att_insert D.Γ hωS hxω]
    refine (D.Γ.controls_iff.1 hlc) x ?_ hx'
    obtain ⟨j, hj2, hjn, hxj⟩ := hidx x hxs
    rcases hxj with rfl | rfl
    · exact ⟨j, hj2, hjn.le, rfl⟩
    · exact ⟨j + 1, by omega, by omega, rfl⟩
  · rw [hsel, List.mem_toFinset]
    exact hmem u hu j1 hj1 hj1n (Or.inl rfl) hju
  · rw [hsel, List.mem_toFinset]
    exact hmem w hw j2 hj2 hj2n (Or.inr rfl) hjw

 

 
def b2Mark {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) (x : V) : Prop :=
  x ∈ L.sel ∨ (D.Γ.att L.S x).card ≤ 1

 
theorem b2_reduce (D : PDisc V 2) {π : Pairing 2} (X : Finset V) (r : V) (hXv : X ⊆ D.Γ.verts)
    (hXne : X.Nonempty) (hrX : r ∉ X) (hX : ∀ y ∈ X, ∀ c, D.Γ.adj y c → c ∈ X ∨ c = r)
    (hωX : D.ω ∉ X) (htX : ∀ j, D.t j ∉ X)
    (hcon : ∀ x ∈ D.Γ.verts, x ∉ X → x ≠ D.ω →
      ∃ i : Fin 2, D.Γ.ReachIn (b2off D.Γ D.ω) (D.t i) x)
    (h01 : D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) (D.t 1))
    (IH : ∀ D' : PDisc V 2, D'.Γ.verts.card < D.Γ.verts.card →
      D'.Γ.ReachIn (b2off D'.Γ D'.ω) (D'.t 0) (D'.t 1) →
      ∀ u w, u ∈ D'.seg 1 → w ∈ D'.seg 1 →
        ∃ L : D'.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w)
    (u w : V) (hu : u ∈ D.seg 1) (hw : w ∈ D.seg 1) :
    ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w := by
  have hW : D.Γ.verts \ X ⊆ D.Γ.verts := Finset.sdiff_subset
  have hωW : D.ω ∈ D.Γ.verts \ X := Finset.mem_sdiff.2 ⟨D.ω_mem, hωX⟩
  have htv : ∀ j, D.t j ∈ D.Γ.verts := fun j => D.Γ.adj_mem' (D.t_adj j)
  have htW : ∀ i : Fin 2, D.t i ∈ D.Γ.verts \ X ↔ (i : ℕ) < 2 :=
    fun i => ⟨fun _ => i.isLt, fun _ => Finset.mem_sdiff.2 ⟨htv i, htX i⟩⟩
  have hshort : ∀ a b, D.Γ.ReachIn (b2off D.Γ D.ω) a b → a ∉ X → b ∉ X →
      D.Γ.ReachIn {z | z ∈ D.Γ.verts \ X ∧ z ≠ D.ω} a b :=
    fun a b h ha hb => b2_reach_avoid (B := {z | z ∈ D.Γ.verts \ X ∧ z ≠ D.ω}) hX
      (fun y (hy : y ∈ b2off D.Γ D.ω) hyX => ⟨Finset.mem_sdiff.2 ⟨hy.1, hyX⟩, hy.2⟩) h ha hb
  have hcon' : ∀ x ∈ D.Γ.verts \ X, x ≠ D.ω → ∃ i : Fin 2, (i : ℕ) < 2 ∧
      D.Γ.ReachIn {z | z ∈ D.Γ.verts \ X ∧ z ≠ D.ω} (D.t i) x := by
    intro x hx hxω
    obtain ⟨hxv, hxX⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨i, hi⟩ := hcon x hxv hxX hxω
    exact ⟨i, i.isLt, hshort _ _ hi (htX i) hxX⟩
  let D' : PDisc V 2 := D.sub (D.Γ.verts \ X) hW hωW (m := 2) (by norm_num) le_rfl htW
  have hI : D'.Γ.InducedIn D.Γ := D.sub_inducedIn (D.Γ.verts \ X) hW hωW (by norm_num) le_rfl htW
  have hcard : D'.Γ.verts.card < D.Γ.verts.card :=
    Finset.card_lt_card (Finset.sdiff_ssubset hXv hXne)
  have h01' : D'.Γ.ReachIn (b2off D'.Γ D'.ω) (D'.t 0) (D'.t 1) :=
    hI.reachIn_of (hshort _ _ h01 (htX 0) (htX 1)) (fun z hz => hz.1)
  have hseg' : ∀ x ∈ D.Γ.verts \ X, x ∈ D.seg 1 → x ∈ D'.seg 1 := fun x hx hxs =>
    D.sub_seg_ge (D.Γ.verts \ X) hW hωW (by norm_num) le_rfl htW hcon' hx 1 (by decide) hxs
  have hrseg : ∀ x ∈ D.seg 1, x ∈ X → r ∈ D'.seg 1 := by
    intro x hxs hxX
    have hr := b2_seg_root D 1 hX htX hxX hxs
    exact hseg' r (Finset.mem_sdiff.2 ⟨b2_seg_verts D hr, hrX⟩) hr
  have hfseg : ∀ x ∈ D.seg 1, (if x ∈ X then r else x) ∈ D'.seg 1 := by
    intro x hxs
    split_ifs with hxX
    · exact hrseg x hxs hxX
    · exact hseg' x (Finset.mem_sdiff.2 ⟨b2_seg_verts D hxs, hxX⟩) hxs
  obtain ⟨L', hT', hC', hmu', hmw'⟩ := IH D' hcard h01' _ _ (hfseg u hu) (hfseg w hw)
  let L : D.Linkage π := L'.transfer rfl (fun i => rfl) hI
  have hS : L.S = L'.S := Linkage.transfer_S (D₂ := D) L' rfl (fun i => rfl) hI
  have hsel : L.sel = L'.sel := rfl
  have hHang : D.Γ.HangsOn ↑X (fun _ => r) := fun y hy =>
    ⟨hrX, fun y' hy' c hc => hX y' (D.Γ.reachIn_mem_of_mem hy' hy) c hc⟩
  have hHv : ∀ x ∈ D.Γ.verts, x ∈ D'.Γ.verts ↔ x ∉ (↑X : Set V) := by
    intro x hx
    show x ∈ D.Γ.verts \ X ↔ x ∉ (↑X : Set V)
    simp [hx]
  have hSX : ∀ s ∈ L'.S, s ∉ (↑X : Set V) := fun s hs =>
    (Finset.mem_sdiff.1 (show s ∈ D.Γ.verts \ X from L'.S_verts hs)).2
  have hmark : ∀ x ∈ D.Γ.verts, b2Mark L' (if x ∈ X then r else x) → b2Mark L x := by
    intro x hxv hx'
    unfold b2Mark at hx' ⊢
    rw [hS, hsel]
    by_cases hxX : x ∈ X
    · rw [if_pos hxX] at hx'
      right
      rcases hHang.att_of_mem hSX (show x ∈ (↑X : Set V) from hxX) with h | h
      · exact (Finset.card_le_card h).trans (by simp)
      · have hrS : r ∉ L'.S := D.Γ.not_mem_of_mem_comp h
        have hrv : r ∈ D.Γ.verts := D.Γ.mem_verts_of_mem_comp h
        rw [← D.Γ.att_eq_of_mem h,
          hHang.att_eq hI hHv hSX (show r ∈ D'.Γ.verts from Finset.mem_sdiff.2 ⟨hrv, hrX⟩)]
        rcases hx' with h' | h'
        · exact absurd (Finset.mem_insert_of_mem h') hrS
        · exact h'
    · rw [if_neg hxX] at hx'
      rcases hx' with h' | h'
      · exact Or.inl h'
      · right
        rw [hHang.att_eq hI hHv hSX (show x ∈ D'.Γ.verts from Finset.mem_sdiff.2 ⟨hxv, hxX⟩)]
        exact h'
  refine ⟨L, ?_, ?_, hmark u (b2_seg_verts D hu) hmu', hmark w (b2_seg_verts D hw) hmw'⟩
  · show D.Γ.IsTutte L.S
    rw [hS]
    exact hHang.isTutte hI hHv hSX hT'
  · show D.Γ.Controls L.S (D.seg 1)
    rw [hS]
    refine hHang.controls hI hHv hSX hC' ?_ ?_
    · intro y hy hyX
      exact Or.inl (hseg' y (Finset.mem_sdiff.2 ⟨b2_seg_verts D hy, hyX⟩) hy)
    · intro y hy hyX
      exact Or.inl (hrseg y hy hyX)

 

theorem b2_aux {π : Pairing 2} (hπ : π.π 0 = 1) : ∀ (N : ℕ) (D : PDisc V 2),
    D.Γ.verts.card ≤ N → D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) (D.t 1) →
    ∀ u w, u ∈ D.seg 1 → w ∈ D.seg 1 →
      ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w := by
  intro N
  induction N with
  | zero =>
    intro D hN
    exfalso
    have := Finset.card_pos.2 ⟨D.ω, D.ω_mem⟩
    omega
  | succ N ih =>
    intro D hN h01 u w hu hw
    have IH : ∀ D' : PDisc V 2, D'.Γ.verts.card < D.Γ.verts.card →
        D'.Γ.ReachIn (b2off D'.Γ D'.ω) (D'.t 0) (D'.t 1) →
        ∀ u w, u ∈ D'.seg 1 → w ∈ D'.seg 1 →
          ∃ L : D'.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w :=
      fun D' hc => ih D' (by omega)
    have htv : ∀ j, D.t j ∈ D.Γ.verts := fun j => D.Γ.adj_mem' (D.t_adj j)
    have htω : ∀ j, D.t j ≠ D.ω := fun j => (D.Γ.adj_ne (D.t_adj j)).symm
    by_cases h2 : D.Γ.TwoConnected
    · obtain ⟨L, hT, hC, hu', hw'⟩ := b2_twoConn D hπ h2 hu hw
      exact ⟨L, hT, hC, Or.inl hu', Or.inl hw'⟩
    by_cases hconn : ∀ x ∈ D.Γ.verts, x ≠ D.ω → D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) x
    · 
      have hcard3 : 3 ≤ D.Γ.verts.card := by
        have : 2 < D.Γ.verts.card := Finset.two_lt_card_iff.2 ⟨D.ω, D.t 0, D.t 1, D.ω_mem,
          htv 0, htv 1, (htω 0).symm, (htω 1).symm, fun h => absurd (D.t_inj h) (by decide)⟩
        omega
      have hreach0 : ∀ x ∈ D.Γ.verts, D.Γ.ReachIn ↑D.Γ.verts (D.t 0) x := by
        intro x hx
        by_cases hxω : x = D.ω
        · rw [hxω]
          exact D.Γ.reachIn_of_adj (D.Γ.adj_symm (D.t_adj 0)) (htv 0) D.ω_mem
        · exact D.Γ.reachIn_mono (A := b2off D.Γ D.ω) (fun y hy => hy.1) (hconn x hx hxω)
      have hconnected : D.Γ.Connected := fun a ha b hb =>
        D.Γ.reachIn_trans (D.Γ.reachIn_symm (hreach0 a ha)) (hreach0 b hb)
      have hcut : ¬ ∀ z ∈ D.Γ.verts, (D.Γ.deleteVerts {z}).Connected :=
        fun h => h2 ⟨hcard3, hconnected, h⟩
      push_neg at hcut
      obtain ⟨z, hzv, hz⟩ := hcut
      have hab : ∃ a b, a ∈ D.Γ.verts ∧ a ≠ z ∧ b ∈ D.Γ.verts ∧ b ≠ z ∧
          ¬ D.Γ.ReachIn (b2off D.Γ z) a b := by
        unfold PGraph.Connected at hz
        push_neg at hz
        obtain ⟨a, ha, b, hb, hab⟩ := hz
        have ha' := Finset.mem_sdiff.1 ha
        have hb' := Finset.mem_sdiff.1 hb
        refine ⟨a, b, ha'.1, by simpa using ha'.2, hb'.1, by simpa using hb'.2, fun hr => hab ?_⟩
        refine (D.Γ.inducedIn_deleteVerts {z}).reachIn_of (D.Γ.reachIn_mono ?_ hr) (fun y hy => hy)
        intro y hy
        exact Finset.mem_sdiff.2 ⟨hy.1, by simpa using hy.2⟩
      obtain ⟨a, b, hav, haz, hbv, hbz, hab⟩ := hab
      have hzω : z ≠ D.ω := by
        intro hzω
        rw [hzω] at hab
        exact hab (D.Γ.reachIn_trans (D.Γ.reachIn_symm (hconn a hav (hzω ▸ haz)))
          (hconn b hbv (hzω ▸ hbz)))
      have hωoff : D.ω ∈ b2off D.Γ z := ⟨D.ω_mem, hzω.symm⟩
      have hnotX : ∀ x ∈ D.Γ.verts, x ≠ z →
          x ∉ D.Γ.verts.filter (fun x => x ≠ z ∧ ¬ D.Γ.ReachIn (b2off D.Γ z) D.ω x) →
          D.Γ.ReachIn (b2off D.Γ z) D.ω x := by
        intro x hx hxz hxX
        by_contra hc
        exact hxX (Finset.mem_filter.2 ⟨hx, hxz, hc⟩)
      refine b2_reduce D (D.Γ.verts.filter (fun x => x ≠ z ∧ ¬ D.Γ.ReachIn (b2off D.Γ z) D.ω x))
        z (Finset.filter_subset _ _) ?_ ?_ (b2_hang D.Γ z D.ω) ?_ ?_ ?_ h01 IH u w hu hw
      · by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have ha' := hnotX a hav haz (by rw [hne]; simp)
        have hb' := hnotX b hbv hbz (by rw [hne]; simp)
        exact hab (D.Γ.reachIn_trans (D.Γ.reachIn_symm ha') hb')
      · intro h
        exact (Finset.mem_filter.1 h).2.1 rfl
      · intro h
        exact (Finset.mem_filter.1 h).2.2 (D.Γ.reachIn_refl _ _)
      · intro j h
        obtain ⟨-, hjz, hjr⟩ := Finset.mem_filter.1 h
        exact hjr (D.Γ.reachIn_of_adj (D.t_adj j) hωoff ⟨htv j, hjz⟩)
      · intro x hx _ hxω
        exact ⟨0, hconn x hx hxω⟩
    · 
      push_neg at hconn
      obtain ⟨x0, hx0v, hx0ω, hx0r⟩ := hconn
      refine b2_reduce D
        (D.Γ.verts.filter (fun x => x ≠ D.ω ∧ ¬ D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) x))
        D.ω (Finset.filter_subset _ _) ⟨x0, Finset.mem_filter.2 ⟨hx0v, hx0ω, hx0r⟩⟩ ?_
        (b2_hang D.Γ D.ω (D.t 0)) ?_ ?_ ?_ h01 IH u w hu hw
      · intro h
        exact (Finset.mem_filter.1 h).2.1 rfl
      · intro h
        exact (Finset.mem_filter.1 h).2.1 rfl
      · intro j h
        obtain ⟨-, -, hjr⟩ := Finset.mem_filter.1 h
        rcases b2_fin2 j with rfl | rfl
        · exact hjr (D.Γ.reachIn_refl _ _)
        · exact hjr h01
      · intro x hx hxX hxω
        refine ⟨0, ?_⟩
        by_contra hc
        exact hxX (Finset.mem_filter.2 ⟨hx, hxω, hc⟩)

 
theorem base2 (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (L0 : D.Linkage π) (u w : V)
    (hu : u ∈ D.seg 1) (hw : w ∈ D.seg 1) :
    ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧
      (u ∈ L.sel ∨ (D.Γ.att L.S u).card ≤ 1) ∧ (w ∈ L.sel ∨ (D.Γ.att L.S w).card ≤ 1) := by
  have h01 : D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) (D.t 1) := by
    have hp := L0.isPath 0
    rw [hπ] at hp
    exact hp.reachIn (fun z hz => ⟨hp.mem_verts hz, fun e => L0.avoid 0 (e ▸ hz)⟩)
  exact b2_aux hπ _ D le_rfl h01 u w hu hw

end PDisc

end GNW
end Source_DiscBase2
