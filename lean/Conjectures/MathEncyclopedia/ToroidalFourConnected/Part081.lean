import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part071
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part075
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part077
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part078
import Mathlib.Logic.Equiv.Fin.Rotate

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusSixArcStripOnS
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

namespace Cfg

variable {C : E.ArcCtx} (X : C.Cfg)

 
lemma L_sector {i : ℕ} (hi : i < X.L.len) {i₀ : Fin (E.n + 1)}
    (hv : M.vert (X.L.v i).1 = E.S.vertex i₀) : (X.L.v i).1 ∈ E.S.sector i₀ := by
  by_contra hns
  have hr : τ.InStripD E.S (X.L.v i) :=
    AtV.inStripD E.hS (X.L_inStrip (i := i) (by omega)) (X.L.atL i hi)
  obtain ⟨k, -, -, hk⟩ := C.rcopy_vals hr hv hns
  obtain ⟨-, -, hq0⟩ := hk _ (X.L.atL i hi)
  obtain ⟨-, hf1, hq1⟩ := hk _ (X.L.atR i hi)
  have e0 := X.L_q (i := i) (by omega)
  have e1 := X.L_q (i := i + 1) (by omega)
  have e2 := X.L_f (i := i + 1) (by omega)
  push_cast at e1 e2
  rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> omega

 
lemma R_sector {j : ℕ} (hj : j < X.R.len) {i₀ : Fin (E.n + 1)}
    (hv : M.vert (X.R.v j).1 = E.S.vertex i₀) : (X.R.v j).1 ∉ E.S.sector i₀ := by
  have _ := hv
  intro hs
  have hr : τ.InStripD E.S (X.R.v j) :=
    AtV.inStripD E.hS (X.R_inStrip (j := j) (by omega)) (X.R.atL j hj)
  obtain ⟨k, -, -, hk⟩ := C.lcopy_vals hr hs
  obtain ⟨-, -, hq0⟩ := hk _ (X.R.atL j hj)
  obtain ⟨-, hg1, hq1⟩ := hk _ (X.R.atR j hj)
  have e0 := X.R_q (j := j) (by omega)
  have e1 := X.R_q (j := j + 1) (by omega)
  have e2 := X.R_g (j := j + 1) (by omega)
  push_cast at e1 e2
  rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> omega

variable {X}

 
lemma IsMin.L_inner (hX : X.IsMin) {i : ℕ} (hi : i + 1 < X.L.len) (i₀ : Fin (E.n + 1)) :
    M.vert (X.L.v i).1 ≠ E.S.vertex i₀ := by
  intro hv
  have hi' : i < X.L.len := by omega
  have hs := X.L_sector hi' hv
  have hr : τ.InStripD E.S (X.L.v i) :=
    AtV.inStripD E.hS (X.L_inStrip (i := i) (by omega)) (X.L.atL i hi')
  obtain ⟨hsv, -⟩ := C.lcopy hr hs
  obtain ⟨k, hk1, -, hk⟩ := C.lcopy_vals hr hs
  obtain ⟨hf0, -, -⟩ := hk _ (X.L.atL i hi')
  obtain ⟨hf1, -, -⟩ := hk _ (X.L.atR i hi')
  have e0 := X.L_f (i := i) (by omega)
  have e1 := X.L_f (i := i + 1) (by omega)
  push_cast at e1
  have hkv : k = τ.fL E.S X.F - (i + 1) := by
    rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1 <;> omega
  have hZ : τ.AtV E.S (τ.lGap E.S k) (X.L.v i) := by
    have h := atV_scf (τ := τ) (S := E.S) (E.S.outC i₀, (X.L.v i).2)
    rw [hk1] at h
    exact AtV.congr hsv.symm h
  obtain ⟨A', hlen, -, hv'⟩ := X.L.replace hi' hZ (by rw [C.f_lGap]; exact hkv) ⟨k, rfl⟩
  have := hX.L_le A' (by omega) (hv' 0 (Nat.zero_le _))
  omega

 
lemma IsMin.R_inner (hX : X.IsMin) {j : ℕ} (hj : j + 1 < X.R.len) (i₀ : Fin (E.n + 1)) :
    M.vert (X.R.v j).1 ≠ E.S.vertex i₀ := by
  intro hv
  have hj' : j < X.R.len := by omega
  have hns := X.R_sector hj' hv
  have hr : τ.InStripD E.S (X.R.v j) :=
    AtV.inStripD E.hS (X.R_inStrip (j := j) (by omega)) (X.R.atL j hj')
  obtain ⟨hsv, -⟩ := C.rcopy hr hv hns
  obtain ⟨k, -, hk1, hk⟩ := C.rcopy_vals hr hv hns
  obtain ⟨hg0, -, -⟩ := hk _ (X.R.atL j hj')
  obtain ⟨hg1, -, -⟩ := hk _ (X.R.atR j hj')
  have e0 := X.R_g (j := j) (by omega)
  have e1 := X.R_g (j := j + 1) (by omega)
  push_cast at e1
  have hkv : k + 1 = τ.gR E.S E.a X.F - (j + 1) := by
    rw [X.hFg]
    rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1 <;> omega
  have hZ : τ.AtV E.S (τ.rGap E.S E.a k) (X.R.v j) := by
    have h := atV_ccf (τ := τ) (S := E.S) (E.S.inC i₀, (X.R.v j).2)
    rw [hk1] at h
    exact AtV.congr hsv.symm h
  obtain ⟨A', hlen, -, -⟩ := X.R.replace hj' hZ (by rw [C.g_rGap]; exact hkv) ⟨k, rfl⟩
  have := hX.R_le A'
  omega

end Cfg

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixArcStripOnS

section Source_DiscL2Util
open Classical

namespace GNW

namespace PGraph

variable {V : Type*}

 

 
lemma HangsOn.l2u_hang_of_adj {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt) {y z : V}
    (hy : y ∈ X) (hz : z ∉ X) (hadj : G.adj y z) :
    ∀ y', G.ReachIn X y y' → ∀ w, G.adj y' w → w ∈ X ∨ w = z := by
  obtain ⟨-, h⟩ := hX y hy
  have e : z = rt y := (h y (G.reachIn_refl X y) z hadj).resolve_left hz
  rw [e]; exact h

 
lemma l2u_hang_prop {G : PGraph V} {X : Set V} {b c r : V} (hc : c ∈ X) (hb : b ∈ X)
    (hadj : G.adj b c) (hH : ∀ y', G.ReachIn X b y' → ∀ w, G.adj y' w → w ∈ X ∨ w = r) :
    ∀ y', G.ReachIn X c y' → ∀ w, G.adj y' w → w ∈ X ∨ w = r := by
  intro y' hy' w hw
  exact hH y' (Relation.ReflTransGen.head (show G.adjIn X b c from ⟨hadj, hb, hc⟩) hy') w hw

 
lemma HangsOn.l2u_root_eq {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt) {y y' z r : V}
    (hy : y ∈ X) (hH : ∀ y', G.ReachIn X y y' → ∀ w, G.adj y' w → w ∈ X ∨ w = r)
    (hyy' : G.ReachIn X y y') (hz : G.adj y' z) (hzX : z ∉ X) : r = rt y := by
  have h1 := (hH y' hyy' z hz).resolve_left hzX
  have h2 := ((hX y hy).2 y' hyy' z hz).resolve_left hzX
  exact h1.symm.trans h2

 
lemma l2u_exit {G : PGraph V} {X A : Set V} {y v : V} (hy : y ∈ X) (hr : G.ReachIn A y v)
    (hv : v ∉ X) : ∃ y' z, G.ReachIn X y y' ∧ G.adj y' z ∧ z ∉ X := by
  have key : ∀ w, G.ReachIn A y w → (w ∈ X ∧ G.ReachIn X y w) ∨
      ∃ y' z, G.ReachIn X y y' ∧ G.adj y' z ∧ z ∉ X := by
    intro w hw
    unfold ReachIn at hw
    induction hw with
    | refl => exact Or.inl ⟨hy, G.reachIn_refl X y⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hbX, hb⟩ | h
      · by_cases hcX : c ∈ X
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hb ⟨hbc.1, hbX, hcX⟩⟩
        · exact Or.inr ⟨b, c, hb, hbc.1, hcX⟩
      · exact Or.inr h
  rcases key v hr with ⟨hvX, -⟩ | h
  · exact absurd hvX hv
  · exact h

 
lemma HangsOn.l2u_reach_out {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {A : Set V} {u y : V}
    (hu : u ∉ X) (hr : G.ReachIn A u y) (hy : y ∉ X) : H.ReachIn {z | z ∈ A ∧ z ∉ X} u y := by
  have key : ∀ w, G.ReachIn A u w → (w ∉ X ∧ H.ReachIn {z | z ∈ A ∧ z ∉ X} u w) ∨
      (w ∈ X ∧ ∃ r, r ∉ X ∧ H.ReachIn {z | z ∈ A ∧ z ∉ X} u r ∧
        ∀ y', G.ReachIn X w y' → ∀ z, G.adj y' z → z ∈ X ∨ z = r) := by
    intro w hw
    unfold ReachIn at hw
    induction hw with
    | refl => exact Or.inl ⟨hu, H.reachIn_refl _ u⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hbcadj, hbA, hcA⟩ := hbc
      rcases ih with ⟨hbX, hb⟩ | ⟨hbX, r, hrX, hr, hH'⟩
      · by_cases hcX : c ∈ X
        · exact Or.inr ⟨hcX, b, hbX, hb, hX.l2u_hang_of_adj hcX hbX (G.adj_symm hbcadj)⟩
        · left
          have hbH : b ∈ H.verts := (hHv b (G.adj_mem hbcadj)).2 hbX
          have hcH : c ∈ H.verts := (hHv c (G.adj_mem' hbcadj)).2 hcX
          exact ⟨hcX, Relation.ReflTransGen.tail hb
            ⟨(hH.2 b c).2 ⟨hbcadj, hbH, hcH⟩, ⟨hbA, hbX⟩, ⟨hcA, hcX⟩⟩⟩
      · rcases hH' b (G.reachIn_refl X b) c hbcadj with hcX | hcr
        · exact Or.inr ⟨hcX, r, hrX, hr, l2u_hang_prop hcX hbX hbcadj hH'⟩
        · left
          rw [hcr]
          exact ⟨hrX, hr⟩
  rcases key y hr with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h hy

 
lemma HangsOn.l2u_merged_root {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (SD : G.SubData) {u0 v0 : V} (h0 : G.adj u0 v0) (hv0 : v0 ∉ X) {a b : V}
    (h : G.Merged SD u0 v0 a b) (hb : b ∈ X) :
    ∃ r u', r ∉ X ∧ G.Merged SD u0 v0 u' r ∧
      ∀ y', G.ReachIn X b y' → ∀ z, G.adj y' z → z ∈ X ∨ z = r := by
  revert hb
  induction h with
  | base => intro hb; exact absurd hb hv0
  | @step a b h ih =>
    intro hc
    have hab : G.adj a b := G.merged_adj SD h0 h
    have hbc : G.adj b (G.rot b a) := G.rot_adj (G.adj_symm hab)
    by_cases hb : b ∈ X
    · obtain ⟨r, u', hr, hM, hH⟩ := ih hb
      exact ⟨r, u', hr, hM, l2u_hang_prop hc hb hbc hH⟩
    · exact ⟨b, a, hb, h, hX.l2u_hang_of_adj hc hb (G.adj_symm hbc)⟩
  | @cross a b h _ ih =>
    intro ha
    have hab : G.adj a b := G.merged_adj SD h0 h
    by_cases hb : b ∈ X
    · obtain ⟨r, u', hr, hM, hH⟩ := ih hb
      exact ⟨r, u', hr, hM, l2u_hang_prop ha hb (G.adj_symm hab) hH⟩
    · exact ⟨b, a, hb, h, hX.l2u_hang_of_adj ha hb hab⟩

end PGraph

namespace PDisc

variable {V : Type*}

theorem outerPath' {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree) {Wp : List V}
    (hW : D.Γ.IsPathFT Wp (D.t ⟨m, by omega⟩) (D.t ⟨m + 1, by omega⟩)) (hWω : D.ω ∉ Wp)
    (hWt : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ∉ Wp) :
    ∃ (Pd : Finset V) (E : ExtData V m), OuterSpec D Pd E ∧ OuterSide D Pd E Wp := by
  obtain ⟨Pd, E, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := outerPath hm D hfree hW hWω hWt
  exact ⟨Pd, E, ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩, h7⟩

private lemma l2u_extendLast_val {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    ((P.extendLast.π i : Fin (m + 2)) : ℕ) < m := by
  have e : i = Fin.castLE (by omega) (⟨i, hi⟩ : Fin m) := Fin.ext rfl
  rw [e, Pairing.extendLast_lt]
  simp

private lemma l2u_hmi {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    (⟨m, by omega⟩ : Fin (m + 2)) ≠ i ∧ (⟨m, by omega⟩ : Fin (m + 2)) ≠ P.extendLast.π i := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : m = (i : ℕ) := congrArg Fin.val h
    omega
  · have h1 : m = ((P.extendLast.π i : Fin (m + 2)) : ℕ) := congrArg Fin.val h
    have h2 := l2u_extendLast_val P i hi
    omega

 
lemma Linkage.leaf_avoid_t {m : ℕ} {D : PDisc V (m + 2)} {π' : Pairing m}
    (L : D.Linkage π'.extendLast) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    D.t i ∉ L.path ⟨m, by omega⟩ :=
  L.not_mem_of_mem (l2u_hmi π' i hi).1 (l2u_hmi π' i hi).2 (L.t_mem_path i)

section outer

variable {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}

lemma OuterSpec.l2u_verts (hO : OuterSpec D Pd E) (x : V) :
    x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts ∧ x ∉ Pd := by
  rw [hO.hΓ]; exact Finset.mem_sdiff

lemma OuterSpec.l2u_adj (hO : OuterSpec D Pd E) (u v : V) :
    E.D.Γ.adj u v ↔ D.Γ.adj u v ∧ u ∉ Pd ∧ v ∉ Pd := by
  rw [hO.hΓ]
  show D.Γ.adj u v ∧ u ∈ D.Γ.verts \ Pd ∧ v ∈ D.Γ.verts \ Pd ↔ _
  constructor
  · rintro ⟨h, hu, hv⟩; exact ⟨h, (Finset.mem_sdiff.1 hu).2, (Finset.mem_sdiff.1 hv).2⟩
  · rintro ⟨h, hu, hv⟩
    exact ⟨h, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h, hu⟩, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' h, hv⟩⟩

lemma OuterSpec.l2u_induced (hO : OuterSpec D Pd E) : E.D.Γ.InducedIn D.Γ := by
  refine ⟨fun x hx => ((hO.l2u_verts x).1 hx).1, fun u v => ?_⟩
  rw [hO.l2u_adj, hO.l2u_verts, hO.l2u_verts]
  constructor
  · rintro ⟨h, hu, hv⟩; exact ⟨h, ⟨D.Γ.adj_mem h, hu⟩, ⟨D.Γ.adj_mem' h, hv⟩⟩
  · rintro ⟨h, ⟨-, hu⟩, ⟨-, hv⟩⟩; exact ⟨h, hu, hv⟩

lemma OuterSpec.l2u_hHv (hO : OuterSpec D Pd E) :
    ∀ x ∈ D.Γ.verts, x ∈ E.D.Γ.verts ↔ x ∉ (↑Pd : Set V) := fun x hx =>
  ⟨fun h => ((hO.l2u_verts x).1 h).2, fun h => (hO.l2u_verts x).2 ⟨hx, h⟩⟩

 
lemma OuterSpec.l2u_hangs (hO : OuterSpec D Pd E) :
    ∃ rt : V → V, D.Γ.HangsOn (↑Pd : Set V) rt ∧ ∀ y ∈ Pd, rt y ∈ E.Q := by
  obtain ⟨rt, hrt⟩ : ∃ rt : V → V, ∀ y ∈ Pd, rt y ∈ E.Q ∧ ∀ y', D.ReachOff {z | z ∈ E.Q} y y' →
      y' ∈ Pd ∧ ∀ z, D.Γ.adj y' z → z ∈ Pd ∨ z = rt y := by
    refine ⟨fun y => if h : y ∈ Pd then Classical.choose (hO.hroot y h) else y, fun y hy => ?_⟩
    dsimp only
    simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec (hO.hroot y hy)
  refine ⟨rt, ?_, fun y hy => (hrt y hy).1⟩
  intro y hy
  obtain ⟨hq, hP⟩ := hrt y hy
  refine ⟨fun h => (hO.hPd _ h).2.2 hq, fun y' hr z hz => (hP y' ?_).2 z hz⟩
  refine D.Γ.reachIn_mono ?_ hr
  intro w hw
  exact ⟨(hO.hPd w hw).1, (hO.hPd w hw).2.1, (hO.hPd w hw).2.2⟩

 
lemma OuterSpec.l2u_reach (hO : OuterSpec D Pd E) (hfree : D.NoFree) {x : V}
    (hx : x ∈ D.Γ.verts) (hxP : x ∉ Pd) (hxω : x ≠ D.ω) :
    ∃ i, E.D.Γ.ReachIn {z | z ∈ E.D.Γ.verts ∧ z ≠ D.ω} (D.t i) x := by
  obtain ⟨rt, hhang, -⟩ := hO.l2u_hangs
  obtain ⟨i, hi⟩ := hfree x hx hxω
  refine ⟨i, ?_⟩
  have hi' : D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} (D.t i) x := hi
  have h := hhang.l2u_reach_out hO.l2u_induced hO.l2u_hHv (hO.hPdt i) hi' hxP
  refine E.D.Γ.reachIn_mono ?_ h
  rintro z ⟨⟨hz1, hz2, -⟩, hz3⟩
  exact ⟨(hO.l2u_verts z).2 ⟨hz1, hz3⟩, hz2⟩

 
lemma OuterSpec.l2u_seg_of_merged (hO : OuterSpec D Pd E) (hfree : D.NoFree) (c : Fin (m + 2))
    {u x : V}
    (hM : D.Γ.Merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) (D.t c) D.ω u x)
    (hxP : x ∉ Pd) (hxω : x ≠ D.ω) : x ∈ E.D.seg c := by
  have h0 : D.Γ.adj (D.t c) D.ω := D.Γ.adj_symm (D.t_adj c)
  have hxv : x ∈ D.Γ.verts := D.Γ.adj_mem' (D.Γ.merged_adj _ h0 hM)
  have hωP : D.ω ∉ Pd := fun h => (hO.hPd _ h).2.1 rfl
  obtain ⟨i, hi⟩ := hO.l2u_reach hfree hxv hxP hxω
  have hti := E.D.t_adj i
  have htc := E.D.t_adj c
  rw [hO.hω, hO.ht] at hti htc
  have hxdeg : ∃ w, E.D.Γ.adj x w := by
    by_cases hxi : D.t i = x
    · rw [hxi] at hti
      exact ⟨D.ω, E.D.Γ.adj_symm hti⟩
    · obtain ⟨w, hw, -, -⟩ := PGraph.reachIn_last_adj hi hxi
      exact ⟨w, E.D.Γ.adj_symm hw⟩
  have hconn : E.D.Γ.ReachIn ↑E.D.Γ.verts (D.t c) x := by
    refine E.D.Γ.reachIn_trans
      (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm htc) (E.D.Γ.adj_mem' htc) (E.D.Γ.adj_mem htc)) ?_
    refine E.D.Γ.reachIn_trans
      (E.D.Γ.reachIn_of_adj hti (E.D.Γ.adj_mem hti) (E.D.Γ.adj_mem' hti)) ?_
    exact E.D.Γ.reachIn_mono (A := {z | z ∈ E.D.Γ.verts ∧ z ≠ D.ω}) (fun z hz => hz.1) hi
  refine ⟨by rw [hO.hω]; exact hxω, ?_⟩
  show E.D.Γ.OnFace (E.D.t c) E.D.ω x
  rw [hO.ht, hO.hω]
  rw [hO.hΓ] at hconn hxdeg ⊢
  exact D.Γ.merged_onFace _ h0
    ⟨h0, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h0, hO.hPdt _⟩, Finset.mem_sdiff.2 ⟨D.ω_mem, hωP⟩⟩
    PGraph.Merged.base hM (Finset.mem_sdiff.2 ⟨hxv, hxP⟩) hxdeg hconn

end outer

 
theorem OuterSpec.restrictOld {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {π' : Pairing m} (L : D.Linkage π'.extendLast)
    (hS : OuterSide D Pd E (L.path ⟨m, by omega⟩)) :
    ∃ P : E.old.Linkage π', ∀ i : Fin m, P.path i = L.path (Fin.castLE (by omega) i) := by
  have hEv := hO.l2u_verts
  have hEind := hO.l2u_induced
   
  have hold : ∀ i : Fin m, ∀ x ∈ L.path (Fin.castLE (by omega) i), x ∈ E.Lset := by
    intro i
    have hiim : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m := i.isLt
    have hA0 : ∀ y ∈ L.path (Fin.castLE (by omega) i),
        y ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ L.path ⟨m, by omega⟩}} := by
      intro y hy
      refine ⟨(L.isPath _).mem_verts hy, fun h => L.avoid _ (h ▸ hy), ?_⟩
      exact L.not_mem_of_mem (l2u_hmi π' _ hiim).1 (l2u_hmi π' _ hiim).2 hy
    have hnQP : ∀ y ∈ L.path (Fin.castLE (by omega) i), y ∉ E.Q ∧ y ∉ Pd := by
      intro y hy
      have hr : D.ReachOff {z | z ∈ L.path ⟨m, by omega⟩} (D.t (Fin.castLE (by omega) i)) y :=
        PGraph.peel_reach_prefix (L.isPath _) hy hA0
      have hyW : y ∉ L.path ⟨m, by omega⟩ := (hA0 y hy).2.2
      refine ⟨fun hq => ?_, fun hp => ?_⟩
      · rcases hS y (Or.inl hq) with h | h
        · exact hyW h
        · exact h _ hiim hr
      · rcases hS y (Or.inr hp) with h | h
        · exact hyW h
        · exact h _ hiim hr
    intro x hx
    have hr : D.Γ.ReachIn {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}}
        (D.t (Fin.castLE (by omega) i)) x :=
      PGraph.peel_reach_prefix (L.isPath _) hx fun y hy =>
        ⟨(hEv y).2 ⟨(L.isPath _).mem_verts hy, (hnQP y hy).2⟩,
          by rw [hO.hω]; exact fun h => L.avoid _ (h ▸ hy), (hnQP y hy).1⟩
    have hr' := hEind.reachIn_of hr (fun z hz => hz.1)
    rw [← hO.ht] at hr'
    exact E.peel_mem_Lset.2 ⟨(hEv x).2 ⟨(L.isPath _).mem_verts hx, (hnQP x hx).2⟩,
      by rw [hO.hω]; exact fun h => L.avoid _ (h ▸ hx), (hnQP x hx).1, _, hiim, hr'⟩
   
  have hOD : E.old.Γ.InducedIn D.Γ := E.peel_old_inducedIn.trans hEind
  have hot : ∀ i : Fin m, E.old.t i = D.t (Fin.castLE (by omega) i) := by
    intro i; show E.D.t _ = _; rw [hO.ht]
  exact ⟨{ path := fun i => L.path (Fin.castLE (by omega) i)
           isPath := fun i => by
             rw [hot, hot]
             have h := L.isPath (Fin.castLE (by omega) i)
             rw [Pairing.extendLast_lt] at h
             exact hOD.isPathFT_of h fun z hz => E.peel_mem_W.2 (Or.inr (hold i z hz))
           symm := fun i => by
             have h := L.symm (Fin.castLE (by omega) i)
             rw [Pairing.extendLast_lt] at h
             exact h
           avoid := fun i => by
             show E.D.ω ∉ _
             rw [hO.hω]; exact L.avoid _
           disj := fun i j hji hjπ => by
             refine L.disj (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) ?_ ?_
             · exact fun h => hji (Fin.castLE_injective _ h)
             · rw [Pairing.extendLast_lt]; exact fun h => hjπ (Fin.castLE_injective _ h) },
    fun i => rfl⟩

 
theorem noFree_old {m : ℕ} (E : ExtData V m) : E.old.NoFree :=
  E.peel_old_noFree

 
theorem OuterSpec.lift {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) (hfree : D.NoFree) {π : Pairing (m + 2)} (L : E.D.Linkage π) :
    ∃ L' : D.Linkage π, (∀ i, L'.path i = L.path i) ∧ L'.sel = L.sel ∧
      (L.IsTutte → L'.IsTutte) ∧ (∀ c, L.Ctrl c → L'.Ctrl c) ∧
      (∀ x k, PosOf D Pd E x k → E.qi k ∈ L.sel → x ∈ L'.sel ∨ (D.Γ.att L'.S x).card ≤ 1) := by
  have hEv := hO.l2u_verts
  have hEind := hO.l2u_induced
  have hHv := hO.l2u_hHv
  obtain ⟨rt, hhang, hrtQ⟩ := hO.l2u_hangs
  let L' : D.Linkage π := L.transfer hO.hω (fun i => by rw [hO.ht]) hEind
  have hL'S : L'.S = L.S := Linkage.transfer_S L hO.hω _ hEind
  have hSPd : ∀ s ∈ L.S, s ∉ (↑Pd : Set V) := fun s hs => ((hEv s).1 (L.S_verts hs)).2
  have hωP : D.ω ∉ Pd := fun h => (hO.hPd _ h).2.1 rfl
  refine ⟨L', fun i => rfl, rfl, ?_, ?_, ?_⟩
  · intro hT
    have hT' : E.D.Γ.IsTutte L.S := hT
    show D.Γ.IsTutte L'.S
    rw [hL'S]
    exact hhang.isTutte hEind hHv hSPd hT'
  · intro c hC
    have hC' : E.D.Γ.Controls L.S (E.D.seg c) := hC
    show D.Γ.Controls L'.S (D.seg c)
    rw [hL'S]
    have h0 : D.Γ.adj (D.t c) D.ω := D.Γ.adj_symm (D.t_adj c)
    refine hhang.controls hEind hHv hSPd hC' ?_ ?_
    · intro y hy hyP
      obtain ⟨hyω, hyf⟩ := hy
      obtain ⟨u, hu⟩ :=
        D.Γ.onFace_merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) h0 hyf
      exact Or.inl (hO.l2u_seg_of_merged hfree c hu hyP hyω)
    · intro y hy hyP
      obtain ⟨hyω, hyf⟩ := hy
      have hyP' : y ∈ Pd := hyP
      obtain ⟨u, hu⟩ :=
        D.Γ.onFace_merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) h0 hyf
      obtain ⟨r, u', hrP, hM, hH⟩ := hhang.l2u_merged_root _ h0 (fun h => hωP h) hu hyP
      obtain ⟨i, hi⟩ := hfree y (hO.hPd y hyP').1 hyω
      obtain ⟨y', z, hyy', hy'z, hzP⟩ :=
        PGraph.l2u_exit hyP (D.Γ.reachIn_symm hi) (fun h => hO.hPdt i h)
      have hr : r = rt y := hhang.l2u_root_eq hyP hH hyy' hy'z hzP
      have hrω : r ≠ D.ω := by
        intro h
        apply E.hQω
        rw [hO.hω, ← h, hr]
        exact hrtQ y hyP'
      left
      rw [← hr]
      exact hO.l2u_seg_of_merged hfree c hM hrP hrω
  · intro x k hx hk
    rcases hx.2 with hq | ⟨hxP, hroot'⟩
    · left; rw [← hq]; exact hk
    · right
      have hqS : E.qi k ∈ L'.S := L'.mem_S.2 (Or.inr hk)
      have hR : ∀ w, D.Γ.ReachIn ↑(D.Γ.verts \ L'.S) x w → D.ReachOff {z | z ∈ E.Q} x w := by
        intro w hw
        unfold PGraph.ReachIn at hw
        induction hw with
        | refl => exact D.Γ.reachIn_refl _ _
        | @tail b c _ hbc ih =>
          obtain ⟨hbP, hbadj⟩ := hroot' b ih
          have hcS : c ∉ L'.S := (Finset.mem_sdiff.1 hbc.2.2).2
          rcases hbadj c hbc.1 with hcP | hcq
          · have hbA := hO.hPd b hbP
            have hcA := hO.hPd c hcP
            exact D.Γ.reachIn_trans ih (D.Γ.reachIn_of_adj hbc.1
              (show b ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ E.Q}} from hbA)
              (show c ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ E.Q}} from hcA))
          · exact (hcS (by rw [hcq]; exact hqS)).elim
      have hsub : D.Γ.att L'.S x ⊆ {E.qi k} := by
        intro p hp
        obtain ⟨hpS, w, hw, hwp⟩ := D.Γ.mem_att.1 hp
        obtain ⟨-, hwadj⟩ := hroot' w (hR w (D.Γ.mem_comp.1 hw).2)
        rcases hwadj p hwp with hpP | hpq
        · rw [hL'S] at hpS
          exact absurd hpP (hSPd p hpS)
        · exact Finset.mem_singleton.2 hpq
      exact (Finset.card_le_card hsub).trans (by simp)

end PDisc

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

 
theorem first_unique' {k0 k k' : ℕ} {w w' : V} (h : E.First k0 k w) (h' : E.First k0 k' w') :
    k = k' ∧ w = w' := by
  rcases E.attLt_trichotomy h.1 h'.1 with h1 | h2 | h3
  · exact absurd h1 (h'.2.2 k w h.1 h.2.1)
  · exact h2
  · exact absurd h3 (h.2.2 k' w' h'.1 h'.2.1)

 
theorem last_unique {k k' : ℕ} {w w' : V} (h : E.Last k w) (h' : E.Last k' w') :
    k = k' ∧ w = w' := by
  rcases E.attLt_trichotomy h.1 h'.1 with h1 | h2 | h3
  · exact absurd h1 (h.2 k' w' h'.1)
  · exact h2
  · exact absurd h3 (h'.2 k w h.1)

 
theorem connOn_of_reach (h : ∀ s : Fin (m + 2), (s : ℕ) < m →
    E.D.ReachOff {z | z ∈ E.Q} (E.D.t ⟨0, by omega⟩) (E.D.t s)) :
    E.D.Γ.ConnOn (E.Lset : Set V) := by
  have hm := E.hm
  have key : ∀ i : Fin (m + 2), (i : ℕ) < m → ∀ x, E.D.ReachOff {z | z ∈ E.Q} (E.D.t i) x →
      E.D.Γ.ReachIn (E.Lset : Set V) (E.D.t i) x := by
    intro i hi x hx
    refine PGraph.peel_reachIn_of_forall hx fun w hw => ?_
    have hti : E.D.t i ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}} :=
      ⟨E.D.Γ.adj_mem' (E.D.t_adj i), (E.D.Γ.adj_ne (E.D.t_adj i)).symm, E.hQt i hi⟩
    have hwA := E.D.Γ.reachIn_mem_of_mem hw hti
    exact E.peel_mem_Lset.2 ⟨hwA.1, hwA.2.1, hwA.2.2, i, hi, hw⟩
  intro x hx y hy
  obtain ⟨-, -, -, i, hi, hxi⟩ := E.peel_mem_Lset.1 hx
  obtain ⟨-, -, -, j, hj, hyj⟩ := E.peel_mem_Lset.1 hy
  have h0 : ((⟨0, by omega⟩ : Fin (m + 2)) : ℕ) < m := by show 0 < m; omega
  have hi0 := key _ h0 _ (h i hi)
  have hj0 := key _ h0 _ (h j hj)
  exact E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm (key i hi x hxi))
    (E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm hi0) (E.D.Γ.reachIn_trans hj0 (key j hj y hyj)))

end ExtData

end GNW
end Source_DiscL2Util

section Source_DiscLemma1Three
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

 
private lemma exists_rot_l3 {n : ℕ} (x i : Fin n) : ∃ k : Fin n, (finRotate n ^ (k : ℕ)) x = i := by
  have hn : 0 < n := Fin.pos x
  refine ⟨⟨(i.val + (n - x.val)) % n, Nat.mod_lt _ hn⟩, ?_⟩
  apply Fin.ext
  rw [Pairing.val_rot]
  simp only
  rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm x.val i.val, Nat.add_assoc,
    Nat.add_sub_cancel' x.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma succ_last_l3 {m : ℕ} : Pairing.succ (⟨m + 1, by omega⟩ : Fin (m + 2)) = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [Pairing.val_succ]
  simp

 
lemma dropPair_extendLast_l3 {m : ℕ} (Q : Pairing (m + 2))
    (h : Q.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) : Q = (Q.dropPair h).extendLast := by
  have h' : Q.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by rw [← h, Q.invol]
  apply Pairing.ext'
  intro i
  have hi := i.isLt
  apply Fin.ext
  simp only [Pairing.extendLast]
  split_ifs with h1 h2
  · rfl
  · rw [show i = ⟨m, by omega⟩ from Fin.ext h2, h]
  · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext (show (i : ℕ) = m + 1 by omega), h']

 
lemma three_comb_l3 {m : ℕ} (hm : 1 ≤ m) (Q : Pairing (m + 2))
    (hQm : Q.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) (hs : Q.AllShort) (hl : Q.leaves.card ≤ 3)
    (hnp : ∀ i, ¬ Q.Peelable i) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ k < m ∧ m ≤ k + 2 ∧ Q.v 0 = k - 1 ∧ Q.v k = m - 1 := by
  
  have hsv : ∀ x, x < m + 2 → Q.v x = x ∨ (Q.v x = x + 1 ∧ x + 1 < m + 2) ∨
      (Q.v x = 0 ∧ x + 1 = m + 2) ∨ Q.v x + 1 = x ∨ (Q.v x + 1 = m + 2 ∧ x = 0) := by
    intro x hx
    rw [Q.v_mk hx]
    rcases hs ⟨x, hx⟩ with h | h | h
    · have : (Q.π ⟨x, hx⟩ : ℕ) = x := by rw [h]
      omega
    · have := Pairing.val_succ_cases (⟨x, hx⟩ : Fin (m + 2))
      rw [← h] at this
      try dsimp only at this
      omega
    · have := Pairing.val_succ_cases (Q.π ⟨x, hx⟩)
      rw [h] at this
      try dsimp only at this
      omega
  have hvm : Q.v m = m + 1 := (Q.π_mk_eq_iff _ _).1 hQm
  have hvm1 : Q.v (m + 1) = m := by rw [← hvm, Q.v_v]
  
  have hpp : Q.v (m - 1) ≠ 0 := by
    intro h
    apply hnp ⟨m, by omega⟩
    left
    have e1 : Pairing.succ (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
      Pairing.succ_mk (by omega)
    have e2 : Pairing.pred (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m - 1, by omega⟩ :=
      Pairing.pred_mk (by omega) (by omega)
    refine ⟨by rw [e1]; exact hQm, ?_⟩
    rw [e2, e1, succ_last_l3]
    exact (Q.π_mk_eq_iff _ _).2 h
  
  have four : ∀ a b c, a < b → b < c → c < m → (Q.v a = a ∨ Q.v a = a + 1) →
      (Q.v b = b ∨ Q.v b = b + 1) → (Q.v c = c ∨ Q.v c = c + 1) → False := by
    intro a b c hab hbc hcm ha hb hc
    have hS : ({⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨m, by omega⟩} :
        Finset (Fin (m + 2))) ⊆ Q.leaves := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Q.mem_leaves_of_v _ ha
      · exact Q.mem_leaves_of_v _ hb
      · exact Q.mem_leaves_of_v _ hc
      · exact Q.mem_leaves_of_v _ (Or.inr hvm)
    have hcard := Finset.card_le_card hS
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_pair (by simp [Fin.ext_iff]; omega)] at hcard
    omega
  have hv0v := Q.v_v 0
  have hv0 : Q.v 0 = 0 ∨ Q.v 0 = 1 := by
    rcases hsv 0 (by omega) with e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr e.1
    · omega
    · omega
    · exfalso
      rw [show Q.v 0 = m + 1 by omega, hvm1] at hv0v
      omega
  rcases hv0 with hA | hB
  · 
    have hm2 : 2 ≤ m := by
      by_contra hc
      apply hpp
      rw [show m - 1 = 0 by omega]
      exact hA
    have hv1v := Q.v_v 1
    rcases hsv 1 (by omega) with e | e | e | e | e
    · 
      by_cases hm3 : m = 2
      · exact ⟨1, le_rfl, by omega, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv2v := Q.v_v 2
        refine four 0 1 2 (by omega) (by omega) (by omega) (Or.inl hA) (Or.inl e) ?_
        rcases hsv 2 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 2 = 1 by omega, e] at hv2v
          omega
        · omega
    · 
      have e2 : Q.v 1 = 2 := e.1
      have hv2 : Q.v 2 = 1 := by
        have := Q.v_v 1
        rw [e2] at this
        exact this
      have hm3 : m ≠ 2 := fun h => by subst h; omega
      by_cases hm4 : m = 3
      · exact ⟨1, le_rfl, by omega, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv3v := Q.v_v 3
        refine four 0 1 3 (by omega) (by omega) (by omega) (Or.inl hA) (Or.inr (by omega)) ?_
        rcases hsv 3 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 3 = 2 by omega, hv2] at hv3v
          omega
        · omega
    · omega
    · rw [show Q.v 1 = 0 by omega, hA] at hv1v
      omega
    · omega
  · 
    have hv1 : Q.v 1 = 0 := by
      rw [hB] at hv0v
      exact hv0v
    have hm1 : m ≠ 1 := fun h => by subst h; omega
    have hm2 : m ≠ 2 := fun h => hpp (by subst h; exact hv1)
    have hv2v := Q.v_v 2
    rcases hsv 2 (by omega) with e | e | e | e | e
    · 
      by_cases hm3 : m = 3
      · exact ⟨2, by omega, le_rfl, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv3v := Q.v_v 3
        refine four 0 2 3 (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl e) ?_
        rcases hsv 3 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 3 = 2 by omega, e] at hv3v
          omega
        · omega
    · 
      have e3 : Q.v 2 = 3 := e.1
      have hv3 : Q.v 3 = 2 := by
        have := Q.v_v 2
        rw [e3] at this
        exact this
      have hm3 : m ≠ 3 := fun h => by subst h; omega
      by_cases hm4 : m = 4
      · exact ⟨2, by omega, le_rfl, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv4v := Q.v_v 4
        refine four 0 2 4 (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) ?_
        rcases hsv 4 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 4 = 3 by omega, hv3] at hv4v
          omega
        · omega
    · omega
    · rw [show Q.v 2 = 1 by omega, hv1] at hv2v
      omega
    · omega

 
lemma three_self_l3 {n : ℕ} (hn : 3 ≤ n) (D : PDisc V n) (P : Pairing n) (hl : P.leaves.card ≤ 3)
    (hs : P.AllShort) (hpair : ¬ ∃ i, P.π i = Pairing.succ i) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  have hfix : ∀ i, P.π i = i := by
    intro i
    rcases hs i with h | h | h
    · exact h
    · exact absurd ⟨i, h⟩ hpair
    · exfalso
      apply hpair
      refine ⟨P.π i, ?_⟩
      rw [P.invol]
      exact h.symm
  have hcard : n ≤ 3 := by
    have e : P.leaves = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      exact (P.mem_leaves_iff i).2 (Or.inl (hfix i))
    rw [e, Finset.card_univ, Fintype.card_fin] at hl
    exact hl
  refine ⟨L, ?_, ?_⟩
  · show ∀ u ∈ D.Γ.verts \ L.S, (D.Γ.att L.S u).card ≤ 3
    intro u _
    have hsub : D.Γ.att L.S u ⊆ L.sel := by
      intro p hp
      have hpS := D.Γ.att_subset L.S u hp
      rcases (L.mem_S).1 hpS with h | h
      · exact absurd (show D.ω ∈ D.Γ.att L.S u by rw [← h]; exact hp) (L.ω_not_mem_att u)
      · exact h
    have hsel : L.sel.card ≤ n := by
      unfold Linkage.sel
      calc _ ≤ ∑ i, ((L.path i).toFinset).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin n, 1 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [L.path_fixed (hfix i)]
          simp
        _ = n := by simp
    exact (Finset.card_le_card hsub).trans (hsel.trans hcard)
  · intro i hi
    exfalso
    rw [hfix] at hi
    have h1 := congrArg Fin.val hi
    rw [val_finRotate_l3] at h1
    rcases Pairing.mod_succ_cases i.val n i.isLt with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

 
theorem lemma1_three {n : ℕ} (hn : 3 ≤ n) (D : PDisc V n) (P : Pairing n) (hfree : D.NoFree)
    (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) (hs : P.AllShort) (hnp : ∀ i, ¬ P.Peelable i)
    (L : D.Linkage P) : ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  by_cases hpair : ∃ i, P.π i = Pairing.succ i
  swap
  · exact three_self_l3 hn D P hl hs hpair L
  obtain ⟨i0, hi0⟩ := hpair
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k0, hk0⟩ := exists_rot_l3 (⟨m, by omega⟩ : Fin (m + 2)) i0
  apply lemma1_rotate D P k0
  
  have hQm : (P.rotate k0).π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
    rw [Pairing.rotate_π_eq_iff, hk0]
    have e1 : (⟨m + 1, by omega⟩ : Fin (m + 2)) = finRotate (m + 2) ⟨m, by omega⟩ :=
      (Pairing.succ_mk (by omega)).symm
    rw [e1, Pairing.rot_comm, hk0]
    exact hi0
  have hQnc := P.rotate_noncrossing k0 hnc
  have hQl : (P.rotate k0).leaves.card ≤ 3 := by rw [Pairing.rotate_leaves_card]; exact hl
  have hQnp : ∀ i, ¬ (P.rotate k0).Peelable i := by
    intro i h
    rcases h with h | h
    · exact hnp _ (Or.inl ((P.rotate_pairPeel k0 i).1 h))
    · exact hnp _ (Or.inr ((P.rotate_selfPeel k0 i).1 h))
  have hQs := (P.rotate k0).allShort_of_not_peelable hQnc hQl hQnp
  obtain ⟨k, hk1, hk2, hkm, hmk, hv0, hvk⟩ :=
    three_comb_l3 (by omega) (P.rotate k0) hQm hQs hQl hQnp
  obtain ⟨π', hQe, h0', hk'⟩ : ∃ π' : Pairing m, P.rotate k0 = π'.extendLast ∧
      (π'.π ⟨0, by omega⟩ : ℕ) = k - 1 ∧ (π'.π ⟨k, hkm⟩ : ℕ) = m - 1 :=
    ⟨(P.rotate k0).dropPair hQm, dropPair_extendLast_l3 _ hQm,
      ((P.rotate k0).v_mk (by omega)).symm.trans hv0,
      ((P.rotate k0).v_mk (by omega)).symm.trans hvk⟩
  have L1 : (D.rotate k0).Linkage π'.extendLast := hQe ▸ L.rotate k0
  have hm0 : 0 < m := by omega
  have hk1m : k - 1 < m := by omega
  rw [hQe]
  refine peel_ctrlLeaves (by omega) (D.rotate k0) (noFree_rotate D k0 hfree) π' L1 ?_
  intro D' hD' L'
  obtain ⟨P', hT, hC⟩ := l3_blocks hk1 hk2 hkm hmk D' π' h0' hk' hD' L'
  refine ⟨P', hT, hC ⟨m - 1, by omega⟩ (show m - 1 ≠ k - 1 by omega), fun j hj hπ => hC j ?_⟩
  intro e
  have e0 : π'.π ⟨0, hm0⟩ = ⟨k - 1, hk1m⟩ := Fin.ext h0'
  have e1 : π'.π j = ⟨0, hm0⟩ := by
    rw [show j = ⟨k - 1, hk1m⟩ from Fin.ext e]
    have := π'.invol ⟨0, hm0⟩
    rw [e0] at this
    exact this
  rw [hπ] at e1
  have e2 := congrArg Fin.val e1
  rw [val_finRotate_l3, Nat.mod_eq_of_lt hj] at e2
  exact absurd e2 (show (j : ℕ) + 1 ≠ 0 by omega)

end PDisc

end GNW
end Source_DiscLemma1Three
