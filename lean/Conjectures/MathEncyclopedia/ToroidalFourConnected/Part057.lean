import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part006
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part007
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part013
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part049
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part051
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part054
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part055
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part056
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusSixData
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 
structure SixData (τ : M.TorusCoords) where
  n : ℕ
  S : M.VFCurve n
  hS : S.IsSimple
  hn : 1 ≤ n
  A : Finset D
  B : Finset D
  hA : M.IsFamily A
  hB : M.IsFamily B
  a : ℤ × ℤ
  b : ℤ × ℤ
  hAa : ∀ C ∈ M.famCycles A, τ.cls C = a
  hBb : ∀ C ∈ M.famCycles B, τ.cls C = b
  hAk : (M.famCycles A).card = n + 1
  hBk : (M.famCycles B).card = n + 1
  ha : det a (τ.curveCls S) = 1
  hb : det b (τ.curveCls S) = 1
  e : ℤ
  he : 1 ≤ e
  hab : a - b = e • τ.curveCls S

namespace SixData

variable {τ : M.TorusCoords}

 
theorem exists_of (hτ : τ.IsGood) {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple) (hN : 1 ≤ n)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hAk : (M.famCycles A).card = n + 1) (hBk : (M.famCycles B).card = n + 1)
    (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) (τ.curveCls S) = 1)
    (hBc : ∀ C ∈ M.famCycles B, det (τ.cls C) (τ.curveCls S) = 1)
    (hne : τ.cls A ≠ τ.cls B) : Nonempty (SixData τ) := by
  obtain ⟨a, hAa, ha⟩ := sixa_exists_famCycles_cls hτ hA hAk hAc
  obtain ⟨b, hBb, hb⟩ := sixa_exists_famCycles_cls hτ hB hBk hBc
  have hclsA := sixa_cls_eq_card_smul (τ := τ) hA hAa
  have hclsB := sixa_cls_eq_card_smul (τ := τ) hB hBb
  rw [hAk] at hclsA
  rw [hBk] at hclsB
  have hab0 : det (a - b) (τ.curveCls S) = 0 := by
    simp only [det, Prod.fst_sub, Prod.snd_sub] at ha hb ⊢
    linear_combination ha - hb
  have hw := sixa_eq_smul_of_det ha hab0
  have he0 : det a (a - b) ≠ 0 := by
    intro h0
    apply hne
    have hab' : a = b := by
      rw [← sub_eq_zero, hw, h0, zero_smul]
    rw [hclsA, hclsB, hab']
  rcases lt_or_gt_of_ne he0 with hlt | hgt
  · exact ⟨{
      n := n, S := S, hS := hS, hn := hN, A := B, B := A, hA := hB, hB := hA, a := b
      b := a, hAa := hBb, hBb := hAa, hAk := hBk, hBk := hAk, ha := hb, hb := ha
      e := -det a (a - b), he := by omega, hab := by rw [neg_smul, ← hw, neg_sub] }⟩
  · exact ⟨{
      n := n, S := S, hS := hS, hn := hN, A := A, B := B, hA := hA, hB := hB, a := a
      b := b, hAa := hAa, hBb := hBb, hAk := hAk, hBk := hBk, ha := ha, hb := hb
      e := det a (a - b), he := by omega, hab := hw }⟩

variable (E : SixData τ)

theorem cls_A : τ.cls E.A = ((E.n + 1 : ℕ) : ℤ) • E.a := by
  rw [sixa_cls_eq_card_smul E.hA E.hAa, E.hAk]

theorem cls_B : τ.cls E.B = ((E.n + 1 : ℕ) : ℤ) • E.b := by
  rw [sixa_cls_eq_card_smul E.hB E.hBb, E.hBk]

theorem tight_A : ((E.n + 1 : ℕ) : ℤ) = det (τ.cls E.A) (τ.curveCls E.S) := by
  rw [E.cls_A, sixa_det_smul_left, E.ha, mul_one]

theorem tight_B : ((E.n + 1 : ℕ) : ℤ) = det (τ.cls E.B) (τ.curveCls E.S) := by
  rw [E.cls_B, sixa_det_smul_left, E.hb, mul_one]

theorem posCross_A (hτ : τ.IsGood) : PosCross E.S E.A :=
  fun i => sixa_sum_sector_flow_of_tight hτ E.hA E.S E.tight_A i

theorem posCross_B (hτ : τ.IsGood) : PosCross E.S E.B :=
  fun i => sixa_sum_sector_flow_of_tight hτ E.hB E.S E.tight_B i

 
theorem sixd_det_a_b : det E.a E.b = -E.e := by
  have hb' : E.b = E.a - E.e • τ.curveCls E.S := by rw [← E.hab, sub_sub_cancel]
  rw [hb', det_sub_right, det_self, sixa_det_smul_right, E.ha]
  ring

theorem det_cls_A_B : det (τ.cls E.A) (τ.cls E.B) ≠ 0 := by
  rw [E.cls_A, E.cls_B, sixa_det_smul_left, sixa_det_smul_right, E.sixd_det_a_b]
  have he := E.he
  have hN : (0 : ℤ) < ((E.n + 1 : ℕ) : ℤ) := by positivity
  exact mul_ne_zero hN.ne' (mul_ne_zero hN.ne' (by omega))

theorem det_a_a : det (τ.cls E.A) E.a = 0 := by
  rw [E.cls_A, sixa_det_smul_left, det_self, mul_zero]

theorem det_B_a : det (τ.cls E.B) E.a = ((E.n + 1 : ℕ) : ℤ) * E.e := by
  rw [E.cls_B, sixa_det_smul_left, sixa_det_comm, E.sixd_det_a_b, neg_neg]

 
theorem sixd_height_lGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hpos : PosCross E.S C) (k : ℤ) : ψ (τ.lGap E.S k).1 = ψ (τ.lGap E.S 0).1 + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hC.lGap_succ E.hS hpos, ih]; ring
  | pred i ih =>
    have h1 := hC.lGap_succ E.hS hpos (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h1
    linarith

 
theorem exists_heightA (hτ : τ.IsGood) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight E.A ψ ∧ (∀ k, ψ (τ.lGap E.S k).1 = k) ∧
      ∀ k, ψ (τ.rGap E.S E.a k).1 = k := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ E.A E.hA.balanced
  have hH : τ.IsHeight E.A h := ⟨hrot, hsh⟩
  have hL := E.sixd_height_lGap hH (E.posCross_A hτ)
  refine ⟨fun F => h F + -h (τ.lGap E.S 0).1, hH.add_const _, fun k => ?_, fun k => ?_⟩
  · show h (τ.lGap E.S k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hL k]; ring
  · show h (τ.rGap E.S E.a k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hH.rGap (S := E.S) E.a k, hL k, E.det_a_a]; ring

 
theorem exists_heightB (hτ : τ.IsGood) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight E.B ψ ∧ (∀ k, ψ (τ.lGap E.S k).1 = k) ∧
      ∀ k, ψ (τ.rGap E.S E.a k).1 = k + ((E.n + 1 : ℕ) : ℤ) * E.e := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ E.B E.hB.balanced
  have hH : τ.IsHeight E.B h := ⟨hrot, hsh⟩
  have hL := E.sixd_height_lGap hH (E.posCross_B hτ)
  refine ⟨fun F => h F + -h (τ.lGap E.S 0).1, hH.add_const _, fun k => ?_, fun k => ?_⟩
  · show h (τ.lGap E.S k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hL k]; ring
  · show h (τ.rGap E.S E.a k).1 + -h (τ.lGap E.S 0).1 = k + ((E.n + 1 : ℕ) : ℤ) * E.e
    rw [hH.rGap (S := E.S) E.a k, hL k, E.det_B_a]; ring

 
theorem inStrip_rGap (hτ : τ.IsGood) (k : ℤ) : τ.InStrip E.S (τ.rGap E.S E.a k) :=
  InStripD.inStrip E.hS (srg_inStripD_rGap hτ E.hS E.hA E.tight_A E.hAa E.ha k)

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixData

section Source_TorusTightCurve
open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

 
theorem exists_curve : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y :=
  T.exists_curve_pf

 

theorem exists_curve_X : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
    (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
    (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) :=
  T.exists_curve_X_pf

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusTightCurve

section Source_PlanarTutte
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 

 
def adjInGraph (A : Set V) : SimpleGraph V where
  Adj := P.adjIn A
  symm := ⟨fun _ _ h => ⟨P.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => P.adj_irrefl a h.1⟩

lemma adjInGraph_support_mem {A : Set V} {a b : V} (p : (P.adjInGraph A).Walk a b) (ha : a ∈ A) :
    ∀ z ∈ p.support, z ∈ A := by
  induction p with
  | nil =>
    intro z hz
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | cons h p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih h.2.2 z hz

 
theorem pathFT_of_reachIn {A : Set V} (hA : ∀ z ∈ A, z ∈ P.verts) {u v : V} (hu : u ∈ A)
    (h : P.ReachIn A u v) : ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∈ A := by
  have hr : (P.adjInGraph A).Reachable u v := by
    rw [SimpleGraph.reachable_iff_reflTransGen]; exact h
  obtain ⟨p⟩ := hr
  have hmem := P.adjInGraph_support_mem p.bypass hu
  refine ⟨p.bypass.support, ⟨⟨p.bypass.support_ne_nil, ?_, ?_, fun z hz => hA z (hmem z hz)⟩, ?_, ?_⟩,
    hmem⟩
  · exact p.bypass.isChain_adj_support.imp (fun _ _ h => h.1)
  · exact (SimpleGraph.Walk.isPath_def _).1 p.bypass_isPath
  · rw [List.head?_eq_some_head p.bypass.support_ne_nil, SimpleGraph.Walk.head_support]
  · rw [List.getLast?_eq_some_getLast p.bypass.support_ne_nil, SimpleGraph.Walk.getLast_support]

 
theorem pathFT_avoid {Z : Finset V} (hc : (P.deleteVerts Z).Connected) {u v : V}
    (hu : u ∈ P.verts) (hv : v ∈ P.verts) (huZ : u ∉ Z) (hvZ : v ∉ Z) :
    ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∉ Z := by
  have hu' : u ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hu, huZ⟩
  have hv' : v ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hv, hvZ⟩
  obtain ⟨l, ⟨⟨hne, hch, hnd, hvs⟩, hh, hl⟩, -⟩ :=
    (P.deleteVerts Z).pathFT_of_reachIn (A := ↑(P.deleteVerts Z).verts) (fun z hz => hz) hu'
      (hc u hu' v hv')
  have hvs' : ∀ z ∈ l, z ∈ P.verts \ Z := hvs
  refine ⟨l, ⟨⟨hne, hch.imp (fun _ _ h => h.1), hnd, fun z hz => (Finset.mem_sdiff.1 (hvs' z hz)).1⟩,
    hh, hl⟩, fun z hz => (Finset.mem_sdiff.1 (hvs' z hz)).2⟩

 
lemma isPathFT_pair {x y : V} (h : P.adj x y) : P.IsPathFT [x, y] x y := by
  refine ⟨⟨List.cons_ne_nil _ _, List.isChain_pair.2 h, ?_, ?_⟩, rfl, rfl⟩
  · simp [P.adj_ne h]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact P.adj_mem h
    · exact P.adj_mem' h

 
lemma dartSeq_adj_of_adj {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)

 

 
theorem exists_adj_not_mem_of_kconn {k : ℕ} (hk : P.KConnected k) {Z : Finset V} (hZ : Z.card < k)
    {x : V} (hx : x ∈ P.verts) (hxZ : x ∉ Z) : ∃ w, P.adj x w ∧ w ∉ Z := by
  have hcard : (insert x Z).card < P.verts.card := by
    have := Finset.card_insert_le x Z
    have := hk.1
    omega
  obtain ⟨w0, hw0, hw0'⟩ : ∃ w0 ∈ P.verts, w0 ∉ insert x Z := by
    by_contra hcon
    have hsub : P.verts ⊆ insert x Z := fun w hw => by
      by_contra h; exact hcon ⟨w, hw, h⟩
    have := Finset.card_le_card hsub
    omega
  rw [Finset.mem_insert, not_or] at hw0'
  have hx' : x ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hx, hxZ⟩
  have hw' : w0 ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hw0, hw0'.2⟩
  rcases Relation.ReflTransGen.cases_head (hk.2 Z hZ x hx' w0 hw') with h | ⟨c, hc, -⟩
  · exact absurd h.symm hw0'.1
  · exact ⟨c, hc.1.1, hc.1.2.2⟩

 
theorem twoConnected_of_kconn {k : ℕ} (hk : P.KConnected k) (hk2 : 2 ≤ k) : P.TwoConnected := by
  refine ⟨by have := hk.1; omega, ?_, fun z _ => hk.2 {z} (by rw [Finset.card_singleton]; omega)⟩
  intro u hu v hv
  have hu' : u ∈ (P.deleteVerts ∅).verts := Finset.mem_sdiff.2 ⟨hu, Finset.notMem_empty u⟩
  have hv' : v ∈ (P.deleteVerts ∅).verts := Finset.mem_sdiff.2 ⟨hv, Finset.notMem_empty v⟩
  refine Relation.ReflTransGen.mono ?_ _ _ (hk.2 ∅ (by rw [Finset.card_empty]; omega) u hu' v hv')
  intro a b hab
  have ha : a ∈ P.verts \ ∅ := hab.2.1
  have hb : b ∈ P.verts \ ∅ := hab.2.2
  exact ⟨hab.1.1, (Finset.mem_sdiff.1 ha).1, (Finset.mem_sdiff.1 hb).1⟩

lemma rot_iterate_of_rot_rot {x y : V} (h : P.rot x (P.rot x y) = y) (n : ℕ) :
    (P.rot x)^[n] y = y ∨ (P.rot x)^[n] y = P.rot x y := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h' | h'
    · right; rw [h']
    · left; rw [h', h]

 
theorem rot_ne_of_kconn {k : ℕ} (hk : P.KConnected k) (hk3 : 3 ≤ k) {x y : V} (hx : x ∈ P.verts)
    (hxy : P.adj x y) : P.rot x y ≠ y ∧ P.rot x (P.rot x y) ≠ y := by
  have hxy' : x ≠ y := P.adj_ne hxy
  have hxr : x ≠ P.rot x y := P.adj_ne (P.rot_adj hxy)
  constructor
  · intro h
    obtain ⟨w, hw, hwZ⟩ := P.exists_adj_not_mem_of_kconn hk (Z := {y}) (by rw [Finset.card_singleton]; omega) hx
      (by simpa using hxy')
    have hit : ∀ m, (P.rot x)^[m] y = y := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, h]
    obtain ⟨n, hn⟩ := P.rot_orbit hxy hw
    rw [hit] at hn
    exact hwZ (by simp [hn])
  · intro h
    have hZ : ({y, P.rot x y} : Finset V).card < k := by
      have := Finset.card_insert_le y {P.rot x y}
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨w, hw, hwZ⟩ := P.exists_adj_not_mem_of_kconn hk hZ hx (by simp [hxy', hxr])
    obtain ⟨n, hn⟩ := P.rot_orbit hxy hw
    rcases P.rot_iterate_of_rot_rot h n with h' | h'
    · exact hwZ (by simp [← hn, h'])
    · exact hwZ (by simp [← hn, h'])

 

 
lemma faceCycle_backPath {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (hn : 4 ≤ n) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 1) ∧
      UsesEdge l (P.faceSeq u0 v0 2) (P.faceSeq u0 v0 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨h0, -, hper, hinj⟩ := hC
  set c := P.faceSeq u0 v0 with hcdef
  have hcadj : ∀ t, P.adj (c t) (c (t + 1)) := P.adj_faceSeq h0
  have hcn : c (k + 4) = c 0 := by
    show (P.dartSeq u0 v0 (k + 4)).1 = (P.dartSeq u0 v0 0).1
    rw [hper]; rfl
  have hchain : ∀ m s, (List.range' s m).IsChain (fun a b => P.adj (c a) (c b)) := by
    intro m
    induction m with
    | zero => intro s; exact List.IsChain.nil
    | succ m ih =>
      intro s
      cases m with
      | zero => exact List.isChain_singleton _
      | succ m => exact List.isChain_cons_cons.2 ⟨hcadj s, ih (s + 1)⟩
  set F := (List.range' 1 (k + 4)).map c with hF
  have hFpath : P.IsPathFT F (c 1) (c 0) := by
    refine ⟨⟨by simp [hF], ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hF, List.isChain_map]; exact hchain _ _
    · rw [hF, List.nodup_map_iff_inj_on List.nodup_range']
      intro x hx y hy e
      rw [List.mem_range'_1] at hx hy
      rcases Nat.lt_or_ge x (k + 4) with h1 | h1 <;> rcases Nat.lt_or_ge y (k + 4) with h2 | h2
      · exact hinj x y h1 h2 e
      · have hy' : y = k + 4 := by omega
        rw [hy', hcn] at e
        have := hinj x 0 h1 (by omega) e; omega
      · have hx' : x = k + 4 := by omega
        rw [hx', hcn] at e
        have := hinj 0 y (by omega) h2 e; omega
      · omega
    · intro z hz
      rw [hF, List.mem_map] at hz
      obtain ⟨t, -, rfl⟩ := hz
      exact P.adj_mem (hcadj t)
    · rw [hF]; rfl
    · rw [hF, List.getLast?_map, List.getLast?_range', if_neg (by omega)]
      show some (c (1 + (k + 4) - 1)) = some (c 0)
      rw [show 1 + (k + 4) - 1 = k + 4 by omega, hcn]
  refine ⟨F.reverse, hFpath.reverse, usesEdge_reverse.2 (Or.inl ⟨[c 1], ?_, ?_⟩)⟩
  · exact List.map c (List.range' 4 (k + 1))
  · rw [hF]; rfl

 

lemma tuttePath_of_faceCycle4 {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (hn : 4 ≤ n) :
    ∃ T, P.IsPathFT T (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 1) ∧ P.IsTutte T.toFinset ∧
      ∀ t, t < 4 → P.faceSeq u0 v0 t ∈ T := by
  obtain ⟨l, hl, hle⟩ := P.faceCycle_backPath hC hn
  have h01 : P.faceSeq u0 v0 0 ≠ P.faceSeq u0 v0 1 := fun e => by
    have := hC.2.2.2 0 1 (by omega) (by omega) e; omega
  obtain ⟨T, hT, hTe, hTt, -⟩ := P.ozeki_I hC.1 ⟨0, rfl⟩ (P.adj_mem' (P.adj_faceSeq hC.1 0))
    ⟨1, rfl⟩ h01 ⟨2, rfl⟩ ⟨l, hl, hle⟩
  refine ⟨T, hT, hTt, fun t ht => ?_⟩
  interval_cases t
  · exact hT.first_mem
  · exact hT.last_mem
  · exact hTe.mem_left
  · exact hTe.mem_right

 
lemma hamPath_finish (h4 : P.KConnected 4) {T : List V} {x y : V} (hT : P.IsPathFT T x y)
    (hyx : P.adj y x) (hTt : P.IsTutte T.toFinset) {a b c d : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hd : d ∈ T) :
    ∃ T : List V, ∃ x y, P.IsPathFT T x y ∧ P.adj y x ∧ T.toFinset = P.verts ∧
      P.verts.card ≤ T.length := by
  have hsub : ({a, b, c, d} : Finset V) ⊆ T.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
    all_goals simp [hab, hac, had, hbc, hbd]
  have hTall := P.tutte_four_connected_all h4 (S := T.toFinset)
    (fun z hz => hT.mem_verts (List.mem_toFinset.1 hz))
    (by rw [← hcard4]; exact Finset.card_le_card hsub) hTt
  refine ⟨T, x, y, hT, hyx, hTall, ?_⟩
  rw [← hTall]; exact List.toFinset_card_le T

 

 
lemma subRot_first {K : V → V → Prop} {v u : V} (h : K v (P.rot v u)) :
    P.subRot K v u = P.rot v u := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨1, Nat.one_pos, by simpa using h⟩
  unfold subRot
  rw [dif_pos hex]
  have : Nat.find hex = 1 :=
    le_antisymm (Nat.find_min' hex ⟨Nat.one_pos, by simpa using h⟩) (Nat.find_spec hex).1
  rw [this]; rfl

 
lemma subRot_second {K : V → V → Prop} {v u : V} (h1 : ¬ K v (P.rot v u))
    (h2 : K v (P.rot v (P.rot v u))) : P.subRot K v u = P.rot v (P.rot v u) := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨2, by norm_num, by simpa using h2⟩
  unfold subRot
  rw [dif_pos hex]
  have hs := Nat.find_spec hex
  have hle : Nat.find hex ≤ 2 := Nat.find_min' hex ⟨by norm_num, by simpa using h2⟩
  have : Nat.find hex = 2 := by
    by_contra hne
    have h1' : Nat.find hex = 1 := by omega
    rw [h1'] at hs
    exact h1 (by simpa using hs.2)
  rw [this]; rfl

 
lemma deleteEdge_adjIn_eq {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) :
    (P.deleteEdge a b).adjIn ↑(P.verts \ S) = P.adjIn ↑(P.verts \ S) := by
  ext x y
  unfold adjIn
  constructor
  · rintro ⟨h, hx, hy⟩; exact ⟨h.1, hx, hy⟩
  · rintro ⟨h, hx, hy⟩
    refine ⟨⟨h, ?_⟩, hx, hy⟩
    have hxS : x ∉ S := (Finset.mem_sdiff.1 hx).2
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact hxS ha
    · exact hxS hb

lemma deleteEdge_comp_eq {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) (u : V) :
    (P.deleteEdge a b).comp S u = P.comp S u := by
  ext w
  rw [mem_comp, mem_comp]
  have hv : (P.deleteEdge a b).verts = P.verts := rfl
  rw [hv]
  unfold ReachIn
  rw [P.deleteEdge_adjIn_eq ha hb]

lemma deleteEdge_att_eq {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) (u : V) :
    (P.deleteEdge a b).att S u = P.att S u := by
  ext p
  rw [mem_att, mem_att, P.deleteEdge_comp_eq ha hb]
  constructor
  · rintro ⟨hp, w, hw, h⟩; exact ⟨hp, w, hw, h.1⟩
  · rintro ⟨hp, w, hw, h⟩
    refine ⟨hp, w, hw, h, ?_⟩
    have hwS := P.not_mem_of_mem_comp hw
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact hwS ha
    · exact hwS hb

 
lemma isTutte_of_deleteEdge {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S)
    (h : (P.deleteEdge a b).IsTutte S) : P.IsTutte S := by
  intro u hu
  have := h u hu
  rwa [P.deleteEdge_att_eq ha hb] at this

 

 
theorem exists_hamPath_of_kconn4 (h4 : P.KConnected 4) :
    ∃ T : List V, ∃ x y, P.IsPathFT T x y ∧ P.adj y x ∧ T.toFinset = P.verts ∧
      P.verts.card ≤ T.length := by
  have h2 := P.twoConnected_of_kconn h4 (by norm_num)
  by_cases hbig : ∃ u v n, P.IsFaceCycle u v n ∧ 4 ≤ n
  · 
    obtain ⟨u, v, n, hC, hn⟩ := hbig
    obtain ⟨T, hT, hTt, hTm⟩ := P.tuttePath_of_faceCycle4 hC hn
    have hne : ∀ i j, i < 4 → j < 4 → i ≠ j → P.faceSeq u v i ≠ P.faceSeq u v j :=
      fun i j hi hj hij e => hij (hC.2.2.2 i j (by omega) (by omega) e)
    exact P.hamPath_finish h4 hT (P.adj_symm (P.adj_faceSeq hC.1 0)) hTt
      (hne 0 1 (by omega) (by omega) (by omega)) (hne 0 2 (by omega) (by omega) (by omega))
      (hne 0 3 (by omega) (by omega) (by omega)) (hne 1 2 (by omega) (by omega) (by omega))
      (hne 1 3 (by omega) (by omega) (by omega)) (hne 2 3 (by omega) (by omega) (by omega))
      (hTm 0 (by omega)) (hTm 1 (by omega)) (hTm 2 (by omega)) (hTm 3 (by omega))
  · 
    push Not at hbig
    obtain ⟨u, hu⟩ : ∃ x, x ∈ P.verts := Finset.card_pos.1 (by have := h4.1; omega)
    obtain ⟨v, huv, -⟩ :=
      P.exists_adj_not_mem_of_kconn h4 (Z := ∅) (by simp) hu (Finset.notMem_empty u)
    obtain ⟨n1, hC1⟩ := P.twoConnected_faceCycle h2 huv
    obtain ⟨n2, hC2⟩ := P.twoConnected_faceCycle h2 (P.adj_symm huv)
    have hn1 : n1 = 3 := by have := hbig _ _ _ hC1; have := hC1.2.1; omega
    have hn2 : n2 = 3 := by have := hbig _ _ _ hC2; have := hC2.2.1; omega
    have hper1 := hC1.2.2.1
    have hper2 := hC2.2.2.1
    rw [hn1] at hper1
    rw [hn2] at hper2
    
    generalize hw : P.rot v u = w at hper1
    generalize hz : P.rot u v = z at hper2
    have hd1 : P.dartSeq u v 3 = (P.rot w v, P.rot (P.rot w v) w) := by
      show (P.rot (P.rot v u) v, P.rot (P.rot (P.rot v u) v) (P.rot v u)) = _
      rw [hw]
    have hd2 : P.dartSeq v u 3 = (P.rot z u, P.rot (P.rot z u) z) := by
      show (P.rot (P.rot u v) u, P.rot (P.rot (P.rot u v) u) (P.rot u v)) = _
      rw [hz]
    rw [hd1, Prod.mk.injEq] at hper1
    rw [hd2, Prod.mk.injEq] at hper2
    obtain ⟨hwv, hwv2⟩ := hper1
    obtain ⟨hzu, hzu2⟩ := hper2
    rw [hwv] at hwv2
    rw [hzu] at hzu2
    
    have hvw : P.adj v w := by rw [← hw]; exact P.rot_adj (P.adj_symm huv)
    have hwu : P.adj w u := by rw [← hwv]; exact P.rot_adj (P.adj_symm hvw)
    have huz : P.adj u z := by rw [← hz]; exact P.rot_adj huv
    have hzv : P.adj z v := by rw [← hzu]; exact P.rot_adj (P.adj_symm huz)
    have huv' : u ≠ v := P.adj_ne huv
    have hwu' : w ≠ u := P.adj_ne hwu
    have hvw' : v ≠ w := P.adj_ne hvw
    have huz' : u ≠ z := P.adj_ne huz
    have hzv' : z ≠ v := P.adj_ne hzv
    have hwz : w ≠ z := by
      intro e
      have hdeg := (P.rot_ne_of_kconn h4 (by norm_num) hu huv).2
      rw [hz, ← e, hwv2] at hdeg
      exact hdeg rfl
    
    set K' : V → V → Prop := fun p q => P.adj p q ∧ ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u))
      with hK'
    have hrot : ∀ p q, (P.deleteEdge u v).rot p q = P.subRot K' p q := fun _ _ => rfl
    have nKuv : ¬ K' u v := fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
    have nKvu : ¬ K' v u := fun h => h.2 (Or.inr ⟨rfl, rfl⟩)
    have Kwu : K' w u := ⟨hwu, by
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hwu' h
      · exact hvw' h.symm⟩
    have Kuz : K' u z := ⟨huz, by
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hzv' h
      · exact huv' h⟩
    have Kzv : K' z v := ⟨hzv, by
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact huz' h.symm
      · exact hzv' h⟩
    have Kvw : K' v w := ⟨hvw, by
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact huv' h.symm
      · exact hwu' h⟩
    have r1 : (P.deleteEdge u v).rot u w = z := by
      rw [hrot, P.subRot_second (by rw [hwv2]; exact nKuv) (by rw [hwv2, hz]; exact Kuz), hwv2, hz]
    have r2 : (P.deleteEdge u v).rot z u = v := by
      rw [hrot, P.subRot_first (by rw [hzu]; exact Kzv), hzu]
    have r3 : (P.deleteEdge u v).rot v z = w := by
      rw [hrot, P.subRot_second (by rw [hzu2]; exact nKvu) (by rw [hzu2, hw]; exact Kvw), hzu2, hw]
    have r4 : (P.deleteEdge u v).rot w v = u := by
      rw [hrot, P.subRot_first (by rw [hwv]; exact Kwu), hwv]
    have e1 : (P.deleteEdge u v).dartSeq w u 1 = (u, z) := by
      rw [dartSeq_succ]; dsimp only [dartSeq]; rw [r1]
    have e2 : (P.deleteEdge u v).dartSeq w u 2 = (z, v) := by
      rw [dartSeq_succ, e1]; dsimp only; rw [r2]
    have e3 : (P.deleteEdge u v).dartSeq w u 3 = (v, w) := by
      rw [dartSeq_succ, e2]; dsimp only; rw [r3]
    have e4 : (P.deleteEdge u v).dartSeq w u 4 = (w, u) := by
      rw [dartSeq_succ, e3]; dsimp only; rw [r4]
    have f0 : (P.deleteEdge u v).faceSeq w u 0 = w := rfl
    have f1 : (P.deleteEdge u v).faceSeq w u 1 = u := by
      show ((P.deleteEdge u v).dartSeq w u 1).1 = u; rw [e1]
    have f2 : (P.deleteEdge u v).faceSeq w u 2 = z := by
      show ((P.deleteEdge u v).dartSeq w u 2).1 = z; rw [e2]
    have f3 : (P.deleteEdge u v).faceSeq w u 3 = v := by
      show ((P.deleteEdge u v).dartSeq w u 3).1 = v; rw [e3]
    have hCQ : (P.deleteEdge u v).IsFaceCycle w u 4 := by
      refine ⟨Kwu, by norm_num, e4, ?_⟩
      intro i j hi hj e
      interval_cases i <;> interval_cases j <;> simp only [f0, f1, f2, f3] at e <;>
        first
        | rfl
        | exact (hwu' e).elim | exact (hwu' e.symm).elim
        | exact (hwz e).elim | exact (hwz e.symm).elim
        | exact (hvw' e).elim | exact (hvw' e.symm).elim
        | exact (huz' e).elim | exact (huz' e.symm).elim
        | exact (huv' e).elim | exact (huv' e.symm).elim
        | exact (hzv' e).elim | exact (hzv' e.symm).elim
    obtain ⟨T, hT, hTt, hTm⟩ := (P.deleteEdge u v).tuttePath_of_faceCycle4 hCQ le_rfl
    rw [f0, f1] at hT
    have hwT := hTm 0 (by omega)
    have huT := hTm 1 (by omega)
    have hzT := hTm 2 (by omega)
    have hvT := hTm 3 (by omega)
    rw [f0] at hwT
    rw [f1] at huT
    rw [f2] at hzT
    rw [f3] at hvT
    have hTP := ((P.deleteEdge_isPathFT_iff u v).1 hT).1
    have hTtP := P.isTutte_of_deleteEdge (List.mem_toFinset.2 huT) (List.mem_toFinset.2 hvT) hTt
    exact P.hamPath_finish h4 hTP (P.adj_symm hwu) hTtP hwu' hwz hvw'.symm huz' huv' hzv'
      hwT huT hzT hvT

 
theorem kconn_of_isKVertexConnected [Fintype V] {G : SimpleGraph V} (hv : P.verts = Finset.univ)
    (ha : ∀ u v, P.adj u v ↔ G.Adj u v) {k : ℕ} (hk : G.IsKVertexConnected k) :
    P.KConnected k := by
  obtain ⟨hcard, hconn⟩ := hk
  refine ⟨?_, ?_⟩
  · rw [hv, Finset.card_univ]
    rw [ENat.card_eq_coe_fintype_card] at hcard
    exact_mod_cast hcard
  · intro Z hZ u hu v hv'
    have hS : (↑Z : Set V).encard < k := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hZ
    have hc := hconn (↑Z) hS
    have hu2 : u ∈ P.verts \ Z := hu
    have hv2 : v ∈ P.verts \ Z := hv'
    have huZ : u ∈ (↑Z : Set V)ᶜ := (Finset.mem_sdiff.1 hu2).2
    have hvZ : v ∈ (↑Z : Set V)ᶜ := (Finset.mem_sdiff.1 hv2).2
    have hr := hc.preconnected ⟨u, huZ⟩ ⟨v, hvZ⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    refine Relation.ReflTransGen.lift Subtype.val ?_ _ _ hr
    intro a b hab
    have hmem : ∀ c : ((↑Z : Set V)ᶜ : Set V), (c : V) ∈ P.verts \ Z := fun c =>
      Finset.mem_sdiff.2 ⟨by rw [hv]; exact Finset.mem_univ _, c.2⟩
    exact ⟨⟨(ha _ _).2 hab, a.2, b.2⟩, hmem a, hmem b⟩

end PGraph

 
theorem walk_edge_not_mem_of_isPath {W : Type*} {G : SimpleGraph W} {a b : W} (p : G.Walk a b)
    (hp : p.IsPath) (hl : 2 ≤ p.length) : s(b, a) ∉ p.edges := by
  cases p with
  | nil => simp at hl
  | @cons _ c _ h p' =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (he | he)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact h.ne rfl
      · have h0 := SimpleGraph.Walk.nil_iff_length_eq.1 (SimpleGraph.Walk.isPath_iff_nil.1 hp.1)
        rw [SimpleGraph.Walk.length_cons, h0] at hl
        omega
    · exact hp.2 (p'.snd_mem_support_of_mem_edges he)

 
theorem tutte_hamiltonian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h4 : G.IsKVertexConnected 4) (hp : G.IsPlanar) : G.IsHamiltonian := by
  obtain ⟨P, hv, ha⟩ := pgraph_of_planar G hp
  have hk := P.kconn_of_isKVertexConnected hv ha h4
  obtain ⟨T, x, y, ⟨⟨hne, hch, hnd, -⟩, hhd, hlt⟩, hyx, hall, hlen'⟩ := P.exists_hamPath_of_kconn4 hk
  intro _
  have hchG : T.IsChain G.Adj := hch.imp (fun a b h => (ha a b).1 h)
  have hhead : T.head hne = x := by
    rw [List.head?_eq_some_head hne] at hhd; exact Option.some.inj hhd
  have hlast : T.getLast hne = y := by
    rw [List.getLast?_eq_some_getLast hne] at hlt; exact Option.some.inj hlt
  let W := SimpleGraph.Walk.ofSupport T hne hchG
  have hGyx : G.Adj (T.getLast hne) (T.head hne) := by
    rw [hhead, hlast]; exact (ha y x).1 hyx
  have hmem : ∀ v, v ∈ T := fun v => by
    have h1 : v ∈ P.verts := by rw [hv]; simp
    rw [← hall] at h1
    simpa using h1
  have hlen : 4 < T.length := by
    have := hk.1
    omega
  refine ⟨T.getLast hne, SimpleGraph.Walk.cons hGyx W, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  have hWp : W.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]; exact hnd
  refine ⟨?_, fun v => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hWp, walk_edge_not_mem_of_isPath W hWp ?_⟩
    rw [SimpleGraph.Walk.length_ofSupport]; omega
  · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_ofSupport]
    exact List.mem_cons_of_mem _ (hmem v)

end GNW
end Source_PlanarTutte
