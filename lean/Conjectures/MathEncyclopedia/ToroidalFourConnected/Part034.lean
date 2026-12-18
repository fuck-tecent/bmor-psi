import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part007
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part014
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part015
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part016
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part027
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part028
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusTightLiftPf
open Equiv Function
open Fin.NatCast

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

 
private lemma liftPf_ivt (a : ℕ → ℤ) (ha : ∀ k, a (k + 1) ≤ a k + 1) (u : ℤ) (h0 : a 0 ≤ u) :
    ∀ m, u < a m → ∃ k < m, a k = u ∧ a (k + 1) = a k + 1 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro h
    by_cases hm : u < a m
    · obtain ⟨k, hk, h1, h2⟩ := ih hm
      exact ⟨k, by omega, h1, h2⟩
    · have := ha m
      exact ⟨m, by omega, by omega, by omega⟩

private lemma liftPf_det_smul (x y : ℤ × ℤ) (s : ℤ) : det x (s • y) = s * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

 
theorem exists_lev_pf (v : ℤ) : ∃ o ∈ T.A, ∃ z : ℤ × ℤ, T.lev o z = v := by
  obtain ⟨n, S, hS⟩ := T.hsurj
  have hN : 0 < det (τ.cls T.A) T.Y := T.hN
  
  obtain ⟨inN, hinN⟩ : ∃ f : ℕ → D, ∀ k, f k = S.inC (k : Fin (n + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨outN, houtN⟩ : ∃ f : ℕ → D, ∀ k, f k = S.outC (k : Fin (n + 1)) := ⟨_, fun _ => rfl⟩
  
  obtain ⟨z, hz⟩ : ∃ f : ℕ → ℤ × ℤ, ∀ k, f k = ∑ j ∈ Finset.range k,
      (T.G (M.σ (inN (j + 1))) - T.G (M.σ (outN j))) := ⟨_, fun _ => rfl⟩
  have hz0 : z 0 = 0 := by rw [hz]; simp
  have hzs : ∀ k, z (k + 1) = z k + (T.G (M.σ (inN (k + 1))) - T.G (M.σ (outN k))) := by
    intro k; rw [hz, hz, Finset.sum_range_succ]
  have hzY : z (n + 1) = T.Y := by
    rw [← hS, τ.curveCls_eq_sumG S T.hG, hz, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hinN, houtN, Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]
  have hin0 : inN (n + 1) = inN 0 := by
    rw [hinN, hinN, Fin.natCast_self, Nat.cast_zero]
  have hvert : ∀ k, M.vert (inN k) = M.vert (outN k) := fun k => by
    rw [hinN, houtN]; exact (M.vert_eq_iff _ _).2 (S.same_vertex _)
  have hface : ∀ k, T.H (outN k, z k) = T.H (inN (k + 1), z (k + 1)) := by
    intro k
    apply T.H_face
    · have h := S.same_face (k : Fin (n + 1))
      rw [hinN, houtN, Nat.cast_succ]
      exact h
    · rw [hzs]; abel
  
  obtain ⟨a, ha⟩ : ∃ f : ℕ → ℤ, ∀ k, f k = T.H (inN k, z k) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ k, a (k + 1) ≤ a k + 1 := by
    intro k
    rw [ha, ha, ← hface]
    exact (T.H_step (hvert k) (z k)).1
  have hrise : ∀ k, a (k + 1) = a k + 1 → ∃ o ∈ T.A, T.lev o (z k) = a k := by
    intro k hk
    rw [ha, ha, ← hface] at hk
    obtain ⟨o, ho, -, he⟩ := (T.H_step (hvert k) (z k)).2 hk
    exact ⟨o, ho, by rw [ha, he]⟩
  have hwrap : a (n + 1) = a 0 + det (τ.cls T.A) T.Y := by
    rw [ha, ha, hin0, hzY, hz0, ← T.H_shift, zero_add]
  
  have hall : ∀ u, a 0 ≤ u → u < a 0 + det (τ.cls T.A) T.Y →
      ∃ o ∈ T.A, ∃ w : ℤ × ℤ, T.lev o w = u := by
    intro u h0 h1
    obtain ⟨k, -, hk1, hk2⟩ := liftPf_ivt a hstep u h0 (n + 1) (by rw [hwrap]; exact h1)
    obtain ⟨o, ho, hl⟩ := hrise k hk2
    exact ⟨o, ho, z k, hl.trans hk1⟩
  
  have hr0 := Int.emod_nonneg (v - a 0) hN.ne'
  have hr1 := Int.emod_lt_of_pos (v - a 0) hN
  obtain ⟨o, ho, w, hw⟩ := hall (a 0 + (v - a 0) % det (τ.cls T.A) T.Y)
    (by linarith) (by linarith)
  refine ⟨o, ho, w + ((v - a 0) / det (τ.cls T.A) T.Y) • T.Y, ?_⟩
  rw [T.lev_shift, liftPf_det_smul, hw]
  have := Int.emod_def (v - a 0) (det (τ.cls T.A) T.Y)
  linear_combination this

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusTightLiftPf

section Source_TorusFiveShortSimple
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

theorem fs_lattice {Y XA XB Z₁ Z₂ : ℤ × ℤ} (hΔp : Lattice.Primitive (XA - XB))
    (hΔ : det (XA - XB) Y = 1) (hle : det XA Y ≤ det XA (XA - XB)) {c₁ c₂ : ℤ}
    (hc : c₁ + c₂ ≤ det XA Y) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hA₁ : det XA Z₁ ≤ c₁)
    (hA₂ : det XA Z₂ ≤ c₂) (hB₁ : det XB Z₁ ≤ c₁) (hB₂ : det XB Z₂ ≤ c₂) (hZ : Z₁ + Z₂ = Y) :
    False := by
  have eA : det XA Y = det XA Z₁ + det XA Z₂ := by rw [← hZ, det_add_right]
  have eΔ : det (XA - XB) Y = det (XA - XB) Z₁ + det (XA - XB) Z₂ := by rw [← hZ, det_add_right]
  have a1 : det XA Z₁ = c₁ := by linarith
  have a2 : det XA Z₂ = c₂ := by linarith
  have d1 : 0 ≤ det (XA - XB) Z₁ := by rw [tdet_sub_left]; linarith
  have d2 : 0 ≤ det (XA - XB) Z₂ := by rw [tdet_sub_left]; linarith
  have key : ∀ Z : ℤ × ℤ, det (XA - XB) Z = 0 → 1 ≤ det XA Z → det XA Y ≤ det XA Z := by
    intro Z hZ0 h1
    obtain ⟨t, rfl⟩ := Lattice.eq_smul_of_det_eq_zero hΔp (V := Z) (by
      simp only [Lattice.det]
      simp only [det] at hZ0
      linarith)
    have e : det XA (t • (XA - XB)) = t * det XA (XA - XB) := by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e] at h1 ⊢
    have hpos : 0 < det XA (XA - XB) := by linarith
    have ht : 1 ≤ t := by
      by_contra h
      push_neg at h
      nlinarith
    nlinarith
  rcases (show det (XA - XB) Z₁ = 0 ∨ det (XA - XB) Z₂ = 0 by omega) with h | h
  · have := key Z₁ h (by linarith)
    linarith
  · have := key Z₂ h (by linarith)
    linarith

theorem fs_split (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hΔp : Lattice.Primitive (XA - XB)) (hΔ : det (XA - XB) Y = 1)
    (hle : det XA Y ≤ det XA (XA - XB)) {n : ℕ} (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m)
    {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    (l₁ l₂ : List (D × D)) (F₁ F₂ : M.Face) (h₁ : tspChain M F₁ l₁ F₁)
    (h₂ : tspChain M F₂ l₂ F₂)
    (hsc₁ : ∀ p ∈ l₁, M.σ.SameCycle p.1 p.2) (hsc₂ : ∀ p ∈ l₂, M.σ.SameCycle p.1 p.2)
    (hlen : l₁.length + l₂.length = n + 1) (hpos₁ : 1 ≤ l₁.length) (hpos₂ : 1 ≤ l₂.length)
    (hsum : (l₁.map (tspK M G)).sum + (l₂.map (tspK M G)).sum = Y) : False := by
  rcases tsp_curve_or_zero τ hG l₁ F₁ h₁ hsc₁ with z₁ | ⟨m₁, hm₁, S₁, hS₁⟩ <;>
    rcases tsp_curve_or_zero τ hG l₂ F₂ h₂ hsc₂ with z₂ | ⟨m₂, hm₂, S₂, hS₂⟩
  · exact hY.ne_zero (by rw [← hsum, z₁, z₂, add_zero])
  · have := hmin m₂ S₂ (by rw [hS₂, ← hsum, z₁, zero_add])
    omega
  · have := hmin m₁ S₁ (by rw [hS₁, ← hsum, z₂, add_zero])
    omega
  · refine fs_lattice hΔp hΔ hle (c₁ := (m₁ : ℤ) + 1) (c₂ := (m₂ : ℤ) + 1) ?_ (by omega)
      (by omega) (hwdA m₁ S₁) (hwdA m₂ S₂) (hwdB m₁ S₁) (hwdB m₂ S₂)
      (by rw [hS₁, hS₂, hsum])
    rw [← hn]
    push_cast
    omega

 
theorem fs_isSimple_of_card (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hΔp : Lattice.Primitive (XA - XB)) (hΔ : det (XA - XB) Y = 1)
    (hle : det XA Y ≤ det XA (XA - XB))
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y) :
    S.IsSimple := by
  have hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m := by
    intro m S' hS'
    have h := hwdA m S'
    rw [hS', ← hn] at h
    push_cast at h
    omega
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsplit := fs_split τ hY hwdA hwdB hΔp hΔ hle hn hmin hG
  have hsum : ∀ a, (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = Y :=
    fun a => (tspF_sum τ hG S a).trans hS
  have hmemsc : ∀ (a len : ℕ), ∀ p ∈ (List.range' a len).map (tspF S),
      M.σ.SameCycle p.1 p.2 := by
    intro a len p hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    exact tspF_sc S k
  have vkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.vert (tspF S a).1 = M.vert (tspF S b).1 → False := by
    intro a b hab hbn hv
    have hsc := (M.vert_eq_iff _ _).1 hv
    have c1 := tspF_chain S (a + 1) (b - a - 1)
    rw [show a + 1 + (b - a - 1) = b by omega, ← tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + a - b)
    rw [show b + 1 + (n + a - b) = a + (n + 1) by omega, tspF_per, ← tspF_face S b] at c2
    have hs := hsum a
    rw [List.map_map, show n + 1 = b - a - 1 + 1 + (n + a - b + 1) by omega, tsp_sum_split4,
      show a + (b - a - 1 + 1) = b by omega] at hs
    refine hsplit (((tspF S b).1, (tspF S a).2) :: (List.range' (a + 1) (b - a - 1)).map (tspF S))
      (((tspF S a).1, (tspF S b).2) :: (List.range' (b + 1) (n + a - b)).map (tspF S))
      (M.cornerFace (tspF S b).1) (M.cornerFace (tspF S a).1)
      (tspChain_cons.2 ⟨rfl, c1⟩) (tspChain_cons.2 ⟨rfl, c2⟩) ?_ ?_ ?_ (by simp) (by simp) ?_
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.symm.trans (tspF_sc S a)
      · exact hmemsc _ _ p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.trans (tspF_sc S b)
      · exact hmemsc _ _ p hp
    · simp only [List.length_cons, List.length_map, List.length_range']
      omega
    · rw [← hs]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply, tspK]
      abel
  have fkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.cornerFace (tspF S a).2 = M.cornerFace (tspF S b).2 → False := by
    intro a b hab hbn hf
    have c1 := tspF_chain S (a + 1) (b - a)
    rw [show a + 1 + (b - a) = b + 1 by omega, ← tspF_face S b, ← hf, tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + 1 - (b - a))
    rw [show b + 1 + (n + 1 - (b - a)) = a + 1 + (n + 1) by omega, tspF_per, ← tspF_face S b,
      ← hf, tspF_face S a] at c2
    have hs := hsum (a + 1)
    rw [List.map_map, show n + 1 = (b - a) + (n + 1 - (b - a)) by omega, tsp_sum_range'_add,
      show a + 1 + (b - a) = b + 1 by omega] at hs
    refine hsplit ((List.range' (a + 1) (b - a)).map (tspF S))
      ((List.range' (b + 1) (n + 1 - (b - a))).map (tspF S))
      (M.cornerFace (tspF S (a + 1)).1) (M.cornerFace (tspF S (a + 1)).1) c1 c2
      (hmemsc _ _) (hmemsc _ _) ?_ ?_ ?_ ?_
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · rw [List.map_map, List.map_map]
      exact hs
  show Injective S.vertex ∧ Injective S.face
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.vertex k = M.vert (tspF S k.val).1 := fun k => by
      simp only [tspF_val, VFCurve.vertex]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact vkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact vkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.face k = M.cornerFace (tspF S k.val).2 := fun k => by
      simp only [tspF_val, VFCurve.face]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact fkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact fkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm

end GNW.CMap.TorusCoords
end Source_TorusFiveShortSimple

section Source_DiscFourMain
open Classical

namespace GNW

 
lemma induceCompl_reach_of_step {V0 : Type*} (G : SimpleGraph V0) (S : Set V0) (Q : V0 → Prop)
    {x y : V0} (hx : x ∈ Sᶜ) (hy : y ∈ Sᶜ) (hQx : Q x)
    (hstep : ∀ u v, Q u → u ∉ S → v ∉ S → G.Adj u v → Q v)
    (hr : (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩) : Q y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ z : ↥Sᶜ, Relation.ReflTransGen (G.induce Sᶜ).Adj ⟨x, hx⟩ z → Q z.1 := by
    intro z hz
    induction hz with
    | refl => exact hQx
    | @tail b c _ hbc ih => exact hstep b.1 c.1 ih b.2 c.2 hbc
  exact key _ hr

 
lemma mem_union_classical {V : Type*} {C X : Finset V} {w : V} : w ∈ C ∪ X ↔ w ∈ C ∨ w ∈ X :=
  Finset.mem_union

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

 
lemma sameComp_ne_ω_not_sel {F : Finset D} {v w : M.Vertex} (hv : v ≠ K.ω) (hs : ¬ K.Sel F v)
    (h : K.SameComp F v w) : w ≠ K.ω ∧ ¬ K.Sel F w := by
  change Relation.ReflTransGen _ v w at h
  induction h with
  | refl => exact ⟨hv, hs⟩
  | tail _ hbc _ =>
    obtain ⟨d, hd, -, rfl, -, hc⟩ := hbc
    exact ⟨hd.2, hc⟩

 
theorem planar_of_small_outside {V0 : Type*} [Fintype V0] [DecidableEq V0] (G : SimpleGraph V0)
    [DecidableRel G.Adj] (hG : G.IsKVertexConnected 4) (P : Pairing K.n)
    (F : Finset D) (hF : K.IsLinkage P F) (hT : K.IsTutte F) (p : M.Vertex → V0)
    (hcopy : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      (∀ w, w ≠ K.ω → p w = p v → w = v) ∧
      ∀ u, G.Adj (p v) u → ∃ d, M.vert d = v ∧ K.IsDiscDart d ∧ p (M.head d) = u)
    (h3 : ∃ a b c, a ≠ K.ω ∧ b ≠ K.ω ∧ c ≠ K.ω ∧ K.Sel F a ∧ K.Sel F b ∧ K.Sel F c ∧
      p a ≠ p b ∧ p b ≠ p c ∧ p a ≠ p c)
    {v0 : M.Vertex} (hv0 : v0 ≠ K.ω) (hs0 : ¬ K.Sel F v0)
    (hsmall : ((Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v0 w → p w ≠ u).card
      < 4) :
    G.IsPlanar := by
   
  have hunsel : ∀ w, K.SameComp F v0 w → w ≠ K.ω ∧ ¬ K.Sel F w := fun w hw =>
    K.sameComp_ne_ω_not_sel hv0 hs0 hw
  have hv0C : K.SameComp F v0 v0 := Relation.ReflTransGen.refl
  obtain ⟨O, hOcard, hmemO⟩ : ∃ O : Finset V0, O.card < 4 ∧
      ∀ u, u ∈ O ↔ ∀ w, K.SameComp F v0 w → p w ≠ u :=
    ⟨_, hsmall, fun u => by simp⟩
  have hCO : ∀ w, K.SameComp F v0 w → p w ∉ O := fun w hw h => (hmemO _).1 h w hw rfl
   
  have hselO : ∀ a, a ≠ K.ω → K.Sel F a → p a ∈ O := by
    intro a ha hsa
    rw [hmemO]
    intro w hw heq
    obtain ⟨hwω, hws⟩ := hunsel w hw
    have := (hcopy w hwω hws).1 a ha heq.symm
    exact hws (this ▸ hsa)
  obtain ⟨a, b, c, haω, hbω, hcω, hsa, hsb, hsc, hab, hbc, hac⟩ := h3
  have hO3 : O.card = 3 := by
    have hsub : ({p a, p b, p c} : Finset V0) ⊆ O := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [hselO a haω hsa, hselO b hbω hsb, hselO c hcω hsc]
    have h3' : ({p a, p b, p c} : Finset V0).card = 3 :=
      Finset.card_eq_three.2 ⟨p a, p b, p c, hab, hac, hbc, rfl⟩
    have := Finset.card_le_card hsub
    omega
   
  have hadjO : ∀ o ∈ O, ∃ w, K.SameComp F v0 w ∧ G.Adj (p w) o := by
    intro o ho
    by_contra hno
    push Not at hno
    have hS := hG.2 (↑(O.erase o) : Set V0) (by
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem ho, hO3]
      exact ENat.natCast_lt_natCast.2 (by norm_num))
    have hv0S : p v0 ∈ (↑(O.erase o) : Set V0)ᶜ := fun h =>
      hCO v0 hv0C (Finset.mem_of_mem_erase h)
    have hoS : o ∈ (↑(O.erase o) : Set V0)ᶜ := fun h => (Finset.mem_erase.1 h).1 rfl
    have hstep : ∀ u v, u ∉ O → u ∉ (↑(O.erase o) : Set V0) → v ∉ (↑(O.erase o) : Set V0) →
        G.Adj u v → v ∉ O := by
      intro u v hu _ hvS huv hvO
      rw [hmemO] at hu
      push Not at hu
      obtain ⟨w, hw, rfl⟩ := hu
      have hvo : v = o := by
        by_contra hne
        exact hvS (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hvO⟩))
      subst hvo
      exact hno w hw huv
    exact induceCompl_reach_of_step G _ (fun y => y ∉ O) hv0S hoS (hCO v0 hv0C) hstep
      (hS.preconnected _ _) ho
   
  obtain ⟨X, hXcard, hmemX⟩ : ∃ X : Finset M.Vertex, X.card ≤ 3 ∧
      ∀ x, x ∈ X ↔ x ∈ K.attach F v0 := by
    refine ⟨Finset.univ.filter (· ∈ K.attach F v0), ?_, fun x => by simp⟩
    rw [← Set.ncard_coe_finset]
    convert hT v0 hv0 hs0 using 2
    ext x
    simp
  have hXsel : ∀ x ∈ X, K.Sel F x ∧ x ≠ K.ω := by
    intro x hx
    obtain ⟨hs, w, d, -, hd, -, rfl⟩ := (hmemX x).1 hx
    exact ⟨hs, hd.2⟩
  have hXO : ∀ x ∈ X, p x ∈ O := fun x hx => hselO x (hXsel x hx).2 (hXsel x hx).1
  have hOX : ∀ o ∈ O, ∃ x ∈ X, p x = o := by
    intro o ho
    obtain ⟨w, hw, hadj⟩ := hadjO o ho
    obtain ⟨hwω, hws⟩ := hunsel w hw
    obtain ⟨d, hdv, hdd, hdo⟩ := (hcopy w hwω hws).2 o hadj
    refine ⟨M.head d, ?_, hdo⟩
    rw [hmemX]
    by_cases hsel : K.Sel F (M.head d)
    · exact ⟨hsel, w, d, hw, hdd, hdv, rfl⟩
    · exfalso
      have hh : K.SameComp F v0 (M.head d) :=
        Relation.ReflTransGen.tail hw ⟨d, hdd, hdv, rfl, hws, hsel⟩
      exact (hmemO o).1 ho _ hh hdo
  have hXimg : X.image p = O := by
    ext o
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hXO x hx
    · intro ho
      exact hOX o ho
  have hXinj : Set.InjOn p ↑X := by
    rw [← Finset.card_image_iff, hXimg]
    have h1 := Finset.card_image_le (s := X) (f := p)
    rw [hXimg] at h1
    omega
  have hX3 : X.card = 3 := by
    rw [← Finset.card_image_of_injOn hXinj, hXimg, hO3]
   
  obtain ⟨C, hmemC⟩ : ∃ C : Finset M.Vertex, ∀ w, w ∈ C ↔ K.SameComp F v0 w :=
    ⟨Finset.univ.filter (K.SameComp F v0), fun w => by simp⟩
  have hCunsel : ∀ w ∈ C, w ≠ K.ω ∧ ¬ K.Sel F w := fun w hw => hunsel w ((hmemC w).1 hw)
  have hCX : Disjoint C X := by
    rw [Finset.disjoint_left]
    intro w hwC hwX
    exact (hCunsel w hwC).2 (hXsel w hwX).1
  have hXnC : ∀ x ∈ X, x ∉ C := fun x hx hxC => Finset.disjoint_left.1 hCX hxC hx
  have hinj : ∀ u w, (u ∈ C ∨ u ∈ X) → (w ∈ C ∨ w ∈ X) → p u = p w → u = w := by
    intro u w hu' hw' huw
    rcases hu' with hu | hu <;> rcases hw' with hw | hw
    · exact ((hcopy u (hCunsel u hu).1 (hCunsel u hu).2).1 w (hCunsel w hw).1 huw.symm).symm
    · exact absurd (hXO w hw) (by rw [← huw]; exact hCO u ((hmemC u).1 hu))
    · exact absurd (hXO u hu) (by rw [huw]; exact hCO w ((hmemC w).1 hw))
    · exact hXinj hu hw huw
  have hsurj : ∀ y : V0, ∃ u, (u ∈ C ∨ u ∈ X) ∧ p u = y := by
    intro y
    by_cases hy : y ∈ O
    · obtain ⟨x, hx, rfl⟩ := hOX y hy
      exact ⟨x, Or.inr hx, rfl⟩
    · rw [hmemO] at hy
      push Not at hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨w, Or.inl ((hmemC w).2 hw), rfl⟩
   
  set Γ : PGraph M.Vertex := M.toPGraph K.mapSimple K.sphere with hΓ
  have hωC : ∀ w, M.Adj K.ω w → w ∉ C := by
    intro w hw hwC
    obtain ⟨i, rfl⟩ := K.adj_ω_eq_t hw
    exact (hCunsel _ hwC).2 (Or.inr ⟨i, rfl⟩)
  have hCv : C ⊆ Γ.verts := fun x _ => Finset.mem_univ x
  have hXv : X ⊆ Γ.verts := fun x _ => Finset.mem_univ x
  have hN0 : ∀ c ∈ C, ∀ w, Γ.adj c w → w ∈ C ∨ w ∈ X := by
    intro c' hc w hcw
    obtain ⟨d, rfl, rfl⟩ := hcw
    obtain ⟨hcω, hcs⟩ := hCunsel _ hc
    have hhω : M.head d ≠ K.ω := by
      intro h
      apply hωC (M.vert d) _ hc
      rw [← h]
      exact CMap.adj_symm (M.adj_vert_head d)
    have hdd : K.IsDiscDart d := ⟨hcω, hhω⟩
    by_cases hs : K.Sel F (M.head d)
    · exact Or.inr ((hmemX _).2 ⟨hs, M.vert d, d, (hmemC _).1 hc, hdd, rfl, rfl⟩)
    · exact Or.inl ((hmemC _).2
        (Relation.ReflTransGen.tail ((hmemC _).1 hc) ⟨d, hdd, rfl, rfl, hcs, hs⟩))
  
  have hN := fun c (hc : c ∈ C) w (hcw : Γ.adj c w) => mem_union_classical.2 (hN0 c hc w hcw)
  have hreachC : ∀ w, K.SameComp F v0 w → Γ.ReachIn ↑C v0 w := by
    intro w hw
    have hw' : Relation.ReflTransGen _ v0 w := hw
    induction hw' with
    | refl => exact Γ.reachIn_refl _ _
    | @tail y z hy hyz ih =>
      have hz : K.SameComp F v0 z := Relation.ReflTransGen.tail hy hyz
      obtain ⟨d, -, rfl, rfl, -, -⟩ := hyz
      exact Γ.reachIn_trans (ih hy) (Γ.reachIn_of_adj (M.adj_vert_head d)
        (Finset.mem_coe.2 ((hmemC _).2 hy)) (Finset.mem_coe.2 ((hmemC _).2 hz)))
  have hCconn : ∀ c ∈ C, ∀ c' ∈ C, Γ.ReachIn ↑C c c' := fun c1 h1 c2 h2 =>
    Γ.reachIn_trans (Γ.reachIn_symm (hreachC c1 ((hmemC c1).1 h1))) (hreachC c2 ((hmemC c2).1 h2))
  have hXC : ∀ x ∈ X, ∃ c ∈ C, Γ.adj x c := by
    intro x hx
    obtain ⟨-, w, d, hw, -, rfl, rfl⟩ := (hmemX x).1 hx
    exact ⟨M.vert d, (hmemC _).2 hw, CMap.adj_symm (M.adj_vert_head d)⟩
  have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hEv : ∀ v, Even (Γ.verts.filter (fun u => K.linkE P F v u)).card := fun v => by
    have hv : Γ.verts = Finset.univ := rfl
    rw [hv]
    convert linkE_even hF v
  have hEC : ∀ {u v : M.Vertex}, K.linkE P F u v → u ∉ C := by
    intro u v h huC
    rcases linkE_sel hF h with hs | rfl
    · exact (hCunsel u huC).2 hs
    · exact (hCunsel _ huC).1 rfl
  have hrC : K.ω ∉ C := fun h => (hCunsel _ h).1 rfl
  have hdeg : ∀ z, Relation.ReflTransGen (K.linkE P F) K.ω z → z ≠ K.ω →
      (∃ w ∈ C, Γ.adj z w) → ∃ y1 y2, y1 ≠ y2 ∧ ∀ w, K.linkE P F z w ↔ (w = y1 ∨ w = y2) := by
    intro z hz hzω _
    apply linkE_deg2 hF hzω
    rcases Relation.ReflTransGen.cases_tail hz with h | ⟨y, -, hyz⟩
    · exact absurd h hzω
    · exact ⟨y, linkE_symm hF hyz⟩
  have hXr : ∀ x ∈ X, Relation.ReflTransGen (K.linkE P F) K.ω x ∨ Γ.adj K.ω x :=
    fun x hx => linkE_reach hF (hXsel x hx).1
  
  obtain ⟨i0⟩ : Nonempty (Fin K.n) := by
    rcases hsa with hdeg' | ⟨i, -⟩
    · obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 hdeg'
      obtain ⟨i, -⟩ := hF.noCycle d (Finset.mem_filter.1 hd).1
      exact ⟨i⟩
    · exact ⟨i⟩
  obtain ⟨a0, b0, hab0, hface⟩ := Γ.attach_sameFace C X hCv hXv hN hCX hCconn hXC hXne
    (K.linkE P F) (linkE_symm hF) linkE_adj hEv hEC K.ω (K.t i0) (K.adj_ω_t i0) hrC hωC hdeg hXr
   
  set H := Γ.restrict (Γ.attData C X hCv hXv hN) with hH
  have hHadj : ∀ u v, H.adj u v ↔ Γ.adj u v ∧ (u ∈ C ∨ v ∈ C) := fun _ _ => Iff.rfl
  have hnX : ∀ u ∈ X, ∀ v ∈ X, ¬ H.adj u v := by
    intro u hu v hv h
    rcases ((hHadj u v).1 h).2 with h' | h'
    exacts [hXnC u hu h', hXnC v hv h']
  obtain ⟨x1, x2, x3, h12, h13, h23, hXeq⟩ := Finset.card_eq_three.1 hX3
  have hx1 : x1 ∈ X := by rw [hXeq]; simp
  have hx2 : x2 ∈ X := by rw [hXeq]; simp
  have hx3 : x3 ∈ X := by rw [hXeq]; simp
  obtain ⟨H', hH'v, hH'adj⟩ := H.exists_addTriangle hab0 (hface x1 hx1) (hface x2 hx2)
    (hface x3 hx3) h12 h13 h23 (hnX _ hx1 _ hx2) (hnX _ hx1 _ hx3) (hnX _ hx2 _ hx3)
   
  have hHv : ∀ u, u ∈ H.verts ↔ u ∈ C ∨ u ∈ X := fun u => mem_union_classical (C := C) (X := X)
  have hinj' : Set.InjOn p ↑H'.verts := by
    intro u hu w hw huw
    rw [Finset.mem_coe, hH'v, hHv] at hu hw
    exact hinj u w hu hw huw
  have hP'v : (H'.mapOn p hinj').verts = Finset.univ := by
    rw [PGraph.mapOn_verts]
    refine Finset.eq_univ_of_forall fun y => ?_
    obtain ⟨u, hu, rfl⟩ := hsurj y
    exact Finset.mem_image.2 ⟨u, by rw [hH'v, hHv]; exact hu, rfl⟩
  let Gp : SimpleGraph V0 :=
    { Adj := (H'.mapOn p hinj').adj
      symm := ⟨fun _ _ h => (H'.mapOn p hinj').adj_symm h⟩
      loopless := ⟨fun v h => (H'.mapOn p hinj').adj_irrefl v h⟩ }
  have hCedge : ∀ u ∈ C, ∀ w, (w ∈ C ∨ w ∈ X) → G.Adj (p u) (p w) → H.adj u w := by
    intro u hu w hw h
    obtain ⟨huω, hus⟩ := hCunsel u hu
    obtain ⟨d, rfl, -, hdw⟩ := (hcopy u huω hus).2 (p w) h
    have hdC : M.head d ∈ C ∨ M.head d ∈ X := hN0 _ hu _ (M.adj_vert_head d)
    have : M.head d = w := hinj _ _ hdC hw hdw
    subst this
    exact (hHadj _ _).2 ⟨M.adj_vert_head d, Or.inl hu⟩
  have hle : G ≤ Gp := by
    intro y y' hyy'
    show (H'.mapOn p hinj').adj y y'
    rw [PGraph.mapOn_adj]
    obtain ⟨u, hu, rfl⟩ := hsurj y
    obtain ⟨w, hw, rfl⟩ := hsurj y'
    refine ⟨u, w, rfl, rfl, (hH'adj u w).2 ?_⟩
    have hpuw : p u ≠ p w := hyy'.ne
    rcases hu with huC | huX
    · exact Or.inl (hCedge u huC w hw hyy')
    · rcases hw with hwC | hwX
      · exact Or.inl (H.adj_symm (hCedge w hwC u (Or.inr huX) hyy'.symm))
      · refine Or.inr ⟨fun h => hpuw (congrArg p h), ?_, ?_⟩
        · rw [hXeq] at huX
          simpa using huX
        · rw [hXeq] at hwX
          simpa using hwX
  have hGconn : G.Connected := by
    have h0 := hG.2 ∅ (by simp)
    have hsurj0 : Function.Surjective
        (SimpleGraph.Embedding.induce (G := G) (∅ : Set V0)ᶜ).toHom := by
      intro v
      exact ⟨⟨v, by simp⟩, rfl⟩
    exact h0.map _ hsurj0
  have hcard : 2 ≤ Fintype.card V0 := by
    have h := hG.1
    rw [ENat.card_eq_coe_fintype_card] at h
    have : 4 < Fintype.card V0 := by exact_mod_cast h
    omega
  obtain ⟨Hp, hGpH, hHc, ρ, hρ⟩ := planar_of_pgraph Gp (hGconn.mono hle) hcard
    (H'.mapOn p hinj') hP'v (fun _ _ => Iff.rfl)
  exact ⟨Hp, le_trans hle hGpH, hHc, ρ, hρ⟩

end Disc

end GNW
end Source_DiscFourMain
