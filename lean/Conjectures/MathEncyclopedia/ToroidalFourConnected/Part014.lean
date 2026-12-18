import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part002
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part004
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part005
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscFourEuler
open Classical Module

namespace GNW

lemma zmod2_eq_zero_or_eq_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma zmod2_ite_add_ite (a b : Bool) (x : ZMod 2) (h : x = 1 ↔ a ≠ b) :
    (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) = x := by
  revert a b x; decide

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

 
lemma fbd_const_one : M.fbd (fun _ => (1 : ZMod 2)) = 0 := by
  funext e
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  rw [fbd_edge]
  exact zmod2_add_self 1

lemma vsum_single (v : M.Vertex) : M.vsum (Pi.single v 1) = 1 := by
  change ∑ w, (Pi.single v (1 : ZMod 2) : M.Vertex → ZMod 2) w = 1
  exact Fintype.sum_pi_single' v 1

 
lemma vsum_bd (g : M.Edge → ZMod 2) : M.vsum (M.bd g) = 0 := by
  have key : M.vsum ∘ₗ M.bd = 0 := by
    refine LinearMap.pi_ext fun e x => ?_
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rcases zmod2_eq_zero_or_eq_one x with rfl | rfl
    · simp
    · rw [LinearMap.comp_apply, bd_single_edge, map_add, vsum_single, vsum_single,
        LinearMap.zero_apply, zmod2_add_self]
  have := LinearMap.congr_fun key g
  simpa using this

 
theorem euler_eq_two_of_ker_bd_le [Nonempty D] (hc : M.Connected)
    (h : LinearMap.ker M.bd ≤ LinearMap.range M.fbd) : M.euler = 2 := by
  obtain ⟨d0⟩ := ‹Nonempty D›
  have h1 := LinearMap.finrank_range_add_finrank_ker M.fbd
  have h2 := LinearMap.finrank_range_add_finrank_ker M.bd
  have h3 := LinearMap.finrank_range_add_finrank_ker M.vsum
  have h4 : finrank (ZMod 2) (LinearMap.ker M.fbd) ≤ 1 := by
    refine (Submodule.finrank_mono (M.ker_fbd_le hc)).trans ?_
    refine (finrank_span_le_card ({fun _ => (1 : ZMod 2)} : Set (M.Face → ZMod 2))).trans ?_
    simp
  have hone : (fun _ => (1 : ZMod 2) : M.Face → ZMod 2) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrFun h0 (M.face d0))
  have h4' : 1 ≤ finrank (ZMod 2) (LinearMap.ker M.fbd) := by
    have hle : Submodule.span (ZMod 2) {(fun _ => (1 : ZMod 2) : M.Face → ZMod 2)} ≤
        LinearMap.ker M.fbd := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact M.fbd_const_one
    have := Submodule.finrank_mono hle
    rwa [finrank_span_singleton hone] at this
  have h5 : finrank (ZMod 2) (LinearMap.range M.vsum) ≤ 1 := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have h5' : 1 ≤ finrank (ZMod 2) (LinearMap.range M.vsum) := by
    have hle : Submodule.span (ZMod 2) {(1 : ZMod 2)} ≤ LinearMap.range M.vsum := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨Pi.single (M.vert d0) 1, M.vsum_single _⟩
    have := Submodule.finrank_mono hle
    rwa [finrank_span_singleton one_ne_zero] at this
  have h6 : finrank (ZMod 2) (LinearMap.ker M.vsum) ≤ finrank (ZMod 2) (LinearMap.range M.bd) :=
    Submodule.finrank_mono (M.ker_vsum_le hc)
  have h6' : finrank (ZMod 2) (LinearMap.range M.bd) ≤ finrank (ZMod 2) (LinearMap.ker M.vsum) := by
    apply Submodule.finrank_mono
    rintro _ ⟨g, rfl⟩
    exact M.vsum_bd g
  have h7 : finrank (ZMod 2) (LinearMap.ker M.bd) ≤ finrank (ZMod 2) (LinearMap.range M.fbd) :=
    Submodule.finrank_mono h
  have h7' : finrank (ZMod 2) (LinearMap.range M.fbd) ≤ finrank (ZMod 2) (LinearMap.ker M.bd) :=
    Submodule.finrank_mono M.range_fbd_le
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2 h3
  simp only [euler, numV, numE, numF, Nat.card_eq_fintype_card]
  omega

end CMap

namespace PGraph

variable {V : Type*} {G : SimpleGraph V}

 
def rotDart (P : PGraph V) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) (d : G.Dart) : G.Dart :=
  ⟨(d.fst, P.rot d.fst d.snd), (hadj _ _).1 (P.rot_adj ((hadj _ _).2 d.adj))⟩

lemma rotDart_injective (P : PGraph V) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) :
    Function.Injective (P.rotDart hadj) := by
  intro d e h
  have h1 : d.fst = e.fst := by have := congrArg (fun x : G.Dart => x.fst) h; exact this
  have h2 : P.rot d.fst d.snd = P.rot e.fst e.snd := by
    have := congrArg (fun x : G.Dart => x.snd) h; exact this
  rw [← h1] at h2
  have he : P.adj d.fst e.snd := by rw [h1]; exact (hadj _ _).2 e.adj
  exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 (P.rot_inj ((hadj _ _).2 d.adj) he h2))

lemma rotDart_iterate (P : PGraph V) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) (d : G.Dart) (n : ℕ) :
    ((P.rotDart hadj)^[n] d).toProd = (d.fst, (P.rot d.fst)^[n] d.snd) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : ((P.rotDart hadj)^[n] d).fst = d.fst := by
      have := congrArg Prod.fst ih; exact this
    have h2 : ((P.rotDart hadj)^[n] d).snd = (P.rot d.fst)^[n] d.snd := by
      have := congrArg Prod.snd ih; exact this
    show (((P.rotDart hadj)^[n] d).fst,
      P.rot ((P.rotDart hadj)^[n] d).fst ((P.rotDart hadj)^[n] d).snd) = _
    rw [h1, h2]

 
noncomputable def toRotSys [Fintype V] [DecidableRel G.Adj] (P : PGraph V)
    (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) : G.RotationSystem where
  σ := Equiv.ofBijective (P.rotDart hadj) (P.rotDart_injective hadj).bijective_of_finite
  fst_σ _ := rfl
  sameCycle d e h := by
    have he : P.adj d.fst e.snd := by rw [h]; exact (hadj _ _).2 e.adj
    obtain ⟨n, hn⟩ := P.rot_orbit ((hadj _ _).2 d.adj) he
    refine ⟨n, ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, Equiv.coe_ofBijective]
    exact SimpleGraph.Dart.ext _ _ ((P.rotDart_iterate hadj d n).trans (Prod.ext h hn))

lemma toRotSys_σ_snd [Fintype V] [DecidableRel G.Adj] (P : PGraph V)
    (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) (d : G.Dart) :
    ((P.toRotSys hadj).σ d).snd = P.rot d.fst d.snd := rfl

 
theorem ker_bd_le_range_fbd_of_rot [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : PGraph V) (ρ : G.RotationSystem) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v)
    (hρ : ∀ d, (ρ.σ d).snd = P.rot d.fst d.snd) :
    LinearMap.ker ρ.toCMap.bd ≤ LinearMap.range ρ.toCMap.fbd := by
  intro z hz
  rw [LinearMap.mem_ker] at hz
  obtain ⟨E, hE_def⟩ : ∃ E : V → V → Prop, ∀ u v,
      E u v ↔ ∃ h : G.Adj u v, z (ρ.toCMap.edge ⟨(u, v), h⟩) = 1 := ⟨_, fun _ _ => Iff.rfl⟩
  have hEs : ∀ {u v}, E u v → E v u := by
    intro u v huv
    obtain ⟨h, h1⟩ := (hE_def u v).1 huv
    refine (hE_def v u).2 ⟨h.symm, ?_⟩
    have : ρ.toCMap.edge ⟨(v, u), h.symm⟩ = ρ.toCMap.edge ⟨(u, v), h⟩ :=
      ρ.toCMap.edge_α ⟨(u, v), h⟩
    rw [this]; exact h1
  have hEadj : ∀ {u v}, E u v → P.adj u v := fun huv => (hadj _ _).2 ((hE_def _ _).1 huv).1
  have hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card := by
    intro v
    have hvs : P.verts.filter (fun u => E v u) = Finset.univ.filter (fun u => E v u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨P.adj_mem' (hEadj h), h⟩⟩
    have hS : (Finset.univ : Finset V).filter (fun u => E v u) =
        (Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ z (ρ.toCMap.edge d) = 1)).image
          (fun d => d.snd) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hE_def]
      constructor
      · rintro ⟨h, h1⟩
        exact ⟨⟨(v, u), h⟩, ⟨rfl, h1⟩, rfl⟩
      · rintro ⟨d, ⟨hdv, h1⟩, rfl⟩
        have hadj' : G.Adj v d.snd := by rw [← hdv]; exact d.adj
        refine ⟨hadj', ?_⟩
        have hd : (⟨(v, d.snd), hadj'⟩ : G.Dart) = d :=
          SimpleGraph.Dart.ext _ _ (Prod.ext hdv.symm rfl)
        rw [hd]; exact h1
    have hinj : Set.InjOn (fun d : G.Dart => d.snd)
        ↑(Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ z (ρ.toCMap.edge d) = 1)) := by
      intro d hd e he h
      have hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2.1
      have he' := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2.1
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (hd'.trans he'.symm) h)
    rw [hvs, hS, Finset.card_image_of_injOn hinj, ← ZMod.natCast_eq_zero_iff_even]
    by_cases hnb : ∃ w, G.Adj v w
    · obtain ⟨w, hw⟩ := hnb
      have hb := congrFun hz (ρ.toCMap.vert ⟨(v, w), hw⟩)
      rw [CMap.bd_apply, Pi.zero_apply] at hb
      refine Eq.trans ?_ hb
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h1 : d.fst = v
      · rw [if_pos ((ρ.vert_eq_vert_iff d ⟨(v, w), hw⟩).2 h1)]
        rcases zmod2_eq_zero_or_eq_one (z (ρ.toCMap.edge d)) with h2 | h2 <;> simp [h1, h2]
      · rw [if_neg (fun h => h1 ((ρ.vert_eq_vert_iff d ⟨(v, w), hw⟩).1 h))]
        simp [h1]
    · have hS0 : Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ z (ρ.toCMap.edge d) = 1) = ∅ := by
        refine Finset.filter_false_of_mem fun d _ hd => hnb ⟨d.snd, ?_⟩
        rw [← hd.1]; exact d.adj
      rw [hS0, Finset.card_empty, Nat.cast_zero]
  obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hEv
  have hf : ∀ d, (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0) (ρ.toCMap.φ d) =
      (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0) d := by
    intro d
    have e1 : (ρ.σ d.symm).fst = d.snd := ρ.fst_σ d.symm
    have e2 : (ρ.σ d.symm).snd = P.rot d.snd d.fst := hρ d.symm
    show (if s (ρ.σ d.symm).fst (ρ.σ d.symm).snd then (1 : ZMod 2) else 0) =
      if s d.fst d.snd then 1 else 0
    rw [e1, e2, hface ((hadj _ _).2 d.adj)]
  obtain ⟨g, hg⟩ : ∃ g : ρ.toCMap.Face → ZMod 2,
      ∀ d, g (ρ.toCMap.face d) = if s d.fst d.snd then 1 else 0 :=
    ⟨Quotient.lift (s := ρ.toCMap.faceSetoid)
      (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0)
      (fun _ _ hab => GNW.sameCycle_invariant
        (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0) hf hab), fun _ => rfl⟩
  refine ⟨g, ?_⟩
  funext e
  obtain ⟨d, rfl⟩ := ρ.toCMap.edge_surjective e
  rw [CMap.fbd_edge, hg, hg]
  have hE : z (ρ.toCMap.edge d) = 1 ↔ s d.fst d.snd ≠ s d.snd d.fst := by
    rw [hflip ((hadj _ _).2 d.adj), hE_def]
    exact ⟨fun h => ⟨d.adj, h⟩, fun ⟨_, h⟩ => h⟩
  exact zmod2_ite_add_ite (s d.fst d.snd) (s d.snd d.fst) _ hE

end PGraph

 
theorem planar_of_pgraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (P : PGraph V)
    (hv : P.verts = Finset.univ) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) : G.IsPlanar := by
  have hV' : 2 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  have hiso := hG.exists_adj_of_two_le_card hV'
  have : Nonempty G.Dart := by
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hw⟩ := hiso v
    exact ⟨⟨(v, w), hw⟩⟩
  refine ⟨G, le_rfl, hG, P.toRotSys hadj, ?_⟩
  rw [(P.toRotSys hadj).euler_eq_toCMap_euler_of_connected hG hV']
  exact (P.toRotSys hadj).toCMap.euler_eq_two_of_ker_bd_le
    ((P.toRotSys hadj).toCMap_connected_of_connected hG)
    (P.ker_bd_le_range_fbd_of_rot (P.toRotSys hadj) hadj (P.toRotSys_σ_snd hadj))

end GNW
end Source_DiscFourEuler

section Source_Statement
namespace GNW

open SimpleGraph

universe u

 
def GrunbaumNashWilliams : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → G.IsToroidal → G.IsHamiltonian

 
def PlanarCase : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → G.IsPlanar → G.IsHamiltonian

 
def TorusCase : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → ∀ ρ : G.RotationSystem, ρ.toCMap.IsTorus → ¬ G.IsPlanar →
      G.IsHamiltonian

 







 
abbrev Torus : Type := UnitAddTorus (Fin 2)

 
structure TorusDrawing {V : Type*} (G : SimpleGraph V) where
   
  pos : V → Torus
  pos_injective : Function.Injective pos
   
  arc : ∀ d : G.Dart, Path (pos d.fst) (pos d.snd)
  arc_symm : ∀ d : G.Dart, arc d.symm = (arc d).symm
   
  arc_injective : ∀ d : G.Dart, Function.Injective (arc d)
   
  arc_avoid : ∀ (d : G.Dart) (t : unitInterval), 0 < t → t < 1 → ∀ v, arc d t ≠ pos v
   
  arc_disjoint : ∀ (d e : G.Dart), d.edge ≠ e.edge → ∀ s t : unitInterval, 0 < s → s < 1 →
    arc d s ≠ arc e t

 
def HasTorusDrawing {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (TorusDrawing G)

 
def TorusDrawingBridge : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), HasTorusDrawing G → G.IsToroidal

 
def GrunbaumNashWilliamsTop : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → HasTorusDrawing G → G.IsHamiltonian

theorem grunbaumNashWilliamsTop_of (h : GrunbaumNashWilliams.{u})
    (hb : TorusDrawingBridge.{u}) : GrunbaumNashWilliamsTop.{u} := by
  intro V _ _ G _ h4 hd
  exact h V G h4 (hb V G hd)

end GNW

 

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

lemma IsKVertexConnected.connected {k : ℕ} (h : G.IsKVertexConnected k) (hk : 0 < k) :
    G.Connected := by
  have h0 := h.2 ∅ (by simpa using hk)
  have hsurj : Function.Surjective (Embedding.induce (G := G) (∅ : Set V)ᶜ).toHom := by
    intro v
    exact ⟨⟨v, by simp⟩, rfl⟩
  exact h0.map _ hsurj

lemma IsKVertexConnected.one_lt_card {k : ℕ} (h : G.IsKVertexConnected k) (hk : 0 < k) :
    1 < ENat.card V := by
  have := h.1
  calc (1 : ℕ∞) ≤ k := by exact_mod_cast hk
    _ < ENat.card V := this

lemma IsKVertexConnected.exists_ne {k : ℕ} (h : G.IsKVertexConnected k) (hk : 0 < k) (v : V) :
    ∃ w, w ≠ v := by
  by_contra hcon
  push Not at hcon
  have hsub : Subsingleton V := ⟨fun a b => (hcon a).trans (hcon b).symm⟩
  have := h.one_lt_card hk
  have h1 : ENat.card V ≤ 1 := (ENat.card_le_one_iff_subsingleton V).2 hsub
  exact absurd (lt_of_lt_of_le this h1) (lt_irrefl _)

 
lemma Connected.exists_adj_of_exists_ne (hG : G.Connected) {v : V} (hv : ∃ w, w ≠ v) :
    ∃ w, G.Adj v w := by
  obtain ⟨w, hw⟩ := hv
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ => exact ⟨_, hadj⟩

end SimpleGraph

 

namespace GNW

open SimpleGraph

lemma two_le_natCard_of_four_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h4 : G.IsKVertexConnected 4) : 2 ≤ Nat.card V := by
  have h := h4.1
  rw [ENat.card_eq_coe_fintype_card] at h
  have : 4 < Fintype.card V := by exact_mod_cast h
  rw [Nat.card_eq_fintype_card]
  omega

 
theorem grunbaumNashWilliams_of_cases.{u} (hP : PlanarCase.{u}) (hT : TorusCase.{u}) :
    GrunbaumNashWilliams.{u} := by
  intro V _ _ G _ h4 hTor
  by_cases hpl : G.IsPlanar
  · exact hP V G h4 hpl
  classical
  obtain ⟨H, hGH, -, ρ, hρ⟩ := hTor
  have hGc : G.Connected := h4.connected (by norm_num)
  obtain ⟨ρ', hρ'⟩ := RotationSystem.exists_restrict hGH hGc ρ
  have hV : 2 ≤ Nat.card V := two_le_natCard_of_four_connected h4
  have he : ρ'.euler = ρ'.toCMap.euler := ρ'.euler_eq_toCMap_euler_of_connected hGc hV
  have hc : ρ'.toCMap.Connected := ρ'.toCMap_connected_of_connected hGc
  rcases hc.euler_eq_two_or_le_zero with h2 | h0
  · exact absurd ⟨G, le_rfl, hGc, ρ', by rw [he]; exact h2⟩ hpl
  · exact hT V G h4 ρ' ⟨hc, by linarith⟩ hpl

end GNW
end Source_Statement

section Source_TorusFiveDiscPsi
open Equiv Function

namespace GNW

namespace FiveDisc

open Equiv.Perm


variable {X : Type*} [Fintype X] [DecidableEq X]

 
noncomputable def psi (f g : Perm X) : ℤ :=
  (numCycles f : ℤ) + numCycles (f * g) + numCycles g - 2 * (numOrbits f g : ℤ) -
    Fintype.card X

 

lemma removeFrom_apply_of_ne {f : Perm X} {d z : X} (hz : z ≠ d) (hfz : f z ≠ d) :
    removeFrom f d z = f z := by
  have h1 : z ≠ f⁻¹ d := by
    intro h; apply hfz; rw [h]; simp
  simp only [removeFrom, Perm.mul_apply, swap_apply_of_ne_of_ne h1 hz]

lemma removeFrom_apply_inv (f : Perm X) (d : X) : removeFrom f d (f⁻¹ d) = f d := by
  simp only [removeFrom, Perm.mul_apply, swap_apply_left]

lemma numCycles_removeFrom (f : Perm X) (d : X) :
    (numCycles (removeFrom f d) : ℤ) = numCycles f + (if f d = d then 0 else 1) := by
  by_cases hd : f d = d
  · rw [removeFrom_eq_self hd, if_pos hd, add_zero]
  · rw [numCycles_removeFrom_of_ne hd, if_neg hd]; push_cast; ring

 
lemma closed_of_apply {f : Perm X} {P : X → Prop} (hP : ∀ w, P w → P (f w)) {w : X}
    (h : P (f w)) : P w := by
  have hpow : ∀ n : ℕ, ∀ u, P u → P ((f ^ n) u) := by
    intro n
    induction n with
    | zero => intro u hu; simpa using hu
    | succ n ih => intro u hu; rw [pow_succ', Perm.mul_apply]; exact hP _ (ih u hu)
  have hord := orderOf_pos f
  have h1 := hpow (orderOf f - 1) (f w) h
  rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one,
    Perm.one_apply] at h1

 
lemma card_four_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤
      2 + (if c = a then 0 else 1) + (if d = b ∨ d = c then 0 else 1) := by
  by_cases hca : c = a <;> by_cases hd : d = b ∨ d = c
  · rw [if_pos hca, if_pos hd]
    have : ({a, b, c, d} : Finset α) ⊆ {a, b} := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (h.trans hca)
      · rcases hd with hd | hd
        · exact Or.inr (h.trans hd)
        · exact Or.inl ((h.trans hd).trans hca)
    exact (Finset.card_le_card this).trans Finset.card_le_two
  · rw [if_pos hca, if_neg hd]
    have : ({a, b, c, d} : Finset α) ⊆ {a, b, d} := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (h.trans hca)
      · exact Or.inr (Or.inr h)
    exact (Finset.card_le_card this).trans Finset.card_le_three
  · rw [if_neg hca, if_pos hd]
    have : ({a, b, c, d} : Finset α) ⊆ {a, b, c} := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rcases hd with hd | hd
        · exact Or.inr (Or.inl (h.trans hd))
        · exact Or.inr (Or.inr (h.trans hd))
    exact (Finset.card_le_card this).trans Finset.card_le_three
  · rw [if_neg hca, if_neg hd]
    exact Finset.card_le_four

 

section Step

variable {f g : Perm X} {x y : X}

 
noncomputable abbrev fDel (f : Perm X) (x y : X) : Perm X := removeFrom (removeFrom f x) y

 
abbrev gDel (g : Perm X) (x y : X) : Perm X := g * swap x y

variable (hxy : x ≠ y) (hgx : g x = y) (hgy : g y = x) (hloop : ¬ f.SameCycle x y)
include hxy hgx hgy hloop

lemma fy_ne_x : f y ≠ x := fun h =>
  hloop (Perm.SameCycle.symm (show f.SameCycle y x from ⟨1, by simpa using h⟩))

lemma fx_ne_y : f x ≠ y := fun h => hloop ⟨1, by simpa using h⟩

lemma fDel_x : fDel f x y x = x := by
  have h1 : removeFrom f x x = x := removeFrom_apply_self f x
  rw [fDel, removeFrom_apply_of_ne hxy (by rw [h1]; exact hxy), h1]

lemma fDel_y : fDel f x y y = y := removeFrom_apply_self _ _

lemma gDel_x : gDel g x y x = x := by simp [gDel, hgy]

lemma gDel_y : gDel g x y y = y := by simp [gDel, hgx]

lemma gDel_of_ne {a : X} (hax : a ≠ x) (hay : a ≠ y) : gDel g x y a = g a := by
  simp [gDel, swap_apply_of_ne_of_ne hax hay]

lemma fDel_of_ne {a : X} (hax : a ≠ x) (hay : a ≠ y) (hfax : f a ≠ x) (hfay : f a ≠ y) :
    fDel f x y a = f a := by
  have h1 : removeFrom f x a = f a := removeFrom_apply_of_ne hax hfax
  rw [fDel, removeFrom_apply_of_ne hay (by rw [h1]; exact hfay), h1]

lemma fDel_inv_x : fDel f x y (f⁻¹ x) = f x := by
  have h1 : removeFrom f x (f⁻¹ x) = f x := removeFrom_apply_inv f x
  have hne : f⁻¹ x ≠ y := by
    intro h; apply fy_ne_x hxy hgx hgy hloop; rw [← h]; simp
  rw [fDel, removeFrom_apply_of_ne hne (by rw [h1]; exact fx_ne_y hxy hgx hgy hloop), h1]

 

lemma numCycles_gDel : (numCycles (gDel g x y) : ℤ) = numCycles g + 1 := by
  have hsc : g.SameCycle x y := ⟨1, by simpa using hgx⟩
  rw [gDel, numCycles_mul_swap_of_sameCycle hxy hsc]; push_cast; ring

lemma numCycles_fDel : (numCycles (fDel f x y) : ℤ) =
    numCycles f + (if f x = x then 0 else 1) + (if f y = y then 0 else 1) := by
  have h1 : removeFrom f x y = f y := removeFrom_apply_of_ne hxy.symm (fy_ne_x hxy hgx hgy hloop)
  rw [fDel, numCycles_removeFrom, numCycles_removeFrom, h1]

lemma fDel_mul_gDel : fDel f x y * gDel g x y = removeFrom (removeFrom (f * g * swap x y) x) y := by
  have hτx : gDel g x y x = x := gDel_x hxy hgx hgy hloop
  have hτy : gDel g x y y = y := gDel_y hxy hgx hgy hloop
  rw [fDel, removeFrom_mul hτy, removeFrom_mul hτx, gDel, mul_assoc]

lemma numCycles_fgDel : (numCycles (fDel f x y * gDel g x y) : ℤ) =
    numCycles (f * g * swap x y) + (if f x = x then 0 else 1) + (if f y = y then 0 else 1) := by
  rw [fDel_mul_gDel hxy hgx hgy hloop, numCycles_removeFrom, numCycles_removeFrom]
  have hψx : (f * g * swap x y) x = f x := by simp [hgy]
  have hψy : (f * g * swap x y) y = f y := by simp [hgx]
  have h1 : removeFrom (f * g * swap x y) x y = f y := by
    rw [removeFrom_apply_of_ne hxy.symm (by rw [hψy]; exact fy_ne_x hxy hgx hgy hloop), hψy]
  rw [hψx, h1]

 




lemma orbRel_xy : (orbRel f g) x y := by
  have := orbRel_right (f := f) (g := g) x; rwa [hgx] at this

lemma orbRel_del_le {a b : X} (h : (orbRel (fDel f x y) (gDel g x y)) a b) : (orbRel f g) a b := by
  refine eqvGen_le (orbRel_equivalence f g) (fun c d hcd => ?_) h
  rcases hcd with rfl | rfl
  · have : f.SameCycle c (fDel f x y c) :=
      sameCycle_of_removeFrom (sameCycle_of_removeFrom ((Perm.SameCycle.refl _ c).apply_right))
    exact orbRel_of_sameCycle (fun e => orbRel_left e) this
  · rcases eq_or_ne c x with rfl | hcx
    · rw [gDel_x hxy hgx hgy hloop]; exact (orbRel_equivalence f g).refl _
    rcases eq_or_ne c y with rfl | hcy
    · rw [gDel_y hxy hgx hgy hloop]; exact (orbRel_equivalence f g).refl _
    rw [gDel_of_ne hxy hgx hgy hloop hcx hcy]; exact orbRel_right c

lemma del_eq_of_not {a : X} (ha : ¬ (orbRel f g) a x) :
    fDel f x y a = f a ∧ gDel g x y a = g a := by
  have hRe := orbRel_equivalence f g
  have hax : a ≠ x := fun h => ha (h ▸ hRe.refl _)
  have hay : a ≠ y := fun h => ha (h ▸ hRe.symm (orbRel_xy hxy hgx hgy hloop))
  have hfax : f a ≠ x := fun h => ha (h ▸ orbRel_left a)
  have hfay : f a ≠ y := fun h =>
    ha (hRe.trans (h ▸ orbRel_left a) (hRe.symm (orbRel_xy hxy hgx hgy hloop)))
  exact ⟨fDel_of_ne hxy hgx hgy hloop hax hay hfax hfay, gDel_of_ne hxy hgx hgy hloop hax hay⟩

lemma orbRel_del_of_not {a b : X} (hab : (orbRel f g) a b) (ha : ¬ (orbRel f g) a x) : (orbRel (fDel f x y) (gDel g x y)) a b := by
  have hRe := orbRel_equivalence f g
  have hRe' := orbRel_equivalence (fDel f x y) (gDel g x y)
  revert ha
  induction hab with
  | rel c d hcd =>
    intro ha
    obtain ⟨h1, h2⟩ := del_eq_of_not hxy hgx hgy hloop ha
    rcases hcd with rfl | rfl
    · rw [← h1]; exact orbRel_left c
    · rw [← h2]; exact orbRel_right c
  | refl c => intro _; exact hRe'.refl c
  | symm c d hcd ih =>
    intro hd
    have hc : ¬ (orbRel f g) c x := fun h => hd (hRe.trans (hRe.symm hcd) h)
    exact hRe'.symm (ih hc)
  | trans c d e hcd _ ih1 ih2 =>
    intro hc
    have hd : ¬ (orbRel f g) d x := fun h => hc (hRe.trans hcd h)
    exact hRe'.trans (ih1 hc) (ih2 hd)

lemma eq_x_of_orbRel_del {b : X} (h : (orbRel (fDel f x y) (gDel g x y)) x b) : b = x := by
  have hfx := fDel_x hxy hgx hgy hloop
  have hgx' := gDel_x hxy hgx hgy hloop
  have key : (x = x ↔ b = x) := by
    refine eqvGen_le (r := fun a b => b = fDel f x y a ∨ b = gDel g x y a)
      (S := fun a b => (a = x ↔ b = x)) ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun c d hcd => ?_) h
    rcases hcd with rfl | rfl
    · constructor
      · rintro rfl; exact hfx
      · intro hc; apply (fDel f x y).injective; rw [hc, hfx]
    · constructor
      · rintro rfl; exact hgx'
      · intro hc; apply (gDel g x y).injective; rw [hc, hgx']
  exact key.1 rfl

lemma eq_y_of_orbRel_del {b : X} (h : (orbRel (fDel f x y) (gDel g x y)) y b) : b = y := by
  have hfy := fDel_y hxy hgx hgy hloop
  have hgy' := gDel_y hxy hgx hgy hloop
  have key : (y = y ↔ b = y) := by
    refine eqvGen_le (r := fun a b => b = fDel f x y a ∨ b = gDel g x y a)
      (S := fun a b => (a = y ↔ b = y)) ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun c d hcd => ?_) h
    rcases hcd with rfl | rfl
    · constructor
      · rintro rfl; exact hfy
      · intro hc; apply (fDel f x y).injective; rw [hc, hfy]
    · constructor
      · rintro rfl; exact hgy'
      · intro hc; apply (gDel g x y).injective; rw [hc, hgy']
  exact key.1 rfl

 
lemma orbRel_del_fx_or_fy {z : X} (hz : (orbRel f g) x z) (hzx : z ≠ x) (hzy : z ≠ y) :
    (orbRel (fDel f x y) (gDel g x y)) z (f x) ∨ (orbRel (fDel f x y) (gDel g x y)) z (f y) := by
  have hRe' := orbRel_equivalence (fDel f x y) (gDel g x y)
  let A : X → Prop := fun w => (orbRel (fDel f x y) (gDel g x y)) w (f x) ∨ (orbRel (fDel f x y) (gDel g x y)) w (f y) ∨ w = x ∨ w = y
  have hfA : ∀ w, A w → A (f w) := by
    intro w hw
    rcases eq_or_ne w x with rfl | hwx
    · exact Or.inl (hRe'.refl _)
    rcases eq_or_ne w y with rfl | hwy
    · exact Or.inr (Or.inl (hRe'.refl _))
    by_cases h1 : f w = x
    · exact Or.inr (Or.inr (Or.inl h1))
    by_cases h2 : f w = y
    · exact Or.inr (Or.inr (Or.inr h2))
    have hfw : fDel f x y w = f w := fDel_of_ne hxy hgx hgy hloop hwx hwy h1 h2
    have hstep : (orbRel (fDel f x y) (gDel g x y)) w (f w) := by rw [← hfw]; exact orbRel_left w
    rcases hw with hw | hw | hw | hw
    · exact Or.inl (hRe'.trans (hRe'.symm hstep) hw)
    · exact Or.inr (Or.inl (hRe'.trans (hRe'.symm hstep) hw))
    · exact absurd hw hwx
    · exact absurd hw hwy
  have hgA : ∀ w, A w → A (g w) := by
    intro w hw
    rcases eq_or_ne w x with rfl | hwx
    · rw [hgx]; exact Or.inr (Or.inr (Or.inr rfl))
    rcases eq_or_ne w y with rfl | hwy
    · rw [hgy]; exact Or.inr (Or.inr (Or.inl rfl))
    have hgw : gDel g x y w = g w := gDel_of_ne hxy hgx hgy hloop hwx hwy
    have hstep : (orbRel (fDel f x y) (gDel g x y)) w (g w) := by rw [← hgw]; exact orbRel_right w
    rcases hw with hw | hw | hw | hw
    · exact Or.inl (hRe'.trans (hRe'.symm hstep) hw)
    · exact Or.inr (Or.inl (hRe'.trans (hRe'.symm hstep) hw))
    · exact absurd hw hwx
    · exact absurd hw hwy
  have key : A x ↔ A z := by
    refine eqvGen_le (r := fun a b => b = f a ∨ b = g a) (S := fun a b => (A a ↔ A b))
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun c d hcd => ?_) hz
    rcases hcd with rfl | rfl
    · exact ⟨hfA c, fun h => closed_of_apply hfA h⟩
    · exact ⟨hgA c, fun h => closed_of_apply hgA h⟩
  rcases key.1 (Or.inr (Or.inr (Or.inl rfl))) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hzx
  · exact absurd h hzy

 
lemma orbRel_del_fy_fx (hφ : ¬ (f * g).SameCycle x y) : (orbRel (fDel f x y) (gDel g x y)) (f y) (f x) := by
  have hRe' := orbRel_equivalence (fDel f x y) (gDel g x y)
  set φ := f * g with hφdef
  have hex : ∃ n, 0 < n ∧ (φ ^ n) x = x :=
    ⟨orderOf φ, orderOf_pos φ, by rw [pow_orderOf_eq_one, Perm.one_apply]⟩
  set p := Nat.find hex with hp
  have hp0 : 0 < p := (Nat.find_spec hex).1
  have hpx : (φ ^ p) x = x := (Nat.find_spec hex).2
  have hmin : ∀ n, 0 < n → n < p → (φ ^ n) x ≠ x := fun n hn hnp h => Nat.find_min hex hnp ⟨hn, h⟩
  have hφ1 : φ x = f y := by simp [hφdef, hgx]
  have hp2 : 2 ≤ p := by
    by_contra h
    have hp1 : p = 1 := by omega
    rw [hp1, pow_one, hφ1] at hpx
    exact fy_ne_x hxy hgx hgy hloop hpx
  have hney : ∀ n : ℕ, (φ ^ n) x ≠ y := fun n h => hφ ⟨n, by simpa using h⟩
  
  have hstep : ∀ w, w ≠ x → w ≠ y → φ w ≠ x → φ w ≠ y → (orbRel (fDel f x y) (gDel g x y)) w (φ w) := by
    intro w hwx hwy h1 h2
    have hgw : gDel g x y w = g w := gDel_of_ne hxy hgx hgy hloop hwx hwy
    have hgwx : g w ≠ x := fun h => hwy (by rw [← hgy] at h; exact g.injective h)
    have hgwy : g w ≠ y := fun h => hwx (by rw [← hgx] at h; exact g.injective h)
    have hfgw : fDel f x y (g w) = f (g w) := fDel_of_ne hxy hgx hgy hloop hgwx hgwy h1 h2
    have e1 : (orbRel (fDel f x y) (gDel g x y)) w (g w) := by rw [← hgw]; exact orbRel_right w
    have e2 : (orbRel (fDel f x y) (gDel g x y)) (g w) (f (g w)) := by rw [← hfgw]; exact orbRel_left (g w)
    exact hRe'.trans e1 e2
  have hchain : ∀ n, 1 ≤ n → n < p → (orbRel (fDel f x y) (gDel g x y)) (f y) ((φ ^ n) x) := by
    intro n hn hnp
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [zero_add, pow_one, hφ1]; exact hRe'.refl _
      · have ih' := ih hpos (by omega)
        have hw1 : (φ ^ n) x ≠ x := hmin n hpos (by omega)
        have hw2 := hney n
        have hw3 : φ ((φ ^ n) x) ≠ x := by
          rw [← Perm.mul_apply, ← pow_succ']; exact hmin (n + 1) (by omega) hnp
        have hw4 : φ ((φ ^ n) x) ≠ y := by rw [← Perm.mul_apply, ← pow_succ']; exact hney _
        have := hstep _ hw1 hw2 hw3 hw4
        rw [pow_succ', Perm.mul_apply]
        exact hRe'.trans ih' this
  
  set w := (φ ^ (p - 1)) x with hw
  have hw1 : w ≠ x := hmin (p - 1) (by omega) (by omega)
  have hw2 : w ≠ y := hney _
  have hφw : φ w = x := by
    rw [hw, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), hpx]
  have hgw : gDel g x y w = g w := gDel_of_ne hxy hgx hgy hloop hw1 hw2
  have hgwinv : g w = f⁻¹ x := by rw [← hφw]; simp [hφdef]
  have e1 : (orbRel (fDel f x y) (gDel g x y)) w (g w) := by rw [← hgw]; exact orbRel_right w
  have e2 : (orbRel (fDel f x y) (gDel g x y)) (g w) (f x) := by
    rw [hgwinv, ← fDel_inv_x hxy hgx hgy hloop]; exact orbRel_left _
  exact hRe'.trans (hchain (p - 1) (by omega) (by omega)) (hRe'.trans e1 e2)

open Classical in
lemma numOrbits_del_le :
    numOrbits (fDel f x y) (gDel g x y) ≤ numOrbits f g + 1 + (if f x = x then 0 else 1) +
      (if f y = y ∨ ¬ (f * g).SameCycle x y then 0 else 1) := by
  have hRe := orbRel_equivalence f g
  have hRe' := orbRel_equivalence (fDel f x y) (gDel g x y)
  unfold numOrbits
  rw [show orbSetoid f g = ⟨orbRel f g, hRe⟩ from rfl,
    show orbSetoid (fDel f x y) (gDel g x y) = ⟨orbRel (fDel f x y) (gDel g x y), hRe'⟩ from rfl,
    natCard_quotient hRe, natCard_quotient hRe']
  set four : Finset (Finset X) :=
    {cls (orbRel (fDel f x y) (gDel g x y)) x, cls (orbRel (fDel f x y) (gDel g x y)) y, cls (orbRel (fDel f x y) (gDel g x y)) (f x), cls (orbRel (fDel f x y) (gDel g x y)) (f y)} with hfour
  have hsub : classes (orbRel (fDel f x y) (gDel g x y)) ⊆ ((classes (orbRel f g)).erase (cls (orbRel f g) x)) ∪ four := by
    intro c hc
    simp only [classes, Finset.mem_image, Finset.mem_univ, true_and] at hc
    obtain ⟨z, rfl⟩ := hc
    by_cases hzx : (orbRel f g) z x
    · apply Finset.mem_union_right
      rcases eq_or_ne z x with rfl | hzx'
      · simp [hfour]
      rcases eq_or_ne z y with rfl | hzy'
      · simp [hfour]
      rcases orbRel_del_fx_or_fy hxy hgx hgy hloop (hRe.symm hzx) hzx' hzy' with h | h
      · rw [(cls_eq_iff hRe').2 h]; simp [hfour]
      · rw [(cls_eq_iff hRe').2 h]; simp [hfour]
    · apply Finset.mem_union_left
      have heq : cls (orbRel (fDel f x y) (gDel g x y)) z = cls (orbRel f g) z := by
        ext w
        simp only [mem_cls]
        exact ⟨orbRel_del_le hxy hgx hgy hloop, fun h => orbRel_del_of_not hxy hgx hgy hloop h hzx⟩
      rw [heq, Finset.mem_erase]
      refine ⟨fun h => hzx ((cls_eq_iff hRe).1 h), ?_⟩
      simp only [classes, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨z, rfl⟩
  have hxmem : cls (orbRel f g) x ∈ classes (orbRel f g) := by
    simp only [classes, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨x, rfl⟩
  have hcard := Finset.card_le_card hsub
  have h1 := Finset.card_union_le ((classes (orbRel f g)).erase (cls (orbRel f g) x)) four
  have h2 := Finset.card_erase_of_mem hxmem
  have hpos : 0 < (classes (orbRel f g)).card := Finset.card_pos.2 ⟨_, hxmem⟩
  have hfour_le := card_four_le (cls (orbRel (fDel f x y) (gDel g x y)) x) (cls (orbRel (fDel f x y) (gDel g x y)) y) (cls (orbRel (fDel f x y) (gDel g x y)) (f x)) (cls (orbRel (fDel f x y) (gDel g x y)) (f y))
  rw [← hfour] at hfour_le
  have i1 : (if cls (orbRel (fDel f x y) (gDel g x y)) (f x) = cls (orbRel (fDel f x y) (gDel g x y)) x then 0 else 1) ≤ (if f x = x then 0 else 1) := by
    by_cases hc2 : f x = x
    · have : cls (orbRel (fDel f x y) (gDel g x y)) (f x) = cls (orbRel (fDel f x y) (gDel g x y)) x := by rw [hc2]
      rw [if_pos hc2, if_pos this]
    · rw [if_neg hc2]; split_ifs <;> omega
  have i2 : (if cls (orbRel (fDel f x y) (gDel g x y)) (f y) = cls (orbRel (fDel f x y) (gDel g x y)) y ∨ cls (orbRel (fDel f x y) (gDel g x y)) (f y) = cls (orbRel (fDel f x y) (gDel g x y)) (f x) then 0 else 1) ≤
      (if f y = y ∨ ¬ (f * g).SameCycle x y then 0 else 1) := by
    by_cases hc2 : f y = y ∨ ¬ (f * g).SameCycle x y
    · have : cls (orbRel (fDel f x y) (gDel g x y)) (f y) = cls (orbRel (fDel f x y) (gDel g x y)) y ∨ cls (orbRel (fDel f x y) (gDel g x y)) (f y) = cls (orbRel (fDel f x y) (gDel g x y)) (f x) := by
        rcases hc2 with hc2 | hc2
        · left; rw [hc2]
        · right; exact (cls_eq_iff hRe').2 (orbRel_del_fy_fx hxy hgx hgy hloop hc2)
      rw [if_pos hc2, if_pos this]
    · rw [if_neg hc2]; split_ifs <;> omega
  generalize (if cls (orbRel (fDel f x y) (gDel g x y)) (f x) = cls (orbRel (fDel f x y) (gDel g x y)) x then 0 else 1) = A' at hfour_le i1
  generalize (if cls (orbRel (fDel f x y) (gDel g x y)) (f y) = cls (orbRel (fDel f x y) (gDel g x y)) y ∨ cls (orbRel (fDel f x y) (gDel g x y)) (f y) = cls (orbRel (fDel f x y) (gDel g x y)) (f x) then 0 else 1) = B'
    at hfour_le i2
  generalize (if f x = x then 0 else 1) = A at i1 ⊢
  generalize (if f y = y ∨ ¬ (f * g).SameCycle x y then 0 else 1) = B at i2 ⊢
  omega

 
theorem psi_le_delete : psi f g ≤ psi (fDel f x y) (gDel g x y) := by
  have hg := numCycles_gDel hxy hgx hgy hloop
  have hf := numCycles_fDel hxy hgx hgy hloop
  have hfg := numCycles_fgDel hxy hgx hgy hloop
  have ho := numOrbits_del_le hxy hgx hgy hloop
  unfold psi
  by_cases hsc : (f * g).SameCycle x y
  · have hψ : numCycles (f * g * swap x y) = numCycles (f * g) + 1 :=
      numCycles_mul_swap_of_sameCycle hxy hsc
    have hB : (if f y = y ∨ ¬ (f * g).SameCycle x y then 0 else 1) =
        (if f y = y then 0 else 1) := by
      by_cases h : f y = y
      · rw [if_pos (Or.inl h), if_pos h]
      · rw [if_neg (by tauto), if_neg h]
    rw [hB] at ho
    split_ifs at hf hfg ho <;> omega
  · have hψ : numCycles (f * g * swap x y) + 1 = numCycles (f * g) :=
      numCycles_mul_swap_of_not_sameCycle hsc
    have hfx : f x ≠ x := fun h =>
      hsc (Perm.SameCycle.symm (show (f * g).SameCycle y x from ⟨1, by simp [hgy, h]⟩))
    have hfy : f y ≠ y := fun h => hsc ⟨1, by simp [hgx, h]⟩
    rw [if_neg hfx, if_neg hfy] at hf hfg
    rw [if_neg hfx, if_pos (Or.inr hsc)] at ho
    omega

end Step

 

 

structure IsDel (σ α : Perm X) (T : Finset X) (f g : Perm X) : Prop where
  f_fix : ∀ z ∈ T, f z = z
  g_apply : ∀ z, g z = if z ∈ T then z else α z
  sc_le : ∀ a b, f.SameCycle a b → σ.SameCycle a b
  sc_ge : ∀ a b, a ∉ T → b ∉ T → σ.SameCycle a b → f.SameCycle a b
  psi_le : psi σ α ≤ psi f g

lemma isDel_empty (σ α : Perm X) : IsDel σ α ∅ σ α where
  f_fix := by simp
  g_apply := by simp
  sc_le := fun _ _ h => h
  sc_ge := fun _ _ _ _ h => h
  psi_le := le_rfl

lemma isDel_insert {σ α : Perm X} (hαα : ∀ z, α (α z) = z) (hαne : ∀ z, α z ≠ z)
    (hloop : ∀ z, ¬ σ.SameCycle z (α z)) {T : Finset X} {f g : Perm X} (h : IsDel σ α T f g)
    {d : X} (hd : d ∉ T) (hd' : α d ∉ T) :
    IsDel σ α (insert d (insert (α d) T)) (fDel f d (α d)) (gDel g d (α d)) := by
  have hdd' : d ≠ α d := (hαne d).symm
  have hgd : g d = α d := by rw [h.g_apply, if_neg hd]
  have hgd' : g (α d) = d := by rw [h.g_apply, if_neg hd', hαα]
  have hnl : ¬ f.SameCycle d (α d) := fun hs => hloop d (h.sc_le _ _ hs)
  have mem : ∀ z, z ∈ insert d (insert (α d) T) ↔ z = d ∨ z = α d ∨ z ∈ T := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases (mem z).1 hz with rfl | rfl | hz
    · exact fDel_x hdd' hgd hgd' hnl
    · exact fDel_y hdd' hgd hgd' hnl
    · exact removeFrom_apply_of_fixed (removeFrom_apply_of_fixed (h.f_fix z hz))
  · intro z
    rcases eq_or_ne z d with rfl | hzd
    · rw [gDel_x hdd' hgd hgd' hnl, if_pos ((mem _).2 (Or.inl rfl))]
    rcases eq_or_ne z (α d) with rfl | hzd'
    · rw [gDel_y hdd' hgd hgd' hnl, if_pos ((mem _).2 (Or.inr (Or.inl rfl)))]
    rw [gDel_of_ne hdd' hgd hgd' hnl hzd hzd', h.g_apply]
    by_cases hzT : z ∈ T
    · rw [if_pos hzT, if_pos ((mem _).2 (Or.inr (Or.inr hzT)))]
    · rw [if_neg hzT, if_neg (by rw [mem]; tauto)]
  · intro a b hab
    exact h.sc_le _ _ (sameCycle_of_removeFrom (sameCycle_of_removeFrom hab))
  · intro a b ha hb hab
    rw [mem] at ha hb
    push Not at ha hb
    rw [fDel, sameCycle_removeFrom_iff ha.2.1 hb.2.1, sameCycle_removeFrom_iff ha.1 hb.1]
    exact h.sc_ge a b ha.2.2 hb.2.2 hab
  · exact h.psi_le.trans (psi_le_delete hdd' hgd hgd' hnl)

 
theorem exists_isDel (σ α : Perm X) (hαα : ∀ z, α (α z) = z) (hαne : ∀ z, α z ≠ z)
    (hloop : ∀ z, ¬ σ.SameCycle z (α z)) (T : Finset X) (hT : ∀ z ∈ T, α z ∈ T) :
    ∃ f g, IsDel σ α T f g := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · exact ⟨_, _, isDel_empty σ α⟩
    set T₀ := (T.erase d).erase (α d) with hT₀
    have hmem : ∀ z, z ∈ T₀ ↔ z ≠ α d ∧ z ≠ d ∧ z ∈ T := by
      intro z; simp [hT₀]
    have hdT₀ : d ∉ T₀ := by rw [hmem]; tauto
    have hd'T₀ : α d ∉ T₀ := by rw [hmem]; tauto
    have hsub : T₀ ⊂ T := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨d, hd, hdT₀⟩
      · intro z hz; exact ((hmem z).1 hz).2.2
    have hT₀cl : ∀ z ∈ T₀, α z ∈ T₀ := by
      intro z hz
      rw [hmem] at hz ⊢
      refine ⟨fun e => hz.2.1 (α.injective e), fun e => hz.1 ?_, hT z hz.2.2⟩
      rw [← e, hαα]
    obtain ⟨f₀, g₀, h₀⟩ := ih T₀ hsub hT₀cl
    have hTeq : insert d (insert (α d) T₀) = T := by
      ext z
      rw [Finset.mem_insert, Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | rfl | ⟨-, -, hz⟩)
        · exact hd
        · exact hT _ hd
        · exact hz
      · intro hz
        by_cases h1 : z = d
        · exact Or.inl h1
        by_cases h2 : z = α d
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨h2, h1, hz⟩)
    exact ⟨_, _, hTeq ▸ isDel_insert hαα hαne hloop h₀ hdT₀ hd'T₀⟩

end FiveDisc

end GNW
end Source_TorusFiveDiscPsi
