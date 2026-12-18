import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

open Finset

namespace Scholz.S9_12

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def bipGraph (E : Finset (A × B)) : SimpleGraph (A ⊕ B) :=
  SimpleGraph.fromRel fun x y => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a, b) ∈ E

open Classical in
noncomputable instance (E : Finset (A × B)) : DecidableRel (bipGraph E).Adj := fun _ _ =>
  Classical.propDecidable _

def edgeVec (x : A × B) : (A ⊕ B) → ℚ := Pi.single (Sum.inl x.1) 1 + Pi.single (Sum.inr x.2) 1

lemma annih_adj (E : Finset (A × B)) (φ : Module.Dual ℚ ((A ⊕ B) → ℚ))
    (hφ : ∀ x ∈ E, φ (edgeVec x) = 0) {u v : A ⊕ B} (h : (bipGraph E).Adj u v) :
    φ (Pi.single v 1) = -φ (Pi.single u 1) := by
  rcases h with ⟨_, ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩⟩
  · have := hφ (a, b) h; unfold edgeVec at this; rw [map_add] at this; linarith
  · have := hφ (a, b) h; unfold edgeVec at this; rw [map_add] at this; linarith

lemma annih_walk (E : Finset (A × B)) (φ : Module.Dual ℚ ((A ⊕ B) → ℚ))
    (hφ : ∀ x ∈ E, φ (edgeVec x) = 0) {u v : A ⊕ B} (p : (bipGraph E).Walk u v)
    (hu : φ (Pi.single u 1) = 0) : φ (Pi.single v 1) = 0 := by
  induction p with
  | nil => exact hu
  | cons h _ ih =>
    apply ih
    rw [annih_adj E φ hφ h, hu, neg_zero]

theorem finrank_edgeVec_ge (E : Finset (A × B)) :
    Fintype.card (A ⊕ B) - Fintype.card (bipGraph E).ConnectedComponent ≤
      Module.finrank ℚ (Submodule.span ℚ (edgeVec '' (E : Set (A × B)))) := by
  classical
  set W := Submodule.span ℚ (edgeVec '' (E : Set (A × B))) with hW
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fintype_fun_eq_card] at hsum
  
  let Φ : W.dualAnnihilator →ₗ[ℚ] ((bipGraph E).ConnectedComponent → ℚ) :=
    { toFun := fun φ C => φ.1 (Pi.single C.out (1 : ℚ))
      map_add' := by intro φ ψ; ext C; simp
      map_smul' := by intro c φ; ext C; simp }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ0
    have hann : ∀ x ∈ E, φ.1 (edgeVec x) = 0 := by
      intro x hx
      have hmem : edgeVec x ∈ W := Submodule.subset_span ⟨x, Finset.mem_coe.mpr hx, rfl⟩
      exact (Submodule.mem_dualAnnihilator _).mp φ.2 _ hmem
    have hall : ∀ v, φ.1 (Pi.single v 1) = 0 := by
      intro v
      set C := (bipGraph E).connectedComponentMk v
      have hC : φ.1 (Pi.single C.out 1) = 0 := by
        have := congrFun hφ0 C; simpa [Φ] using this
      have hreach : (bipGraph E).Reachable C.out v := by
        have := C.out_eq
        exact SimpleGraph.ConnectedComponent.exact this
      obtain ⟨p⟩ := hreach
      exact annih_walk E _ hann p hC
    apply Subtype.ext
    apply (Pi.basisFun ℚ (A ⊕ B)).ext
    intro v
    simp only [Pi.basisFun_apply, Submodule.coe_zero, LinearMap.zero_apply]
    exact hall v
  have hle : Module.finrank ℚ W.dualAnnihilator ≤ Fintype.card (bipGraph E).ConnectedComponent := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card] at this
  omega

theorem card_cc_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Lw : Finset V) (D : ℕ) (hdeg : ∀ v, v ∉ Lw → D ≤ G.degree v) :
    (Fintype.card G.ConnectedComponent : ℝ) ≤ Lw.card + (Fintype.card V : ℝ) / (D + 1) := by
  classical
  set CL := (univ : Finset G.ConnectedComponent).filter fun C => C.out ∈ Lw ∧
    ∀ v, G.connectedComponentMk v = C → v ∈ Lw with hCL
  set CH := (univ : Finset G.ConnectedComponent).filter fun C => ¬ (C.out ∈ Lw ∧
    ∀ v, G.connectedComponentMk v = C → v ∈ Lw) with hCH
  have hsplit : Fintype.card G.ConnectedComponent = CL.card + CH.card := by
    rw [← Finset.card_univ, hCL, hCH, Finset.card_filter_add_card_filter_not]
  
  have hlow : CL.card ≤ Lw.card := by
    apply Finset.card_le_card_of_injOn (fun C => C.out)
    · intro C hC; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hC)).2.1
    · intro C _ C' _ h
      have := congrArg G.connectedComponentMk h
      have e1 : G.connectedComponentMk C.out = C := C.out_eq
      have e2 : G.connectedComponentMk C'.out = C' := C'.out_eq
      rw [← e1, ← e2]; exact this
  
  have hsize : ∀ C ∈ CH, D + 1 ≤ (univ.filter fun v => G.connectedComponentMk v = C).card := by
    intro C hC
    have hC' := (Finset.mem_filter.mp hC).2
    obtain ⟨v0, hv0⟩ : ∃ v0, G.connectedComponentMk v0 = C ∧ v0 ∉ Lw := by
      by_contra hcon
      push Not at hcon
      apply hC'
      exact ⟨hcon _ C.out_eq, fun v hv => hcon v hv⟩
    have hsub : insert v0 (G.neighborFinset v0) ⊆ univ.filter fun v => G.connectedComponentMk v = C := by
      intro v hv
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | hv
      · exact hv0.1
      · rw [← hv0.1]; exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hv).symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset])] at hcard
    have := hdeg v0 hv0.2
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  have hsum : ∑ C ∈ CH, (univ.filter fun v => G.connectedComponentMk v = C).card ≤ Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset G.ConnectedComponent))
      (f := G.connectedComponentMk) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hhigh : (CH.card : ℝ) * (D + 1) ≤ Fintype.card V := by
    have : CH.card * (D + 1) ≤ Fintype.card V := by
      calc CH.card * (D + 1) = ∑ C ∈ CH, (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hsize
        _ ≤ _ := hsum
    exact_mod_cast this
  have hD : (0 : ℝ) < D + 1 := by positivity
  have hhigh' : (CH.card : ℝ) ≤ Fintype.card V / (D + 1) := by
    rw [le_div_iff₀ hD]; exact hhigh
  rw [hsplit]; push_cast
  have : (CL.card : ℝ) ≤ Lw.card := by exact_mod_cast hlow
  linarith

end Scholz.S9_12
