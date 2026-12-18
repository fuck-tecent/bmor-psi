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
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.Vec18
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.GraphRank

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

namespace Scholz.S58

open Scholz.S9_12

def t0q : Fin (q ^ 2) := ⟨0, by have := four_le_q; positivity⟩

theorem mem_IncPairs {a : PLab} {b : LLab} : (a, b) ∈ IncPairs ↔ Inc a.1 b.1 := by
  simp [IncPairs]

theorem incAdj {a : PLab} {b : LLab} (h : Inc a.1 b.1) :
    (bipGraph IncPairs).Adj (Sum.inl a) (Sum.inr b) := by
  refine ⟨Sum.inl_ne_inr, Or.inl ⟨a, b, rfl, rfl, mem_IncPairs.mpr h⟩⟩

theorem reach_ll (a a' : PLab) : (bipGraph IncPairs).Reachable (Sum.inl a) (Sum.inl a') := by
  obtain ⟨L, h1, h2⟩ := exists_line a.1 a'.1
  exact (incAdj (b := (L, t0q)) h1).reachable.trans (incAdj (b := (L, t0q)) h2).reachable.symm

theorem reach_lr (a : PLab) (b : LLab) : (bipGraph IncPairs).Reachable (Sum.inl a) (Sum.inr b) := by
  obtain ⟨P, h1, _⟩ := exists_point b.1 b.1
  exact (reach_ll a (P, t0q)).trans (incAdj (a := (P, t0q)) h1).reachable

theorem incGraph_reach (u v : PLab ⊕ LLab) : (bipGraph IncPairs).Reachable u v := by
  rcases u with a | b <;> rcases v with a' | b'
  · exact reach_ll a a'
  · exact reach_lr a b'
  · exact (reach_lr a' b).symm
  · obtain ⟨P, h1, _⟩ := exists_point b.1 b.1
    exact (reach_lr (P, t0q) b).symm.trans (reach_lr (P, t0q) b')

theorem card_incCC : Fintype.card (bipGraph IncPairs).ConnectedComponent ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  intro C C'
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h u =>
    induction C' using SimpleGraph.ConnectedComponent.ind with
    | h v => exact SimpleGraph.ConnectedComponent.sound (incGraph_reach u v)

theorem card_LLab : Fintype.card LLab = m := by
  simp [LLab, card_Ln, m]

theorem finrank_inc_edge : 2 * m - 1 ≤
    Module.finrank ℚ (Submodule.span ℚ (edgeVec '' (IncPairs : Set (PLab × LLab)))) := by
  have h := finrank_edgeVec_ge (A := PLab) (B := LLab) IncPairs
  have hc := card_incCC
  rw [Fintype.card_sum, card_PLab, card_LLab] at h
  omega

def wInc (r : ℕ) (x : PLab × LLab) : Option (Sym2 r) → ℚ :=
  Pi.single (symC r) 1 - Pi.single (symA r x.1) 1 - Pi.single (symB r x.2) 1

def psiInc (r : ℕ) : (Option (Sym2 r) → ℚ) →ₗ[ℚ] ((PLab ⊕ LLab) → ℚ) where
  toFun v := fun s => Sum.elim (fun a => -v (symA r a)) (fun b => -v (symB r b)) s
  map_add' v w := by funext s; rcases s with a | b <;> simp <;> ring
  map_smul' c v := by funext s; rcases s with a | b <;> simp

theorem psiInc_wInc (r : ℕ) (x : PLab × LLab) : psiInc r (wInc r x) = edgeVec x := by
  funext s
  rcases s with a | b
  · simp only [psiInc, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, wInc, edgeVec, Pi.sub_apply,
      Pi.add_apply]
    rw [Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
    have h1 : symA r a ≠ symC r := symA_ne_symC r a
    have h2 : symA r a ≠ symB r x.2 := symA_ne_symB r a x.2
    have h3 : (Sum.inl a : PLab ⊕ LLab) ≠ Sum.inr x.2 := Sum.inl_ne_inr
    rw [if_neg h1, if_neg h2, if_neg h3]
    by_cases ha : a = x.1
    · subst ha; simp
    · rw [if_neg (fun h => ha ((symA_injective r) h)), if_neg (fun h => ha (Sum.inl_injective h))]
      simp
  · simp only [psiInc, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, wInc, edgeVec, Pi.sub_apply,
      Pi.add_apply]
    rw [Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
    have h1 : symB r b ≠ symC r := symB_ne_symC r b
    have h2 : symB r b ≠ symA r x.1 := fun h => symA_ne_symB r x.1 b h.symm
    have h3 : (Sum.inr b : PLab ⊕ LLab) ≠ Sum.inl x.1 := Sum.inr_ne_inl
    rw [if_neg h1, if_neg h2, if_neg h3]
    by_cases hb : b = x.2
    · subst hb; simp
    · rw [if_neg (fun h => hb ((symB_injective r) h)), if_neg (fun h => hb (Sum.inr_injective h))]
      simp

theorem finrank_wInc (r : ℕ) : 2 * m - 1 ≤
    Module.finrank ℚ (Submodule.span ℚ (wInc r '' (IncPairs : Set (PLab × LLab)))) := by
  have h1 := finrank_inc_edge
  have hmap : Submodule.span ℚ (edgeVec '' (IncPairs : Set (PLab × LLab))) =
      (Submodule.span ℚ (wInc r '' (IncPairs : Set (PLab × LLab)))).map (psiInc r) := by
    rw [Submodule.map_span, ← Set.image_comp]
    congr 1
    apply Set.image_congr
    intro x _
    exact (psiInc_wInc r x).symm
  rw [hmap] at h1
  exact h1.trans (Submodule.finrank_map_le _ _)

theorem card_ge_of_cover (r : ℕ) {ι : Type*} [Fintype ι]
    (Λ : (ι → ℚ) →ₗ[ℚ] (Option (Sym2 r) → ℚ))
    (hcov : ∀ x ∈ IncPairs, wInc r x ∈ LinearMap.range Λ) :
    2 * m - 1 ≤ Fintype.card ι := by
  have h1 := finrank_wInc r
  have hle : Submodule.span ℚ (wInc r '' (IncPairs : Set (PLab × LLab))) ≤ LinearMap.range Λ := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hcov x (Finset.mem_coe.mp hx)
  have h2 := Submodule.finrank_mono hle
  have h3 := LinearMap.finrank_range_le Λ
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

end Scholz.S58
