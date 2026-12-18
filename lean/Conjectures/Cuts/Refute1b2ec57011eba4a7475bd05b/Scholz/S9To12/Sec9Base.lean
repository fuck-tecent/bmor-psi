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
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.Defs
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.Cut
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.Num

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

variable {κ : Type*} [DecidableEq κ]

def eU (j : κ) : κ → ℚ := Pi.single j 1

lemma eU_apply (j j' : κ) : eU j j' = if j' = j then 1 else 0 := by
  unfold eU; rw [Pi.single_apply]

lemma eU_self (j : κ) : eU j j = 1 := by simp [eU]

lemma eU_ne {j j' : κ} (h : j' ≠ j) : eU j j' = 0 := by simp [eU, h]

lemma eU_inj {j j' : κ} (h : eU j = eU j') : j = j' := by
  by_contra hne
  have := congrFun h j
  rw [eU_self, eU_ne hne] at this
  exact one_ne_zero this

def Adj (x y : κ → ℚ) : Prop := ∃ j, x - y = eU j ∨ y - x = eU j

lemma adj_coord {x y : κ → ℚ} {j : κ} (h : x - y = eU j ∨ y - x = eU j) (j' : κ)
    (hj' : x j' ≠ y j') : j' = j := by
  by_contra hne
  rcases h with h | h
  · have := congrFun h j'; simp only [Pi.sub_apply, eU_ne hne] at this; exact hj' (by linarith)
  · have := congrFun h j'; simp only [Pi.sub_apply, eU_ne hne] at this; exact hj' (by linarith)

lemma adj_eq_of_coord {x y : κ → ℚ} (h : Adj x y) {j : κ} (hj : x j ≠ y j) :
    y = x - eU j ∨ y = x + eU j := by
  obtain ⟨j0, h0⟩ := h
  have := adj_coord h0 j hj
  subst this
  rcases h0 with h0 | h0
  · left; rw [← h0]; ring
  · right; rw [← h0]; ring

open Classical in
 
noncomputable def nbr (S : Finset (κ → ℚ)) (z : κ → ℚ) : Finset (κ → ℚ) :=
  S.filter fun s => Adj s z

noncomputable def deg (S : Finset (κ → ℚ)) (z : κ → ℚ) : ℕ := (nbr S z).card

open Classical in
 
theorem adj_pairs_bound (T : Finset (κ → ℚ)) (R : Finset ((κ → ℚ) × (κ → ℚ)))
    (hR : R ⊆ T ×ˢ T) (hadj : ∀ p ∈ R, Adj p.1 p.2) :
    (R.card : ℝ) ≤ 4 * T.card * Real.logb 2 T.card := by
  apply cut_bound (fun j (x : κ → ℚ) => x j) 4 (by norm_num) T.card T R le_rfl hR
  · intro p hp
    obtain ⟨j, hj⟩ := hadj p hp
    refine ⟨j, ?_⟩
    show p.1 j ≠ p.2 j
    intro h'
    rcases hj with h | h
    · have := congrFun h j; simp only [Pi.sub_apply, eU_self] at this
      rw [h', sub_self] at this; exact zero_ne_one this
    · have := congrFun h j; simp only [Pi.sub_apply, eU_self] at this
      rw [h', sub_self] at this; exact zero_ne_one this
  · intro x _ j
    
    have hsub : (R.filter fun p => (p.1 = x ∨ p.2 = x) ∧ p.1 j ≠ p.2 j) ⊆
        ({(x, x - eU j), (x, x + eU j), (x - eU j, x), (x + eU j, x)} : Finset _) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨hpR, hx, hj⟩ := hp'
      have ha := hadj p hpR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx with hx | hx
      · rcases adj_eq_of_coord ha hj with h | h
        · left; rw [hx] at h; exact Prod.ext hx h
        · right; left; rw [hx] at h; exact Prod.ext hx h
      · have ha' : Adj p.2 p.1 := by
          obtain ⟨j0, h0⟩ := ha; exact ⟨j0, h0.symm⟩
        rcases adj_eq_of_coord ha' (Ne.symm hj) with h | h
        · right; right; left; exact Prod.ext (by rw [h, hx]) hx
        · right; right; right; exact Prod.ext (by rw [h, hx]) hx
    have := (Finset.card_le_card hsub).trans (Finset.card_le_four)
    exact_mod_cast this

end Scholz.S9_12
