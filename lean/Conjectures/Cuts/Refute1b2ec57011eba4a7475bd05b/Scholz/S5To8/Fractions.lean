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
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.FormalSpace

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

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem two_rpow_eq_one {x : ℝ} (h : (2:ℝ) ^ x = 1) : x = 0 := by
  have h1 : (2:ℝ) ^ x ≤ (2:ℝ) ^ (0:ℝ) := by rw [h, Real.rpow_zero]
  have h2 : (2:ℝ) ^ (0:ℝ) ≤ (2:ℝ) ^ x := by rw [h, Real.rpow_zero]
  rw [Real.rpow_le_rpow_left_iff (by norm_num)] at h1 h2
  linarith

structure FracId (σ ι κ : Type*) where
  P : Finset ι
  J : Finset κ
  E : ι → ZV σ
  I : ι → Finset κ
  Num : κ → ZV σ
  Den : κ → ZV σ
  F : ZV σ

namespace FracId

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (D : FracId σ ι κ)

noncomputable def lhs (ψ : ZV σ → ℝ) : ℝ :=
  ∑ π ∈ D.P, (2:ℝ) ^ (-ψ (D.E π)) *
    ∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-ψ (D.Num j))) / (1 - (2:ℝ) ^ (-ψ (D.Den j)))

noncomputable def rhs (ψ : ZV σ → ℝ) : ℝ := 1 - (2:ℝ) ^ (-ψ D.F)

def Holds (ψ : ZV σ → ℝ) : Prop := D.lhs ψ = D.rhs ψ

noncomputable def act (val : σ → ℤ) : ZV σ → ℝ := fun x => ((evZ val x : ℤ) : ℝ)

theorem prod_one_sub_two_rpow (K : Finset κ) (y : κ → ℝ) :
    ∏ j ∈ K, (1 - (2:ℝ) ^ (-y j)) =
      ∑ S ∈ K.powerset, (-1:ℝ) ^ S.card * (2:ℝ) ^ (-∑ j ∈ S, y j) := by
  have h := Finset.prod_add (fun j => -(2:ℝ) ^ (-y j)) (fun _ => (1:ℝ)) K
  simp only [Finset.prod_const_one, mul_one] at h
  rw [show ∏ j ∈ K, (1 - (2:ℝ) ^ (-y j)) = ∏ j ∈ K, (-(2:ℝ) ^ (-y j) + 1) from
    Finset.prod_congr rfl (fun _ _ => by ring), h]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_neg, ← Real.rpow_sum_of_pos (by norm_num), Finset.sum_neg_distrib]

def yv (I : Finset κ) (j : κ) : ZV σ := if j ∈ I then D.Num j else D.Den j

def idx : Finset ((ι × Finset κ) ⊕ (Finset κ × Bool)) :=
  (D.P ×ˢ D.J.powerset).disjSum (D.J.powerset ×ˢ Finset.univ)

def coef (_D : FracId σ ι κ) : (ι × Finset κ) ⊕ (Finset κ × Bool) → ℤ := fun t =>
  match t with
  | Sum.inl (_, S) => (-1) ^ S.card
  | Sum.inr (S, false) => -(-1) ^ S.card
  | Sum.inr (S, true) => (-1) ^ S.card

def expo : (ι × Finset κ) ⊕ (Finset κ × Bool) → ZV σ
  | Sum.inl (π, S) => -(D.E π + ∑ j ∈ S, D.yv (D.I π) j)
  | Sum.inr (S, false) => -(∑ j ∈ S, D.Den j)
  | Sum.inr (S, true) => -(D.F + ∑ j ∈ S, D.Den j)

set_option maxHeartbeats 1000000 in
theorem signed_eq (hI : ∀ π ∈ D.P, D.I π ⊆ D.J) (ψ : ZV σ → ℝ)
    (hadd : ∀ x y, ψ (x + y) = ψ x + ψ y) (hneg : ∀ x, ψ (-x) = - ψ x)
    (hzero : ψ 0 = 0)
    (hden : ∀ j ∈ D.J, (1 - (2:ℝ) ^ (-ψ (D.Den j))) ≠ 0) :
    ∑ t ∈ D.idx, (D.coef t : ℝ) * (2:ℝ) ^ ψ (D.expo t) =
      (D.lhs ψ - D.rhs ψ) * ∏ j ∈ D.J, (1 - (2:ℝ) ^ (-ψ (D.Den j))) := by
  classical
  have hsum : ∀ (S : Finset κ) (f : κ → ZV σ), ψ (∑ j ∈ S, f j) = ∑ j ∈ S, ψ (f j) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [hzero]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  unfold idx
  rw [Finset.sum_disjSum, Finset.sum_product, Finset.sum_product]
  
  have hL : ∑ π ∈ D.P, ∑ S ∈ D.J.powerset, (D.coef (Sum.inl (π, S)) : ℝ) *
      (2:ℝ) ^ ψ (D.expo (Sum.inl (π, S))) =
      D.lhs ψ * ∏ j ∈ D.J, (1 - (2:ℝ) ^ (-ψ (D.Den j))) := by
    unfold lhs
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π hπ
    
    have hsplit : ∏ j ∈ D.J, (1 - (2:ℝ) ^ (-ψ (D.Den j))) =
        (∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-ψ (D.Den j)))) *
          ∏ j ∈ D.J \ D.I π, (1 - (2:ℝ) ^ (-ψ (D.Den j))) := by
      rw [← Finset.prod_sdiff (hI π hπ), mul_comm]
    have hfrac : (∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-ψ (D.Num j))) / (1 - (2:ℝ) ^ (-ψ (D.Den j)))) *
        ∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-ψ (D.Den j))) =
        ∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-ψ (D.Num j))) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      exact div_mul_cancel₀ _ (hden j (hI π hπ hj))
    have hy : ∏ j ∈ D.J, (1 - (2:ℝ) ^ (-ψ (D.yv (D.I π) j))) =
        (∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-ψ (D.Num j)))) *
          ∏ j ∈ D.J \ D.I π, (1 - (2:ℝ) ^ (-ψ (D.Den j))) := by
      rw [← Finset.prod_sdiff (hI π hπ), mul_comm]
      congr 1
      · apply Finset.prod_congr rfl
        intro j hj
        simp [yv, hj]
      · apply Finset.prod_congr rfl
        intro j hj
        simp [yv, (Finset.mem_sdiff.mp hj).2]
    have hkey : (2:ℝ) ^ (-ψ (D.E π)) * (∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-ψ (D.Num j))) /
        (1 - (2:ℝ) ^ (-ψ (D.Den j)))) * ∏ j ∈ D.J, (1 - (2:ℝ) ^ (-ψ (D.Den j))) =
        (2:ℝ) ^ (-ψ (D.E π)) * ∏ j ∈ D.J, (1 - (2:ℝ) ^ (-ψ (D.yv (D.I π) j))) := by
      rw [hsplit, hy, ← hfrac]; ring
    rw [hkey, prod_one_sub_two_rpow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    simp only [coef, expo, hneg, hadd, hsum]
    push_cast
    rw [neg_add, Real.rpow_add (by norm_num)]
    ring
  have hR : ∑ S ∈ D.J.powerset, ∑ b : Bool, (D.coef (Sum.inr (S, b)) : ℝ) *
      (2:ℝ) ^ ψ (D.expo (Sum.inr (S, b))) =
      -(D.rhs ψ * ∏ j ∈ D.J, (1 - (2:ℝ) ^ (-ψ (D.Den j)))) := by
    unfold rhs
    rw [prod_one_sub_two_rpow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [Fintype.sum_bool]
    simp only [coef, expo, hneg, hadd, hsum]
    push_cast
    rw [neg_add, Real.rpow_add (by norm_num)]
    ring
  rw [hL, hR]
  ring

theorem transfer (val : σ → ℤ) (R c0 g : ℕ) (hI : ∀ π ∈ D.P, D.I π ⊆ D.J)
    (hcoef : ∀ t ∈ D.idx, ∀ o, |D.expo t o| ≤ c0)
    (hA : ((D.P.card + 2) * 2 ^ D.J.card : ℤ) < 2 ^ g)
    (hR : 2 * c0 + D.idx.card * g ≤ R)
    (hact : D.Holds (act val)) (hactden : ∀ j ∈ D.J, evZ val (D.Den j) ≠ 0)
    (A : Assignment val R) (hden : ∀ j ∈ D.J, A.z (D.Den j) ≠ 0) :
    D.Holds A.z := by
  classical
  have hden' : ∀ j ∈ D.J, (1 - (2:ℝ) ^ (-A.z (D.Den j))) ≠ 0 := by
    intro j hj h
    have : (2:ℝ) ^ (-A.z (D.Den j)) = 1 := by linarith
    have := two_rpow_eq_one this
    exact hden j hj (by linarith)
  have hactden' : ∀ j ∈ D.J, (1 - (2:ℝ) ^ (-(act val) (D.Den j))) ≠ 0 := by
    intro j hj h
    have : (2:ℝ) ^ (-(act val) (D.Den j)) = 1 := by linarith
    have h1 := two_rpow_eq_one this
    apply hactden j hj
    unfold act at h1
    exact_mod_cast (by linarith : ((evZ val (D.Den j) : ℤ) : ℝ) = 0)
  
  have hs0 : ∑ t ∈ D.idx, (D.coef t : ℝ) * (2:ℝ) ^ ((evZ val (D.expo t) : ℤ) : ℝ) = 0 := by
    have := D.signed_eq hI (act val) (fun x y => by simp [act, evZ_add])
      (fun x => by simp [act, evZ, Finset.sum_neg_distrib])
      (by simp [act, evZ]) hactden'
    rw [show (D.lhs (act val) - D.rhs (act val)) = 0 by rw [hact]; ring, zero_mul] at this
    exact this
  have habs : ∑ t ∈ D.idx, |D.coef t| < 2 ^ g := by
    have h1 : ∀ t, |D.coef t| = 1 := by
      intro t
      rcases t with ⟨π, S⟩ | ⟨S, b⟩
      · simp [coef]
      · cases b <;> simp [coef]
    simp only [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : D.idx.card = D.P.card * 2 ^ D.J.card + 2 ^ D.J.card * 2 := by
      simp [idx, Finset.card_disjSum, Finset.card_product, Finset.card_powerset]
    rw [hcard]
    push_cast
    linarith
  have := transfer_signed val R D.idx D.coef D.expo c0 g hcoef hs0 habs hR A
  have heq := D.signed_eq hI A.z A.z_add A.z_neg A.z_zero hden'
  rw [this] at heq
  have hprod : ∏ j ∈ D.J, (1 - (2:ℝ) ^ (-A.z (D.Den j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hden'
  have := (mul_eq_zero.mp heq.symm).resolve_right hprod
  unfold Holds
  linarith

end FracId

end Scholz.S58
