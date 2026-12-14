import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Depart
import Conjectures.Goldbach.Ogp05DiskAll.Coords
import Conjectures.Goldbach.Ogp00ElliottAll.Trace18

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

def gs (z : G) : ℝ := ‖GaussianInt.toComplex z‖
def rankProduct (m : ℕ) : ℕ := (2*m)^2

lemma gs_zero : gs 0 = 0 := by simp [gs]

lemma gs_sum {α : Type*} (s : Finset α) (f : α → G) :
    gs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gs (f i) := by
  unfold gs
  rw [map_sum]
  exact norm_sum_le _ _

lemma gs_sub (x y : G) : gs (x-y) ≤ gs x + gs y := by
  unfold gs
  rw [map_sub]
  exact norm_sub_le _ _

lemma gs_mul (x y : G) : gs (x*y) = gs x * gs y := by
  simp only [gs, map_mul, norm_mul]

lemma gs_le (x : G) {k : ℕ} (h : gnorm x ≤ k) : gs x ≤ k := by
  have h' : gs x ^2 ≤ k := by
    rw [show gs x ^ 2 = GaussDisk.N x from (GaussDisk.N_sq x).symm, GaussDisk.N_nat]
    exact_mod_cast h
  have : (k : ℝ) ≤ (k : ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

section MWalksColumnCoefficientBounds

open Finset Matrix

namespace SignedStep

end SignedStep

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

lemma integerColumnDeparture_abs_sum_le (label : ℕ → α) (t : ℕ → G) (n : ℕ) :
    (∑ z, gs (integerColumnDeparture label t n z)) ≤ ∑ a ∈ range n, gs (t a) := by
  calc
    _ ≤ ∑ z, ∑ a ∈ range n, gs (if label a = z then t a else 0) := by
      apply sum_le_sum
      intro z _
      exact gs_sum _ _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      simp only [apply_ite gs, gs_zero]
      simp [eq_comm]

omit [Fintype ρ] [DecidableEq ρ] in
lemma columnDifference_abs_sum_le (label : ℕ → α) (t : ℕ → G)
    (left right : ρ → ℕ) (i : ρ) :
    (∑ z, gs (columnDifference label t left right i z)) ≤
      (∑ a ∈ range (left i), gs (t a)) + ∑ a ∈ range (right i), gs (t a) := by
  calc
    _ ≤ ∑ z, (gs (integerColumnDeparture label t (left i) z) +
          gs (integerColumnDeparture label t (right i) z)) := by
      apply sum_le_sum
      intro z _
      exact gs_sub _ _
    _ = _ := sum_add_distrib
    _ ≤ _ := add_le_add (integerColumnDeparture_abs_sum_le label t (left i))
      (integerColumnDeparture_abs_sum_le label t (right i))

omit [Fintype ρ] [DecidableEq ρ] in
lemma columnDifference_abs_sum_le_uniform (label : ℕ → α) (t : ℕ → G)
    (left right : ρ → ℕ) (N T : ℕ)
    (hl : ∀ i, left i ≤ N) (hr : ∀ i, right i ≤ N)
    (ht : ∀ a < N, gs (t a) ≤ (T : ℝ)) (i : ρ) :
    (∑ z, gs (columnDifference label t left right i z)) ≤ (2 * N * T : ℕ) := by
  have hprefix (n : ℕ) (hn : n ≤ N) : (∑ a ∈ range n, gs (t a)) ≤ (N * T : ℕ) := by
    calc
      _ ≤ ∑ _a ∈ range n, (T : ℝ) :=
        sum_le_sum (fun a ha => ht a ((mem_range.mp ha).trans_le hn))
      _ = (n : ℝ) * T := by simp
      _ ≤ (N : ℝ) * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
      _ = _ := by simp
  have h := (columnDifference_abs_sum_le label t left right i).trans
    (add_le_add (hprefix _ (hl i)) (hprefix _ (hr i)))
  convert h using 1
  push_cast
  ring

omit [DecidableEq ρ] in
lemma primeDifference_natAbs_le (P : Finset G) (Q : ℕ) (hQ : ∀ p ∈ P, gnorm p ≤ Q)
    (w : ρ → α → G) (pivot : ρ → α) (hp : Function.Injective pivot)
    (B : ℕ) (hrow : ∀ i, (∑ z, gs (w i z)) ≤ (B : ℝ))
    (y z : ρ → P) (i : ρ) :
    gnorm (primeDifference P (fun i j => w i (pivot j)) y z i) ≤ rankProduct (B * Q) := by
  have hdelta (j : ρ) : gs ((y j).val - (z j).val) ≤ 2*(Q : ℝ) := by
    have hy := gs_le _ (hQ _ (y j).property)
    have hz := gs_le _ (hQ _ (z j).property)
    unfold gs at *
    rw [map_sub]
    linarith [norm_sub_le (GaussianInt.toComplex (y j).val) (GaussianInt.toComplex (z j).val)]
  have hpivot : (∑ j, gs (w i (pivot j))) ≤ (B : ℝ) := by
    calc
      _ = ∑ a ∈ univ.image pivot, gs (w i a) := (sum_image (fun _ _ _ _ h => hp h)).symm
      _ ≤ ∑ a, gs (w i a) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := hrow i
  have bound : gs (primeDifference P (fun i j => w i (pivot j)) y z i) ≤
      2 * ((B : ℝ)*Q) := by
    change gs (∑ j, w i (pivot j) * ((y j).val - (z j).val)) ≤ _
    calc
      _ ≤ ∑ j, gs (w i (pivot j) * ((y j).val - (z j).val)) := gs_sum _ _
      _ ≤ ∑ j, gs (w i (pivot j)) * (2*(Q : ℝ)) := by
        apply sum_le_sum
        intro j _
        rw [gs_mul]
        exact mul_le_mul_of_nonneg_left (hdelta j) (norm_nonneg _)
      _ = (∑ j, gs (w i (pivot j))) * (2*Q) := (sum_mul univ _ _).symm
      _ ≤ (B : ℝ) * (2*Q) := mul_le_mul_of_nonneg_right hpivot (by positivity)
      _ = _ := by ring
  rw [← Nat.cast_le (α := ℝ), ← GaussDisk.N_nat, GaussDisk.N_sq, rankProduct]
  push_cast
  exact pow_le_pow_left₀ (norm_nonneg _) bound 2

end MWalksColumnCoefficientBounds
section MWalksHighRankWordEvents

open Finset

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

theorem column_difference_rank_probability
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (μ : FiniteLaw P)
    (label : ℕ → α) (t : ℕ → G) (left right : ρ → ℕ) (control : ρ → α)
    (hind : LinearIndependent ℂ (Sum.elim
      (fun i => formalDeparture label (fun a => (t a : ℂ)) (left i) -
        formalDeparture label (fun a => (t a : ℂ)) (right i))
      (fun i => Pi.basisFun ℂ α (control i))))
    (N T Q : ℕ) (hl : ∀ i, left i ≤ N) (hr : ∀ i, right i ≤ N)
    (ht : ∀ a < N, gs (t a) ≤ (T : ℝ)) (hQ : ∀ p ∈ P, gnorm p ≤ Q)
    (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a) :
    (FiniteLaw.independent (fun _ : α => μ)).probability (fun x =>
      ∀ i, ((x (control i)).val : G) ∣
        ∑ z, columnDifference label t left right i z * ((x z).val : G)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 (rankProduct (2 * N * T * Q)) : ℝ))) ^ Fintype.card ρ) := by
  have hind' : LinearIndependent ℂ (Sum.elim
      (fun i z => (columnDifference label t left right i z : ℂ))
      (fun i => Pi.basisFun ℂ α (control i))) := by
    have heq : (fun i z => (columnDifference label t left right i z : ℂ)) =
        (fun i => formalDeparture label (fun a => (t a : ℂ)) (left i) -
          formalDeparture label (fun a => (t a : ℂ)) (right i)) := by
      funext i
      exact columnDifference_cast label t left right i
    rw [heq]
    exact hind
  apply independent_pairs_prime_rank_bound P hP μ
    (columnDifference label t left right) control hind' (rankProduct (2 * N * T * Q)) a ha hatom
  intro pivot hp _ y z i
  exact primeDifference_natAbs_le P Q hQ (columnDifference label t left right)
    pivot hp (2 * N * T) (columnDifference_abs_sum_le_uniform label t left right N T hl hr ht) y z i

theorem high_rank_column_event_bound
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (μ : FiniteLaw P)
    (label : ℕ → α) (t : ℕ → G) (left right : ρ → ℕ) (control : ρ → α)
    (hind : LinearIndependent ℂ (Sum.elim
      (fun i => formalDeparture label (fun a => (t a : ℂ)) (left i) -
        formalDeparture label (fun a => (t a : ℂ)) (right i))
      (fun i => Pi.basisFun ℂ α (control i))))
    (N T Q : ℕ) (hl : ∀ i, left i ≤ N) (hr : ∀ i, right i ≤ N)
    (ht : ∀ a < N, gs (t a) ≤ (T : ℝ)) (hQ : ∀ p ∈ P, gnorm p ≤ Q)
    (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (h : G) (word : (α → P) → List SignedStep) (base : (α → P) → G)
    (E : (α → P) → Prop)
    (hstep : ∀ x, E x → ∀ j < (word x).length,
      wordStepDisplacement h (word x) j = t j * ((x (label j)).val : G))
    (hleft : ∀ x, E x → ∀ i, left i ≤ (word x).length)
    (hright : ∀ x, E x → ∀ i, right i ≤ (word x).length)
    (hlit : ∀ x, E x → ∀ i,
      ((x (control i)).val : G) ∣ base x + wordDisplacement h ((word x).take (left i)))
    (hrit : ∀ x, E x → ∀ i,
      ((x (control i)).val : G) ∣ base x + wordDisplacement h ((word x).take (right i))) :
    (FiniteLaw.independent (fun _ : α => μ)).probability E ≤
      Real.sqrt ((a * (1 + (Nat.log 2 (rankProduct (2 * N * T * Q)) : ℝ))) ^ Fintype.card ρ) := by
  classical
  have hE (x : α → P) (hx : E x) : ∀ i, ((x (control i)).val : G) ∣
      ∑ z, columnDifference label t left right i z * ((x z).val : G) :=
    column_congruence_of_departure_divisibilities h (word x) (base x) label t
      (fun z => (x z).val) (hstep x hx) left right control (hleft x hx) (hright x hx)
      (hlit x hx) (hrit x hx)
  apply le_trans ?_ (column_difference_rank_probability P hP μ label t left right control
    hind N T Q hl hr ht hQ a ha hatom)
  unfold FiniteLaw.probability
  apply FiniteLaw.average_mono
  intro x
  by_cases hx : E x
  · simp [hx, hE x hx]
  · simp only [hx, ite_false]
    split_ifs <;> norm_num

end MWalksHighRankWordEvents
