import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.IndependentHeights

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.RothClass
section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [Fintype A]

theorem exists_isHeightIndependent_forall_le_rpow (f : A → K → ℝ) {X : Set K} (hX : X.Infinite)
    (hpos : ∀ a, ∀ β ∈ X, 0 < f a β) (hle : ∀ a, ∀ β ∈ X, f a β ≤ 1)
    {κ : ℝ} (hκ : 0 < κ)
    (happrox : ∀ β ∈ X, (∏ a, f a β) ≤ mulHeight₁ β ^ (-κ))
    (hheight : ∀ β ∈ X, 1 < mulHeight₁ β)
    {N : ℕ} (hN : 0 < N) (L M : ℝ) :
    ∃ lam : A → ℝ, (∀ a, 0 ≤ lam a) ∧ 1 - (Fintype.card A : ℝ) / N ≤ ∑ a, lam a ∧
      ∃ β : ℕ → K, (∀ j, β j ∈ X) ∧ IsHeightIndependent L M β ∧
        ∀ j a, f a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a) := by

  have hprod : ∀ β ∈ X, (∏ a, f a β) < 1 := fun β hβ ↦
    lt_of_le_of_lt (happrox β hβ) (Real.rpow_lt_one_of_one_lt_of_neg (hheight β hβ) (by linarith))
  set φ : A → K → ℝ := fun a β ↦ Real.logProfile (fun b ↦ f b β) a with hφdef
  have hφ0 : ∀ a, ∀ β ∈ X, 0 ≤ φ a β := fun a β hβ ↦
    Real.logProfile_nonneg (fun b ↦ hpos b β hβ) (fun b ↦ hle b β hβ) (hprod β hβ) a
  have hφsum : ∀ β ∈ X, ∑ a, φ a β = 1 := fun β hβ ↦
    Real.sum_logProfile (fun b ↦ hpos b β hβ) (hprod β hβ)
  obtain ⟨c, _, β, hβX, hβc, hβind⟩ :=
    exists_cellIndex_eq_and_isHeightIndependent φ hX hφ0
      (fun β hβ ↦ le_of_eq (hφsum β hβ)) N L M
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a ↦ (c a : ℝ) / N, fun a ↦ by positivity, ?_, β, hβX, hβind, fun j a ↦ ?_⟩
  · have h610 := Real.one_sub_card_div_lt_sum_cellIndex_div (y := fun a ↦ φ a (β 0)) hN
      (hφsum (β 0) (hβX 0))
    rw [hβc 0] at h610
    exact h610.le
  · have hβj := hβX j
    have hpos' : ∀ b, 0 < f b (β j) := fun b ↦ hpos b (β j) hβj
    have hprod0 : (0 : ℝ) < ∏ b, f b (β j) := Finset.prod_pos fun b _ ↦ hpos' b
    have hcell := Real.le_rpow_cellIndex_div (f := fun b ↦ f b (β j)) hN hpos'
      (fun b ↦ hle b (β j) hβj) (hprod (β j) hβj) a
    rw [show Real.logProfile (fun b ↦ f b (β j)) = fun a ↦ φ a (β j) from rfl, hβc j] at hcell
    refine le_trans hcell ?_
    calc (∏ b, f b (β j)) ^ ((c a : ℝ) / N)
        ≤ (mulHeight₁ (β j) ^ (-κ)) ^ ((c a : ℝ) / N) :=
          Real.rpow_le_rpow hprod0.le (happrox (β j) hβj) (by positivity)
      _ = mulHeight₁ (β j) ^ (-κ * ((c a : ℝ) / N)) := by
          rw [← Real.rpow_mul (le_of_lt (lt_trans zero_lt_one (hheight (β j) hβj)))]

end NumberField

end
