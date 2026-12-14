import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.Defs2

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Defs3 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

def SumPackage : Prop :=
  ∃ (C : ℝ) (B : ℕ) (N₀ : ℕ), 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → ∃ g : ℕ → ℂ,
    (∀ α : ℝ, ‖expSum vM N α - expSum g N α‖ ≤
        C * (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log N) ^ B) ∧
    (∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤ C * N * Real.log N) ∧
    (∑ m ∈ Icc 1 N, ‖g m‖ ^ 2 ≤ C * N * Real.log N) ∧
    (∀ n : ℕ, N ≤ 2 * n → n ≤ N → Even n →
        (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) →
        (N : ℝ) / 8 ≤ ‖addCount vM vM N n - addCount g g N n‖)

def DiffPackage : Prop :=
  ∃ (C : ℝ) (B : ℕ) (N₀ : ℕ), 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → ∃ g : ℕ → ℂ,
    (∀ α : ℝ, ‖expSum vM N α - expSum g N α‖ ≤
        C * (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log N) ^ B) ∧
    (∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤ C * N * Real.log N) ∧
    (∑ m ∈ Icc 1 N, ‖g m‖ ^ 2 ≤ C * N * Real.log N) ∧
    (∀ h : ℕ, N ≤ 4 * h → 2 * h ≤ N → Even h →
        (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ N ∧ p + h = q) →
        (N : ℝ) / 8 ≤ ‖subCount vM vM N h - subCount g g N h‖)

end Goldbach
