import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Defs2 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

def MovingWindowBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X m h : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
    3 ≤ X → m ≤ 4 * X ^ 2 → 1 ≤ h → h ≤ X →
    ∑ s ∈ Icc (X / 8) (3 * X),
        ‖(∑ n ∈ Ioc s (s + h), vM n * χ (n : ZMod m)) - (if χ = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
      C * (X : ℝ) * h * (Real.log (2 * X)) ^ B

def ProgressionSumBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
    (((range H).filter (fun j => n₀ + d * j ∈ sumFailures X)).card : ℝ) ≤
      C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B

noncomputable def diffFailuresAt (X : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun n => Even n ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q)

def ProgressionDiffBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
    (((range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X)).card : ℝ) ≤
      C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B

def SumEnergyBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ), 3 ≤ X → A ⊆ sumFailures X →
    ((A.card : ℝ)) ^ 4 ≤
      C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

def DiffEnergyBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ), 3 ≤ X → A ⊆ diffFailuresAt X →
    ((A.card : ℝ)) ^ 4 ≤
      C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

def DenseProgressionFromEnergy : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (A : Finset ℤ) (K : ℝ), A.Nonempty → 2 ≤ K →
    ((A.card : ℝ)) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
    ∃ (a d : ℤ) (H : ℕ), d ≠ 0 ∧ 1 ≤ H ∧
      Real.log (A.card : ℝ) ≤ c * (1 + Real.log K) ^ c * (1 + Real.log (H : ℝ)) ∧
      (H : ℝ) ≤ K ^ c * (((range H).filter (fun j : ℕ => a + d * (j : ℤ) ∈ A)).card : ℝ)

def SumSubrootBound : Prop :=
  ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)

def DiffSubrootBound : Prop :=
  ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
    ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η)

end Goldbach
