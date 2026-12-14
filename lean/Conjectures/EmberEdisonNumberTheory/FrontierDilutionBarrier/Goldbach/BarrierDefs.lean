import Statements
import Conjectures.EmberEdisonNumberTheory.FrontierRowEnergy.Goldbach.Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.BarrierDefs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def barrierChoice (N : ℕ) (σ : Fin N → Fin 6) (m : ℕ) : ℕ :=
  if h : m < N then ((σ ⟨m, h⟩ : Fin 6) : ℕ) else 0

def barrierWeight (N : ℕ) (σ : Fin N → Fin 6) (n : ℕ) : ℝ :=
  if n < N ∧ n.Prime ∧ 2 * n ≠ N then
    if (N - n).Prime then
      (if barrierChoice N σ (min n (N - n)) % 3 = (if n ≤ N - n then 0 else 1)
        then 3 * Real.log n else 0)
    else
      (if barrierChoice N σ n % 2 = 0 then 2 * Real.log n else 0)
  else 0

def IsBarrierWeight (N : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ n, w n ≠ 0 → n.Prime ∧ n < N) ∧
  (∀ n, 0 ≤ w n ∧ w n ≤ 3 * primeLog n) ∧
  (∀ a b : ℕ, a + b = N → w a * w b = 0)

def barrierDev (w : ℕ → ℝ) (c : ℕ → ℂ) (y : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 y, (((w n - primeLog n : ℝ)) : ℂ) * c n

def barrierBound (N y : ℕ) : ℝ := 26 * Real.sqrt ((y : ℝ) + 1) * Real.log N

def charTest (q : ℕ) (χ : DirichletCharacter ℂ q) : ℕ → ℂ := fun n => χ (n : ZMod q)

def expTest (N k : ℕ) : ℕ → ℂ := fun n => e ((n : ℝ) * ((k : ℝ) / (N : ℝ) ^ 3))

def BarrierStatement : Prop :=
  ∀ N : ℕ, 17 ≤ N → ∃ w : ℕ → ℝ, IsBarrierWeight N w ∧
    (∀ q : ℕ, 1 ≤ q → q ≤ N ^ 2 → ∀ χ : DirichletCharacter ℂ q, ∀ y ≤ N,
      ‖barrierDev w (charTest q χ) y‖ ≤ barrierBound N y) ∧
    (∀ k ≤ N ^ 3, ∀ y ≤ N, ‖barrierDev w (expTest N k) y‖ ≤ barrierBound N y)

def BarrierGRHStatement : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 17 ≤ N → ∃ w : ℕ → ℝ,
    IsBarrierWeight N w ∧
    (∀ k ≤ N ^ 3, ∀ y ≤ N, ‖barrierDev w (expTest N k) y‖ ≤ barrierBound N y) ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ N ^ 2 → ∀ χ : DirichletCharacter ℂ q, ∀ y : ℕ, 2 ≤ y → y ≤ N →
      ‖(∑ n ∈ Icc 1 y, ((w n : ℝ) : ℂ) * χ (n : ZMod q)) - (if χ = 1 then (y : ℂ) else 0)‖ ≤
        C * Real.sqrt y * Real.log N ^ 2

def barrier_hoeffding : Prop :=
  ∀ (m : ℕ) (X : Fin m → Fin 6 → ℝ) (b : Fin m → ℝ) (V t : ℝ),
    (∀ i, ∑ k, X i k = 0) → (∀ i k, |X i k| ≤ b i) → (∑ i, b i ^ 2 ≤ V) → 0 < V → 0 ≤ t →
    ((univ.filter fun σ : Fin m → Fin 6 => t ≤ ∑ i, X i (σ i)).card : ℝ) ≤
      (6 : ℝ) ^ m * Real.exp (-(t ^ 2) / (2 * V))

def barrier_weight_basic : Prop :=
  ∀ (N : ℕ) (σ : Fin N → Fin 6), IsBarrierWeight N (barrierWeight N σ)

def barrier_decompose : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ c : ℕ → ℝ, (∀ n, |c n| ≤ 1) → ∀ y ≤ N,
    ∃ (X : Fin N → Fin 6 → ℝ) (b : Fin N → ℝ) (d₀ : ℝ),
      (∀ i, ∑ k, X i k = 0) ∧ (∀ i k, |X i k| ≤ b i) ∧
      (∑ i, b i ^ 2 ≤ 12 * ((y : ℝ) + 1) * Real.log N) ∧ |d₀| ≤ Real.log N ∧
      ∀ σ : Fin N → Fin 6,
        ∑ n ∈ Icc 1 y, (barrierWeight N σ n - primeLog n) * c n = ∑ i, X i (σ i) + d₀

def barrier_tail : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → ∀ y ≤ N,
    ((univ.filter fun σ : Fin N → Fin 6 =>
        barrierBound N y < ‖barrierDev (barrierWeight N σ) c y‖).card : ℝ) ≤
      4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6

def barrier_char_count : Prop :=
  ∀ M : ℕ, ∑ q ∈ Icc 1 M, Nat.card (DirichletCharacter ℂ q) ≤ M ^ 2

end

end Goldbach
