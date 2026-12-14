import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieveNumericDefinitions (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

noncomputable section
abbrev DSTable := List ℕ → ℤ

def dsBoxesBetween : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, smin, _ => if smin = 0 then [([] : List ℕ)] else []
  | k+1, lo, smin, smax =>
    (List.range' lo (smax/(k+1) + 1 - lo)).flatMap fun b =>
      (dsBoxesBetween k b (smin - b) (smax - b)).map (b :: ·)

def dsSym (b : List ℕ) : ℕ := (b.dedup.map fun v => (b.count v).factorial).prod

def dsNeg (τ : DSTable) : DSTable := fun b => -τ b

def dsIH5 (σ : ℕ) : ℝ :=
  if σ = 1 ∨ σ = 4 then 1 / 24 else if σ = 2 ∨ σ = 3 then 11 / 24 else 0

end
end Goldbach
