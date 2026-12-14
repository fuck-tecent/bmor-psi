import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source ShortGoldbachDensity (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

noncomputable def shortPairPrimes (δ : ℝ) (X : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊((1+δ)/2)*(X:ℝ)⌋₊ \ Nat.primesLE ⌊(1/2:ℝ)*X⌋₊

theorem mem_shortPairPrimes {δ : ℝ} (hδ : 0 ≤ δ) {X p : ℕ} :
    p ∈ shortPairPrimes δ X ↔
      (X:ℝ)/2 < p ∧ (p:ℝ) ≤ (1+δ)*X/2 ∧ p.Prime := by
  have hlo : 0 ≤ (X:ℝ)/2 := by positivity
  have hhi : 0 ≤ (1+δ)*(X:ℝ)/2 := by positivity
  simp only [shortPairPrimes, mem_sdiff, Nat.mem_primesLE,
    show (1/2:ℝ)*X = (X:ℝ)/2 by ring,
    show ((1+δ)/2)*(X:ℝ) = (1+δ)*X/2 by ring, Nat.le_floor_iff hlo, Nat.le_floor_iff hhi]
  constructor
  · rintro ⟨⟨hu,hp⟩,hl⟩
    exact ⟨lt_of_not_ge (fun h => hl ⟨h,hp⟩),hu,hp⟩
  · rintro ⟨hl,hu,hp⟩
    exact ⟨⟨hu,hp⟩,fun h => hl.not_ge h.1⟩

end GoldbachBridge.RoughReflection
