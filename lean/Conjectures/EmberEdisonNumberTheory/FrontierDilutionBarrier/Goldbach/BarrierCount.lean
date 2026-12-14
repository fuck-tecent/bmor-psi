import Conjectures.EmberEdisonNumberTheory.FrontierDilutionBarrier.Goldbach.BarrierDefs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.BarrierCount (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

theorem barrier_char_count_of : barrier_char_count := by
  intro M
  have h : ∀ q ∈ Icc 1 M, Nat.card (DirichletCharacter ℂ q) ≤ M := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have : NeZero q := ⟨by omega⟩
    rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    exact (Nat.totient_le q).trans hq.2
  calc ∑ q ∈ Icc 1 M, Nat.card (DirichletCharacter ℂ q)
      ≤ (Icc 1 M).card • M := Finset.sum_le_card_nsmul _ _ _ h
    _ = M * M := by simp
    _ = M ^ 2 := by ring

end Goldbach
