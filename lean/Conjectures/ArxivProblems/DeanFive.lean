
import Mathlib
import Conjectures.ArxivProblems.DeanFive.Part13

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

theorem Conjectures.ArxivProblems.DeanFive : (by
  classical
  exact
    let k : ℕ := 5
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], k ≤ G.minDegree → ∃ (x : V) (P : G.Walk x x), P.IsCycle ∧ k ∣ P.length) := by
  dsimp only
  intro V _ _ G _ hG
  obtain ⟨m, ⟨v, w, hw, hlen⟩, hm⟩ := DeanK5.deanFromCOY DeanK5.coy4 V G hG
  exact ⟨v, w, hw, hlen.symm ▸ hm⟩
