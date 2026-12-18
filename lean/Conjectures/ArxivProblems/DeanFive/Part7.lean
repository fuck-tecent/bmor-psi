import Conjectures.ArxivProblems.DeanFive.Part6

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

section M7
namespace DeanK5
theorem deanFromCOY (coy : COY4) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 5 ≤ G.minDegree → ∃ m ∈ G.cycleLengths, 5 ∣ m:=by
  intro V _ _ G _ hmin
  by_contra hno
  have hG : Nf0 G:=noFive_iff_cycleLengths.mpr fun m hm hd=>hno ⟨m,hm,hd⟩
  obtain ⟨E,hE,⟨h⟩⟩:=qh6 coy G hmin hG
  have h3:=qan2 coy hE h
  have h4:=qaq2 coy hE h h3
  exact qag2 coy hE h h3 h4
end DeanK5
end M7
