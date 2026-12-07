import Mathlib

/-
Erdős Problem 620 (Erdős-Rogers Function f_{3,4})
Copyright 2026 Mira Leung and The Formal Conjectures Authors.
Source: https://github.com/miraleung/formal-conjectures-proofs (commit 13e63d0d62f1f6b03f537c230390d5db000374fe, erdos-620/)
Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Adapted for v4.36.0 and Conjectures.Erdos.P620 namespace.
-/

open Asymptotics Filter

namespace Erdos620

/-- The maximum number of vertices of an induced triangle-free subgraph of `G` -- that is, the
largest size of a vertex set of `G` spanning no triangle. -/
noncomputable def triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter
    (fun S : Finset V => G.CliqueFreeOn (S : Set V) 3)).sup Finset.card

/-- `f n` is the largest `m` such that every $K_4$-free graph on `n` vertices contains an
induced triangle-free subgraph on `m` vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ triangleFreeNumber G = k}

/-- Any triangle-free vertex set is a lower bound for `triangleFreeNumber`. -/
theorem card_le_triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hS : G.CliqueFreeOn (S : Set V) 3) : S.card ≤ triangleFreeNumber G := by
  classical
  unfold triangleFreeNumber
  exact Finset.le_sup (f := Finset.card) (by simpa using hS)

end Erdos620
