import Conjectures.Erdos.P620.Defs
import Conjectures.Erdos.P620.Bridge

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

theorem Conjectures.Erdos.P620 : (
letI := Classical.propDecidable;
let tf (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powerset.filter
    (fun S : Finset (Fin n) => G.CliqueFreeOn (S : Set (Fin n)) 3)).sup Finset.card;
let f (n : ℕ) : ℕ := sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ tf n G = k};
Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (f n : ℝ))
  (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
) := by
  classical
  dsimp only
  refine Erdos620.Bridge.erdos_620_isTheta _ (fun n G M hK4 hM => ?_) (fun n m hm => ?_)
  · refine le_trans (Nat.sInf_le ⟨G, hK4, rfl⟩) ?_
    exact Finset.sup_le fun S hS => hM S (Finset.mem_filter.mp hS).2
  · refine le_csInf ⟨_, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), rfl⟩ ?_
    rintro k ⟨G, hK4, rfl⟩
    obtain ⟨S, hS, hcard⟩ := hm G hK4
    exact hcard.trans (Finset.le_sup (f := Finset.card) (by simpa using hS))
