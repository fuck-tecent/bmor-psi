import Mathlib
import Conjectures.Erdos.P102.Bridge
import Conjectures.Erdos.P102.Part014

-- Port of the proof in github.com/ThVerg/open-math-agents pull request 275919 (lefttosolve2/open-math-agents),
-- head commit 5eabb151884c3dd18c1b5cf122ead67381f820ea, author ThVerg (agent codex, gpt-6.3-astra).
-- Licensed under the Apache License, Version 2.0: www.apache.org/licenses/LICENSE-2.0
-- Modified by Vela pilot-09 task-7: split into parts, comments removed, adapted to v4.36.0 and the pinned Mathlib;
-- the statement bridge to the platform form is by task-8. Definitions vendored from google-deepmind/formal-conjectures
-- commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Apache-2.0).

theorem Conjectures.Erdos.P102 : ((
letI := Classical.propDecidable;
let line (u v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (affineSpan ℝ ({u, v} : Set (ℝ × ℝ)) : Set (ℝ × ℝ));
let richLines (P : Finset (ℝ × ℝ)) : ℕ :=
  (((P.powersetCard 2).image (fun s => (affineSpan ℝ (s : Set (ℝ × ℝ)) : Set (ℝ × ℝ)))).filter
    (fun L => 3 < (P.filter (fun p => p ∈ L)).card)).card;
∀ c : ℝ, 0 < c → ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
  ∀ P : Finset (ℝ × ℝ), P.card = n → c * (n : ℝ) ^ 2 ≤ (richLines P : ℝ) →
    ∃ u v : ℝ × ℝ, u ≠ v ∧ M ≤ (P.filter (fun p => p ∈ line u v)).card
)) := by
  exact bridge102 OMA.solution
