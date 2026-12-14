import Mathlib
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta

/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified for Goldbach on v4.36.0 from OpenAI/math
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/RiemannZetaValues.lean#L44
Use the joint independence theorem from B11 and restrict scalars to ℚ.
-/

open OAI.NumberTheory.Transcendence.MixedTate

theorem Conjectures.Goldbach.OaiDec12A20IrrationalOdd : (by
  classical
  exact
    ∀ (n : ℕ) (hn : 0 < n), ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x) := by
  classical
  intro n hn
  obtain _ | n := n
  · exact (Nat.lt_irrefl 0 hn).elim
  have he : (Hoffman.mzv [2 * n + 3] : ℂ) = riemannZeta (2 * n + 3) := by
    rw [Hoffman.mzv_singleton (by omega)]
    push_cast
    rfl
  refine ⟨Hoffman.mzv [2 * n + 3], ?_, ?_⟩
  · apply Transcendental.irrational
    apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
    change Transcendental ℚ (Hoffman.mzv [2 * n + 3] : ℂ)
    rw [he]
    have h := Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.transcendental (some n)
    exact h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  · rw [he]
    congr 1
    push_cast
    ring
