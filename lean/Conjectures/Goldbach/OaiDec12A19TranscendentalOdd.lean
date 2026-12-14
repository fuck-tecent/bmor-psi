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
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/RiemannZetaValues.lean#L36
Use the joint independence theorem from B11 and restrict scalars to ℚ.
-/

theorem Conjectures.Goldbach.OaiDec12A19TranscendentalOdd : (by
  classical
  exact
    ∀ (n : ℕ), Transcendental ℚ (riemannZeta (2 * n + 3))) := by
  classical
  intro n
  have h := Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.transcendental (some n)
  exact h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
