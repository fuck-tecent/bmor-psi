import Conjectures.EmberEdisonNumberTheory.OaiCatalanZetaLogDerivative.OrdinaryZetaContinuation

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanZetaLogDerivative :
    (∃ G : ℂ → ℂ, ContinuousOn G {s : ℂ | 1 ≤ s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        G s = LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s -
          1 / (s - 1)) := by
  refine ⟨CatalanPNT.CatalanOrdinaryZeta.vonMangoldtAux, CatalanPNT.CatalanOrdinaryZeta.continuousOn_vonMangoldtAux, ?_⟩
  intro s hs
  exact @CatalanPNT.CatalanOrdinaryZeta.eqOn_vonMangoldtAux s hs
