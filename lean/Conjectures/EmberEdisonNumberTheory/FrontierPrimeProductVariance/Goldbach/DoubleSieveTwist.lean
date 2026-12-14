import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.DoubleSieveDefs
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieveTwist (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

theorem ds_twisted_prefix_of : ds_twisted_prefix := by
  intro _
  obtain ⟨K, hK, h⟩ := Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix
  refine ⟨K, hK, ?_⟩
  intro q _ χ τ u hu
  by_cases hc : χ = 1
  · simpa only [if_pos hc, neg_mul] using h q χ τ u hu
  · simpa only [if_neg hc, neg_mul] using h q χ τ u hu

end Goldbach
