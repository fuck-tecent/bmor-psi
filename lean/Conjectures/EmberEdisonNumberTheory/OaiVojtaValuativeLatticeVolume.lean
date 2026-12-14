import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaValuativeLatticeVolume.Unbounded_Switch_ValuativeDomination

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Copyright (c) 2019 Johannes Hölzl. All rights reserved.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaValuativeLatticeVolume :
    (∀ {K I : Type} [Field K] [Fintype I] (O : ValuationSubring K)
      {M : Type} [AddCommGroup M] [Module O M]
      (vol : M [⋀^I]→ₗ[O] K) (u v : I → M),
      vol u ≠ 0 → (∀ i, v i ∈ Submodule.span O (Set.range u)) →
      O.valuation (vol v) ≤ O.valuation (vol u) ∧
        (O.valuation (vol v) = O.valuation (vol u) →
          Submodule.span O (Set.range u) = Submodule.span O (Set.range v))) := by
  intro K I _ _ O M _ _ vol u v hu hv
  exact OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination.volume O vol u v hu hv
