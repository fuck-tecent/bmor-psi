import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalMain.PrimeNumberTheoremAnd.Erdos970.HadamardSupport
import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalMain.Jacobsthal.Siegel.DirichletRealZeroBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.Jacobsthal.Siegel.DirichletRealZeroBoundProof

-/

namespace OAI

namespace Erdos970
open scoped OAI.Erdos970

section
namespace WeightedTorusJets

end WeightedTorusJets

end

section
theorem WeightedTorusJets.dirichletRealZeroBound_proof :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) →
        ∀ β : ℝ,
          (0 < β ∧ β < 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0) →
            c ≤ (1 - β) * Real.log (q : ℝ) := by
  exact WeightedTorusJets.dirichlet_real_zero_bound

end

end Erdos970

end OAI
