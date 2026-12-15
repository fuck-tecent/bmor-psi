import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogUpper.ReciprocalPhaseUniform
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogUpper.ReciprocalTerminalSum

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter
namespace Problem337

 

theorem reciprocal_phase_local_power_saving (B : ℝ) (hB : 4 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (Z : ℝ) (L R : ℤ),
        U ^ (4 : ℕ) ≤ |Z| → |Z| ≤ U ^ B →
        U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
        ‖∑ n ∈ Finset.Icc L R, differencingPhase (Z / (n : ℝ))‖ ≤
          A * U ^ (1 - δ) := by
  exact reciprocal_phase_uniform_of_terminal reciprocal_terminal_bound_eventually B hB

end Problem337

end

end OAI
