import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalMain.Jacobsthal.Conclusions.JacobsthalFromRootLower
import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalMain.Jacobsthal.Conclusions.SourceRootCompletion

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.Jacobsthal.Conclusions.QuadraticBound

-/

namespace OAI

namespace Erdos970
open scoped OAI.Erdos970

namespace Erdos970Final

theorem erdos_970_quadratic : NumberTheoryLean.Targets.JacobsthalQuadratic := by
  obtain ⟨c,hc,hLower⟩ := source_root_survivor_lower
  exact NumberTheoryLean.JacobsthalFromRootLower.jacobsthal_of_source_root_lower c hc
    (ErdosCorrectionLimit.sourceRootNode (1/100)) hLower

end Erdos970Final

end Erdos970

end OAI
