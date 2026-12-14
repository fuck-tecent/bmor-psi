import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Criterion
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldAssembly.Assembly
import Conjectures.JoshiAbc.OpenaiAbcSimultaneousTransport.Fold.SimultaneousTransport
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcPriceObstruction.Price.RepeatedTarget

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/OneTarget.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective

 
theorem one_target : Criterion :=
  Assembly.criterion_of_transport Fold.simultaneous_transport Price.obstruction

end OAI.NumberTheory.ABC.Effective
