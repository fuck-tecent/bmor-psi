import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part000Degree
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part008UniformBound
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part066UniformBoundOfObstruction
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part080WittPolynomial
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part092SavingsBound
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part178Nonexistence

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
section

/-!
# Linear forms and joint radical bounds

The Witt-polynomial estimate controls the degree of one exceptional equation.
Probe savings and the finite obstruction then give a linear-forms bound
with one constant for every number field. Applying it to marked lines
gives the joint radical estimate used in the Jacobian argument.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem uniformFormsBound : UniformFormsBound JetCount.exceptionalDegree :=
  uniformFormsBound_of_listObstruction JetCount.wittPolynomialBound
    ProbePlan.savingsBound FiniteObstruction.listObstruction

end OAI.NumberTheory.Vojta.Unbounded.LinearForms

end
