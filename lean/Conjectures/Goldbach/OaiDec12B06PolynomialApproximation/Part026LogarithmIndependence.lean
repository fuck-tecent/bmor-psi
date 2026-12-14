import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part099Affine
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part058Perfect
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part050Patching
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part040Analytic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part113Theorems
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part114HoffmanBasis
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part064Multiplicity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part056TorusInterpolation

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Proofs.LogarithmIndependence
section

/-! # Logarithm Independence -/

section

theorem OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled :
    OAI.NumberTheory.Transcendence.Curves.Shrinking :=
  @OAI.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCurve :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCurve.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)

end
end
