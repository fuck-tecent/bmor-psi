import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part114HoffmanBasis
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part003Spec
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part007Cancel
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part014Character
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part015Headline
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part018Defs
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part025Spec
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part026Spec
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part027LogScaled
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part029Defs
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part034Global
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part035Numeric
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part036Defs
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part037TransferSpec
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part046Obstruction
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part065CharacterInputs
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part077Path
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part085Obstruction
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part092Numerical
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part096PathSystem
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part116CloseG
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part120Descend
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part121Primes
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part123Final
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part124LogarithmIndependence
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part125Transfer

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence
section

/-! # Exponential And Logarithm Independence -/

section

theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Windows :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Supply :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid :=
  @OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox :=
  @OAI.NumberTheory.Transcendence.Exponential.Readout.assemblyStepReadout
    (@OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn :=
  @OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift :=
  @OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{u} :
    OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.{u} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assemblyStep.{u}
    (@OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{u} :
    OAI.NumberTheory.Transcendence.Exponential.LogAI.{u} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAI.assemblyStep.{u}
    (@OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{u})

end
end
