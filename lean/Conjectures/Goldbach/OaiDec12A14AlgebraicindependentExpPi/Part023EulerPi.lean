import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part000TatePi
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part001Option
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part002Pair
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part003Independence
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part004Columns
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part005Rank
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part006Spec
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part007Fourier
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part008Arc
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part009Transfer
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part010ConjugateSiegel
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part011Source
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part012Algebraic
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part013Exclude
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part014Lindemann
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part015Estimates
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part016Ramanujan
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part017Order
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part018Test
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part019Hermite
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part020Dimension
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part021Wronskian
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part022RankProof

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Proofs.EulerPi
section

/-! # Euler Pi -/

section

theorem OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ME.Rank.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.Rank :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.Rank.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.Rank.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.BasicExclusion.assembled :
    OAI.NumberTheory.Transcendence.Exponential.BasicExclusion :=
  @OAI.NumberTheory.Transcendence.Exponential.BasicExclusion.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.BasicExclusion.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpOverLog :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs :=
  @OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpAndPi :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled)

end
end
