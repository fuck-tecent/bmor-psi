import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Geometry
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P008
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14TorusSpec
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P002
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Reduction
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Local
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P017
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Config
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Steps
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P025
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P026
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P024
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P028
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P034
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P027
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P041
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P044
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P047
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P049
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P051
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P052
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P050
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P053
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P056
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P059
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P061
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P060
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P068
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P074
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P076
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Kalman
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Game
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Asymptotic
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14World
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P062
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- PadicLogarithms.Theorems
section
section

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assemblyStep

theorem OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled :
    OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
  @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled :
    OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled :
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled)

theorem OAI.NumberTheory.Transcendence.Compiler.Principle.assembled :
    OAI.NumberTheory.Transcendence.Compiler.Principle :=
  @OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled)

theorem OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled :
    OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple :=
  @OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep
    (@OAI.NumberTheory.Transcendence.Compiler.Principle.assembled)

theorem OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled :
    OAI.NumberTheory.Transcendence.LoopD.WorldScales :=
  @OAI.NumberTheory.Transcendence.LoopD.WorldScales.assemblyStep

theorem OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled :
    OAI.NumberTheory.Transcendence.LoopD.WorldLaw :=
  @OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw :=
  @OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw :=
  @OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled)
    (@OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.Independence :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.Independence.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled)
end
end

-- PadicLogarithms.AlgebraicIndependence
section
section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial NumberField



theorem algebraicIndependent_logarithms :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a) :=
  Independence.assembled

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
