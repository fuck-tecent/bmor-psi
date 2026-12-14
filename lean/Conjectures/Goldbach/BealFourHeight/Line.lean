import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Goldbach.BealFourHeight.Compare
import Conjectures.Goldbach.BealFourHeight.Degree
/-
Adapted from OpenAI/math (Apache License 2.0, https://github.com/openai/math).
Regrouped for version 4.36.0, with explicit instances and arithmetic proofs.
-/
-- Effective/Line/Nonvanishing.lean
section
namespace OAI.NumberTheory.ABC.Effective.Line

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem nonvanishing : Nonvanishing := by
  refine Specialize.reduction ABC.Count.auxBound ?_ restore
  intro s T _
  exact (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
    (fun _ h => Span.identity h)

end OAI.NumberTheory.ABC.Effective.Line
end
