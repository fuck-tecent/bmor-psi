import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion.Decay
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv

/- Adapts single_pair_inversion_on_five_fourths and single_pair_contour_shift
from AlpogeRouteRatiosSqrtPrimitiveMellinInversion (commit 0e43c602,
blob 32553bac), keeping its kernel fixed while translating the two L arguments. -/
namespace ConcAnchorShift
open Complex Real Set Filter MeasureTheory Metric ArithmeticFunction
open ConcentratedKernel
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope (integrable_exp_neg_mul_abs)
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open scoped BigOperators Topology Classical
noncomputable section
def charPairKernel (N q : ℕ) [NeZero q] (χ₁ χ₂ : DirichletCharacter ℂ q) (α β : ℝ) (s t : ℂ) : ℂ :=
  (N : ℂ) ^ (s + t) * Wfn s t *
    (deriv χ₁.LFunction (s+(α:ℂ)) / χ₁.LFunction (s+(α:ℂ))) *
    (deriv χ₂.LFunction (t+(β:ℂ)) / χ₂.LFunction (t+(β:ℂ)))


end
end ConcAnchorShift
