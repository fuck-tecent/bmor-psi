import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridChecks
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SplineNodes

noncomputable section

namespace AquilaSpline
namespace Mesh

structure EndpointBounds : Prop where
  none : Fit.nodeSize 5 5 Fit.Bvec ≤ (tickQ noneTick : ℝ)
  one : Fit.oneNodes 31 5 ≤ (tickQ oneTick : ℝ)
  short : ∀ k : ℕ, k < 192 →
    Fit.nodeSize (gridReal k) (gridReal (k+1)) Fit.B2vec ≤ (tickQ (shortTick k) : ℝ)
  left : ∀ k : ℕ, 192 ≤ k → k < 456 →
    Fit.innerNodes 31 (gridReal k) (gridReal (k+1)) (gridReal k) ≤ (tickQ (leftTick k) : ℝ)
  right : ∀ k : ℕ, 192 ≤ k → k < 456 →
    Fit.innerNodes 31 (gridReal k) (gridReal (k+1)) (gridReal (k+1)) ≤ (tickQ (rightTick k) : ℝ)

end Mesh
end AquilaSpline
