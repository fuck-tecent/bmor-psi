import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpanData
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.MomentChecks
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.TruncatedMoments
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GramMoments

namespace AquilaSpline
namespace KernelCert

def fastBare (q : ℕ) (t : ℤ) : ℤ :=
  if t < 0 then -Fit.gramNumerator q 4194304 t else
  let k := (4*t/4194304).toNat
  if 128 ≤ k then 0 else
  if q=1 then -Fit.evalOne 4194304 (4*t) (Fit.moment k)
  else -Fit.evalFive 4194304 (4*t) (Fit.moment k)

def fullPoly (q : ℕ) (x y : ℤ) : ℤ :=
  if q=1 then x*(850096067178823936) else x^5*(850096067178823936)+10*x^3*y^2*(-8457946032188172453687432)+5*x*y^4*(-2864785919849108040429024382152)

def fastTerm (q : ℕ) (x y : ℤ) : ℤ :=
  if x < -(1024*y) then 0 else if 1024*y ≤ x then fullPoly q x y
  else momentPoly q x y (cumMoment (cutCount x y))

def fastSpec (q : ℕ) (l t : ℤ) : ℤ :=
  -spanSum (fun d ↦ fastTerm q (d*4194304-4*t) (4*(l/16)))

end KernelCert
end AquilaSpline
