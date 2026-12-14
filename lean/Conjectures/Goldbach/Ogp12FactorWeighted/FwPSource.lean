import Conjectures.Goldbach.Ogp12FactorWeighted.FwPBasic
import Conjectures.QuadraticPrimes.FiConicOperatorSpectralNorm

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

theorem intersections : Inter := by
  intro p _ a hp ha
  exact (Conjectures.QuadraticPrimes.FiConicOperatorSpectralNorm.1 p a hp ha).1

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
