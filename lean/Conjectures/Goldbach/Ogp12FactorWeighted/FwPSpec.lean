import Conjectures.Goldbach.Ogp12FactorWeighted.FwPE1
import Conjectures.QuadraticPrimes.FiE1Correlation

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

theorem spec_exists : ∃ C : ℝ, 0 ≤ C ∧ Spec C :=
  from_correlation Conjectures.QuadraticPrimes.FiE1Correlation

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
