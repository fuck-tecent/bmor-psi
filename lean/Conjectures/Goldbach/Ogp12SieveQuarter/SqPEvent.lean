import Conjectures.Goldbach.Ogp12SieveShift.SsPEvent

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux GaussianChen Finset
open scoped Classical
noncomputable section

def sqPrimeB (X q : ℕ) :=
  (ssPrimeB X q 1).filter fun w => ¬ (2:ℤ) ∣ w.re ∧ gnorm w % 8 = 5

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
