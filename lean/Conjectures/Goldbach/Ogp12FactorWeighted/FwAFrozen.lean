import Conjectures.Goldbach.Ogp12FactorWeighted.FwALine

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
noncomputable section

def fwFrozen (Q : Finset ℕ) (c : ℕ) (η : ℕ → ℂ) (d : ℕ → ℕ) (r : ℕ) (w : ℤ × ℤ)
    (f : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :=
  ∑ q ∈ Q with d q = r, η q * mask q c w f z

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
