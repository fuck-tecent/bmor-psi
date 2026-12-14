import Mathlib

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/FracDyadDef.lean, Apache-2.0. -/
open Finset
namespace FIGold

-- FracDyad.lean, all signs in h and A includes the factor f.
def fracDet {k : ℕ} (t : Fin k → ℤ × ℕ) : ℤ :=
  ∑ i, (t i).1 * ∏ j ∈ univ.erase i, ((t j).2 : ℤ)

end FIGold
