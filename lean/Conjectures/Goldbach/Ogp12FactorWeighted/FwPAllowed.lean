import Conjectures.Goldbach.Ogp12FactorWeighted.FwPSelect
import Conjectures.Goldbach.Ogp12FactorWeighted.FwEndpoint
import Conjectures.Goldbach.Ogp12FactorWeighted.FwALine

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
open scoped Classical
noncomputable section

def fwGoodQ (X θ σ G : ℝ) (c : ℕ) :=
  (fwUnits X θ σ c).filter fun q => tau q ≤ G ^ 4 ∧ ¬ Badd (G^8) q

def fwGoodW (X α β G : ℝ) :=
  (fwDirections X α β).filter fun w => tau (rad w) ≤ G

def fwReject (X θ σ α β G : ℝ) (c : ℕ) (w : ℤ × ℤ) :=
  if w ∈ fwGoodW X α β G then fwUnits X θ σ c \ fwGoodQ X θ σ G c else fwUnits X θ σ c

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
