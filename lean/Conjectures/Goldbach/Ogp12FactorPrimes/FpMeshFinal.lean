import Conjectures.Goldbach.Ogp12FactorPrimes.FpMesh
import Conjectures.Goldbach.Ogp12FiPrimes.Assembly

namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiPrimes_aux Conjectures.Goldbach.Ogp12FactorWeighted_aux

theorem fp_weighted_of_endpoint (h : ∀ ξ γ, Region ξ γ → FpEndpoint ξ γ)
    {θ σ : ℝ} (hr : Region θ σ) (J C : ℝ) : FpWeighted θ σ J C :=
  fp_weighted_from_mesh ⟨primeErr_zero, prime_mesh_single, primeErr_le_two_total⟩ h hr J C

end Conjectures.Goldbach.Ogp12FactorPrimes_aux
