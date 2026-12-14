import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.DecayCore
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.LandauD
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Asym

open Filter
open scoped Topology
namespace CesOsc

/-- Monotonicity upgrades the real Mellin bound to the required pointwise decay. -/
theorem tendsto_mul_D {s : ℝ} (hs : hyp s) :
    Tendsto (fun t : ℝ => t * D t) (𝓝[>] 0) (𝓝 0) :=
  Decay.tendsto_of_good (good01_D_of_lowerD hs.1 (lowerD_of_hyp hs) 1 (by norm_num))

end CesOsc
