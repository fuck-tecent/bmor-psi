import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.TransferLimit
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Decay
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.LandauD
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Poles

/-! Integrability and critical-line residues for the Mellin transform of `U`. -/

noncomputable section
open Filter
open scoped Topology
namespace CesOsc

theorem good01_U {s : ℝ} (hs : hyp s) {z : ℂ} (hz : 1 / 2 < z.re) :
    good01 U (z + 2) :=
  Transfer.good_U hz (good01_D_of_lowerD hs.1 (lowerD_of_hyp hs) z hz) continuousOn_U
    (Transfer.error_bound continuousOn_D continuousOn_U (asym_U (tendsto_mul_D hs)))

theorem residue_U {s : ℝ} (hs : hyp s) (u : ℝ) :
    Tendsto (fun h : ℝ => (h : ℂ) * mell01 U (rho u + h + 2))
      (𝓝[>] 0) (𝓝 (-2 * Complex.Gamma (rho u) * (mult u : ℂ))) := by
  have hl := lowerD_of_hyp hs
  exact Transfer.residue hs u (tendsto_mul_D hs) (good01_D_of_lowerD hs.1 hl)
    (mell01_D_residue_zero hs.1 hl) (mell01_D_residue hs.1 hl u)

end CesOsc
