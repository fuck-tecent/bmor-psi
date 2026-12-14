import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PolesResidue
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PolesZero
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.MellinD
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.LandauMellin
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Generate

/-! Apply the residue and reflection arguments to the Mellin integral of D. -/
noncomputable section
open Filter
open scoped Topology
namespace CesOsc.Poles

theorem rh_of_good (hg : ∀ z : ℂ, 1 / 2 < z.re → good01 D z) : RiemannHypothesis := by
  have ha (z : ℂ) (hz : 1 / 2 < z.re) := analyticAt_mell01 continuousOn_D hg hz
  exact rh (fun z hz => (ha z hz).continuousAt) (fun _ hz => (analyticAt_tailP hz).continuousAt)
    (fun _ => mell01_D_mul_zeta_of_analytic ha)

theorem residue_of_good (hg : ∀ z : ℂ, 1 / 2 < z.re → good01 D z) (u : ℝ) :
    Tendsto (fun h : ℝ => (h : ℂ) * mell01 D (rho u + h)) (𝓝[>] 0)
      (𝓝 (-Complex.Gamma (rho u) * (mult u : ℂ))) := by
  have ha (z : ℂ) (hz : 1 / 2 < z.re) := analyticAt_mell01 continuousOn_D hg hz
  have hre : (rho u).re = 1 / 2 := by simp [rho]
  exact residue (fun _ => mell01_D_mul_zeta_of_analytic ha)
    (w := rho u) hre.ge (by rw [hre]; norm_num)
    (analyticAt_tailP (by rw [hre]; norm_num)).continuousAt

end CesOsc.Poles
