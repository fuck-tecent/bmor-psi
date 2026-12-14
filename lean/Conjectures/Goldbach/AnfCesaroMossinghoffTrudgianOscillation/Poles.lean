import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PolesMellin
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.LandauD

/-! Consequences of a one-sided bound on the Laplace-series error. -/
noncomputable section
open Filter
open scoped Topology
namespace CesOsc

theorem rh_of_lowerD {s : ℝ} (hs : s = 1 ∨ s = -1) (h : lowerD s) :
    RiemannHypothesis :=
  Poles.rh_of_good (good01_D_of_lowerD hs h)

theorem mell01_D_residue {s : ℝ} (hs : s = 1 ∨ s = -1) (h : lowerD s) (u : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ) * mell01 D (rho u + x)) (𝓝[>] 0)
      (𝓝 (-Complex.Gamma (rho u) * (mult u : ℂ))) :=
  Poles.residue_of_good (good01_D_of_lowerD hs h) u

theorem mell01_D_residue_zero {s : ℝ} (hs : s = 1 ∨ s = -1) (h : lowerD s) :
    Tendsto (fun x : ℝ => (x : ℂ) * mell01 D (rho 0 + x)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [mult_zero, Nat.cast_zero, mul_zero] using mell01_D_residue hs h 0

end CesOsc
