import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PositiveLimit
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PolesZero
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.DirError
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Transfer

/-! The one-sided error bound implies positivity of the Fourier coefficients. -/

noncomputable section
open Filter
open scoped Topology

namespace CesOsc
open DirPositive

private theorem mell_at_freq {s : ℝ} (hs : hyp s) {h : ℝ} (hh : 0 < h) (u : ℝ) :
    Summable (fun n : ℕ => (err n : ℂ) / (n : ℂ) ^ exponent u h) ∧
    mell01 U (exponent u h) + mellTail U (exponent u h) =
      Complex.Gamma (exponent u h) * dir err (exponent u h) := by
  apply mell_U hs
  · rw [exponent_re]
    linarith
  · apply good01_U hs (z := rho u + (h : ℂ))
    simp [rho, hh]

theorem tendsto_dir_err {s : ℝ} (hs : hyp s) (u : ℝ) :
    Tendsto (fun h : ℝ => (h : ℂ) * dir err (rho u + (h : ℂ) + 2)) (𝓝[>] 0)
      (𝓝 (-2 * (mult u : ℂ) / (rho u * (rho u + 1)))) :=
  tends_err_of_mell u (analyticAt_mellTail_U _).continuousAt (residue_U hs u)
    (fun _ hh => (mell_at_freq hs hh u).2)

theorem positive_of_hyp {s : ℝ} (hs : hyp s) : Positive (A s) :=
  of_dir_err hs mult_zero (fun _ hh u => (mell_at_freq hs hh u).1) (tendsto_dir_err hs)

end CesOsc
