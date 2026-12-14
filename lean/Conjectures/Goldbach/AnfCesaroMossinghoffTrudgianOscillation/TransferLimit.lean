import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.TransferError
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Asym

/-! Boundary limit of the Mellin transform of the cumulative error. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace CesOsc.Transfer

theorem tendsto_difference (u : ℝ)
    (hg : ∀ z : ℂ, 1 / 2 < z.re → good01 D z)
    (hb : ErrorBound)
    (hmass : ∃ B : ℝ, 0 < B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      h * (∫ t in Ioc (0 : ℝ) 1, t ^ (h - 1 / 2) * |D t|) ≤ B) :
    Tendsto (fun h : ℝ => (h : ℂ) * mell01 U (rho u + h + 2) -
      2 * ((h : ℂ) * mell01 D (rho u + h))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB, hm⟩ := hmass
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C, hC, he⟩ := hb δ hδ
  have hsmall : 0 < ε / (4 * C) := by positivity
  filter_upwards [hm, Ioo_mem_nhdsGT hsmall] with h hh hsize
  have hp : 0 < h := hsize.1
  let z := rho u + (h : ℂ)
  have hz : 1 / 2 < z.re := by rw [show z.re = 1 / 2 + h from real_part u h]; linarith
  have hzi := hg z hz
  have hU := good_U hz hzi continuousOn_U hb
  have hm' : h * (∫ t in Ioc (0 : ℝ) 1, ‖kernel D z t‖) ≤ B := by
    have heq : (∫ t in Ioc (0 : ℝ) 1, ‖kernel D z t‖) =
        ∫ t in Ioc (0 : ℝ) 1, t ^ (h - 1 / 2) * |D t| :=
      setIntegral_congr_fun measurableSet_Ioc (fun _ ht => mass_eq u h ht.1)
    rwa [heq]
  have hinv : 1 / z.re ≤ 2 := (div_le_iff₀ (by linarith : 0 < z.re)).mpr (by linarith)
  have hδB : δ * B = ε / 2 := by
    dsimp [δ]
    field_simp
  have hCh : h * (C * 2) < ε / 2 := by
    have ht := (lt_div_iff₀ (by positivity : 0 < 4 * C)).mp hsize.2
    linarith
  rw [dist_zero_right]
  change ‖(h : ℂ) * mell01 U (z + 2) - 2 * ((h : ℂ) * mell01 D z)‖ < ε
  rw [mul_left_comm (2 : ℂ) (h : ℂ), ← mul_sub, norm_mul, Complex.norm_of_nonneg hp.le]
  calc
    _ ≤ h * (δ * (∫ t in Ioc (0 : ℝ) 1, ‖kernel D z t‖) + C * (1 / z.re)) :=
      mul_le_mul_of_nonneg_left (mellin_error hz hzi hU he) hp.le
    _ = δ * (h * (∫ t in Ioc (0 : ℝ) 1, ‖kernel D z t‖)) + h * (C * (1 / z.re)) := by ring
    _ ≤ δ * B + h * (C * 2) := add_le_add
      (mul_le_mul_of_nonneg_left hm' hδ.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hC.le) hp.le)
    _ < ε := by linarith

theorem residue {s : ℝ} (hs : hyp s) (u : ℝ)
    (hdec : Tendsto (fun t : ℝ => t * D t) (𝓝[>] 0) (𝓝 0))
    (hg : ∀ z : ℂ, 1 / 2 < z.re → good01 D z)
    (hzero : Tendsto (fun h : ℝ => (h : ℂ) * mell01 D (rho 0 + h))
      (𝓝[>] 0) (𝓝 0))
    (hres : Tendsto (fun h : ℝ => (h : ℂ) * mell01 D (rho u + h))
      (𝓝[>] 0) (𝓝 (-Complex.Gamma (rho u) * (mult u : ℂ)))) :
    Tendsto (fun h : ℝ => (h : ℂ) * mell01 U (rho u + h + 2))
      (𝓝[>] 0) (𝓝 (-2 * Complex.Gamma (rho u) * (mult u : ℂ))) := by
  have hb := error_bound continuousOn_D continuousOn_U (asym_U hdec)
  have hm := mass_bounded hs.1 (lowerD_of_hyp hs) continuousOn_D hg hzero
  have ht := (tendsto_difference u hg hb hm).add (hres.const_mul (2 : ℂ))
  rw [show (0 : ℂ) + 2 * (-Complex.Gamma (rho u) * (mult u : ℂ)) =
    -2 * Complex.Gamma (rho u) * (mult u : ℂ) by ring] at ht
  exact ht.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

end CesOsc.Transfer
