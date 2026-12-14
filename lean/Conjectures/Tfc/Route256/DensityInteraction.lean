import Conjectures.Tfc.Route256.DensitySpaces
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
namespace GroundTilt
open TfcRoute251 TfcTf000 MeasureTheory RedRadius
theorem source_pair_integrable {f : X3 → ℝ} (hf : MemLp f tHLS μ) :
    Integrable (AlphaZero.pairIntegrand (rieszKernel 3 1) f f) ((lebesgue 3).prod (lebesgue 3)) := by
  apply (hls_spec hf hf).1.congr
  filter_upwards with z
  change K (z.1-z.2)*(f z.1*f z.2) = f z.1*K (z.1-z.2)*f z.2
  ring
theorem pair_energy_eq {f : X3 → ℝ} (hf : MemLp f tHLS μ) :
    pair f f = AlphaZero.pairEnergy (rieszKernel 3 1) f f := by
  rw [pair_eq_prod hf hf]
  apply integral_congr_ae
  filter_upwards with z
  change K (z.1-z.2)*(f z.1*f z.2) = f z.1*K (z.1-z.2)*f z.2
  ring
theorem ae_cost {u v : X3 → ℝ} (he : u =ᵐ[volume] v) : TfcRoute251.CFun u = TfcRoute251.CFun v := by
  unfold TfcRoute251.CFun
  congr 2 <;> apply integral_congr_ae <;> filter_upwards [he] with x hx <;> rw [hx]
theorem ae_interaction {u v : X3 → ℝ} (he : u =ᵐ[volume] v) : TfcRoute251.DFun u = TfcRoute251.DFun v := by
  unfold TfcRoute251.DFun
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]
  congr 1
  unfold TfcRoute251.potentialFun
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]
end GroundTilt
