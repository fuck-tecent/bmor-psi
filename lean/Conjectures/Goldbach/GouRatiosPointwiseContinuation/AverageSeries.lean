import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Averaging
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GouAveraging GouMellinSelector GouLaplaceDecay GouSmoothedBounds
namespace GouAverageSeries
noncomputable section

theorem average_tsum {ι:Type*} [Countable ι] (f:ι→(ℝ×ℝ)→ℂ) (b:ι→ℝ)
    (hf:∀i,Continuous (f i)) (hb:Summable b) (hbound:∀i,∀ᵐp∂box,‖f i p‖ ≤ b i) :
    average (fun p=>∑'i,f i p)=∑'i,average (f i) := by
  have hp:Continuous phase:=by unfold phase freq; fun_prop
  have hi (i:ι):Integrable (fun p=>phase p*f i p) box:=continuous_box_integrable (hp.mul (hf i))
  have hn (i:ι):∫p,‖phase p*f i p‖ ∂box ≤ 4*b i:=by
    have hh:=integral_mono_ae (hi i).norm (integrable_const (b i)) (by
      filter_upwards [hbound i] with p h
      simpa [norm_mul,phase_norm] using h)
    simpa [integral_const,box_mass,smul_eq_mul,mul_comm] using hh
  have hs:Summable (fun i=>∫p,‖phase p*f i p‖ ∂box):=
    (hb.mul_left 4).of_nonneg_of_le (fun i=>integral_nonneg fun _=>norm_nonneg _) hn
  unfold GouAveraging.average
  rw [tsum_mul_left]
  congr 1
  simp_rw [← tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm hi hs).symm

theorem average_exp (N:ℝ) (v:ℝ) :
    average (fun p=>Complex.exp (-(scaled N (freq p)*(v:ℂ))))=
      (GouExactSelector.select (v/N):ℂ) := by
  rw [selector_box]
  unfold GouAveraging.average
  have he (p:ℝ×ℝ):phase p*Complex.exp (-(scaled N (freq p)*(v:ℂ)))=
      Complex.exp (-20*(Complex.ofReal (v/N)))*GouLaplace.oscillation (freq p) (v/N):=by
    unfold phase scaled rate GouLaplace.oscillation
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul]
  ring

end
end GouAverageSeries
