import Conjectures.Goldbach.Anon16Fermat5p19.TorusPoisson
import Conjectures.Goldbach.Anon16Fermat5p19.TorusGauss
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

namespace Fermat519.Poisson
noncomputable section
open Real Complex Filter Set MeasureTheory Topology GaussianFourier
open scoped ENNReal Real
variable {d : Type*} [Fintype d]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def gauss (x : E) : ℂ := Complex.exp (-(↑π:ℂ) * ↑‖x‖^2)

theorem gauss_bound (e : (d → ℝ) ≃L[ℝ] E) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, ‖gauss (e x)‖ ≤ Real.exp (-a * ‖x‖^2) := by
  let A := ‖e.symm.toContinuousLinearMap‖ + 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨π / A^2,by positivity,?_⟩
  intro x
  have hx : ‖x‖ ≤ A * ‖e x‖ := by
    calc
      _ = ‖e.symm.toContinuousLinearMap (e x)‖ := by simp
      _ ≤ _ := (e.symm.toContinuousLinearMap.le_opNorm (e x)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  unfold gauss
  rw [Complex.norm_exp,←ofReal_pow,←ofReal_neg,←ofReal_mul,ofReal_re,
    Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < A^2)]
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) Real.pi_pos.le
  simpa only [mul_pow,mul_assoc,mul_comm,mul_left_comm] using hs

variable [MeasurableSpace E] [BorelSpace E]

theorem gauss_transform (e w : (d → ℝ) ≃L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hvol : Measure.map e volume = ENNReal.ofReal c • volume)
    (hdual : ∀ (x : d → ℝ) (n : d → ℤ), inner ℝ (e x) (w (ic n)) = ∑ i, (n i:ℝ) * x i)
    (m : d → ℤ) :
    FTAt (fun x => gauss (e x)) m = c * gauss (w (ic m)) := by
  let v := w (ic m)
  have hπ : 0 < (π:ℂ).re := Real.pi_pos
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : ((fun x => phase m x * gauss (e x)) : (d → ℝ) → ℂ) =
      (fun z => Complex.exp ((↑(-2 * π * inner ℝ z v) : ℂ) * I) • gauss z) ∘ e := by
    funext x
    simp only [Function.comp_apply,v,hdual,phase,smul_eq_mul]
    push_cast
    congr 2
    ring
  unfold FTAt
  rw [he]
  let F (z : E) := Complex.exp ((↑(-2 * π * inner ℝ z v) : ℂ) * I) • gauss z
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  change (∫ x, F (e x)) = _
  rw [←hm.integral_map F,hvol,integral_smul_measure,ENNReal.toReal_ofReal hc.le,real_smul]
  congr 1
  have h := fourier_gaussian_innerProductSpace hπ v
  rw [Real.fourier_eq',div_self hp,Complex.one_cpow,one_mul,
    show -(π:ℂ)^2 * ↑‖v‖^2 / π = -(π:ℂ)*↑‖v‖^2 by field_simp] at h
  exact h

set_option maxHeartbeats 650000 in
theorem gauss_poisson (e w : (d → ℝ) ≃L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hvol : Measure.map e volume = ENNReal.ofReal c • volume)
    (hdual : ∀ (x : d → ℝ) (n : d → ℤ), inner ℝ (e x) (w (ic n)) = ∑ i, (n i:ℝ) * x i) :
    ∑' n : d → ℤ, gauss (e (ic n)) = c * ∑' m : d → ℤ, gauss (w (ic m)) := by
  have he : FTAt (fun x => gauss (e x)) = fun m => c * gauss (w (ic m)) :=
    funext (gauss_transform e w hc hvol hdual)
  have hi : Integrable (fun x => gauss (e x)) := by
    have hπ : 0 < (π:ℂ).re := Real.pi_pos
    have hg : Integrable (gauss (E:=E)) := by
      simpa only [gauss, zero_mul, add_zero] using!
        (integrable_cexp_neg_mul_sq_norm_add hπ 0 (0:E))
    have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    exact hm.integrable_map_iff.mp (hvol ▸ hg.smul_measure ENNReal.ofReal_ne_top)
  obtain ⟨a,ha,hea⟩ := gauss_bound e
  obtain ⟨b,hb,hwb⟩ := gauss_bound w
  have hw : Summable (fun m : d → ℤ => gauss (w (ic m))) := by
    simpa only [add_zero] using Gauss.torus_summable hb hwb 0
  have hs : Summable (FTAt (fun x => gauss (e x))) := by rw [he]; exact hw.mul_left _
  have hp := poisson hi (Gauss.torus_periodic ha (by unfold gauss; fun_prop) hea) hs
  rw [hp,he,tsum_mul_left]

end
end Fermat519.Poisson
