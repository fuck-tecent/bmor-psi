import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel

open Set MeasureTheory Complex ConcentratedKernel84
namespace DyadicSelector
noncomputable section

/- 三角核的傅里叶公式取自 ConcentratedAngularSincMeanSquare 的
triangle_sinc 与 mean_phase；零频质量由 triangle_integral 给出。 -/
private def weight (θ : ℝ) : ℂ := ((1 - |θ| : ℝ) : ℂ)
def phase (θ x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * θ * x : ℝ) : ℂ) * I)

private lemma triangle_sinc (r : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1,
      weight θ * Complex.exp (2 * (r : ℂ) * I * (θ : ℂ))) =
      (Real.sinc r : ℂ) ^ 2 := by
  unfold weight
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hr : r = 0
  · subst r
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Real.sinc_zero, Complex.ofReal_one, one_pow]
    rw [intervalIntegral.integral_ofReal, triangle_integral, Complex.ofReal_one]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [fejer_integral _ (by exact mul_ne_zero (mul_ne_zero two_ne_zero hr') I_ne_zero)]
  rw [← neg_mul, ← Complex.two_cos, Complex.cos_two_mul_eq_one_sub,
      Real.sinc_of_ne_zero hr, Complex.ofReal_div, Complex.ofReal_sin]
  rw [mul_pow (2 * (r : ℂ)) I, Complex.I_sq]
  field_simp
  ring

private lemma mean_phase (x : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1, weight θ * phase θ x) =
      ((Real.sinc (Real.pi * x) ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← triangle_sinc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  unfold phase
  push_cast
  ring_nf


lemma phase_norm (θ x : ℝ) : ‖phase θ x‖ = 1 := by simp [phase,Complex.norm_exp]

def series {ι : Type*} (c : ι → ℂ) (v : ι → ℝ) (θ : ℝ) :=
  ∑' i, c i * phase θ (v i)

theorem finite_series {ι κ : Type*} (s : Finset κ) (c : κ → ι → ℂ)
    (hc : ∀ k ∈ s, Summable (fun i => ‖c k i‖)) (v : ι → ℝ) (θ : ℝ) :
    Summable (fun i => ‖∑ k ∈ s, c k i‖) ∧
    series (fun i => ∑ k ∈ s, c k i) v θ = ∑ k ∈ s, series (c k) v θ := by
  classical
  have hmajor : Summable (fun i => ∑ k ∈ s, ‖c k i‖) := summable_sum hc
  refine ⟨hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_sum_le ..),?_⟩
  unfold series
  simp_rw [Finset.sum_mul]
  apply Summable.tsum_finsetSum
  intro k hk
  apply (hc k hk).of_norm_bounded
  intro i
  simp [phase_norm]

theorem angular {ι : Type*} [Countable ι] (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖))
    (v : ι → ℝ) :
    (∫ θ : ℝ in Icc (-1:ℝ) 1, (1-|θ|)*(series c v θ).re) =
      (∑' i, c i*((Real.sinc (Real.pi*v i)^2:ℝ):ℂ)).re := by
  let μ := volume.restrict (Icc (-1:ℝ) 1)
  let term := fun i θ => c i*(weight θ*phase θ (v i))
  have hterm (i : ι) : Continuous (term i) := by unfold term weight phase;fun_prop
  have hs : Continuous (series c v) := by
    apply continuous_tsum (fun i => ?_) hc
    · intro i x; simp [phase_norm]
    · unfold phase;fun_prop
  have hint (i : ι) : Integrable (term i) μ := (hterm i).integrableOn_Icc
  have bound : Summable fun i => ∫ θ, ‖term i θ‖ ∂μ := by
    simpa only [term,norm_mul,phase_norm,mul_one,integral_const_mul] using
      hc.mul_right (∫ θ, ‖weight θ‖ ∂μ)
  have hsum (θ : ℝ) : weight θ*series c v θ = ∑' i, term i θ := by
    rw [series,← tsum_mul_left]
    exact tsum_congr (fun i => by unfold term;ring)
  have int (i : ι) : (∫ θ, term i θ ∂μ) = c i*((Real.sinc (Real.pi*v i)^2:ℝ):ℂ) := by
    simp only [term,integral_const_mul,μ,mean_phase]
  have hswap := (integral_tsum_of_summable_integral_norm hint bound).symm
  simp_rw [← hsum,int] at hswap
  have hcont : Continuous (fun θ => weight θ*series c v θ) :=
    (show Continuous weight by unfold weight;fun_prop).mul hs
  have hre := integral_re (μ:=μ) hcont.integrableOn_Icc
  rw [hswap] at hre
  simpa [μ,weight,Complex.mul_re] using hre
end
end DyadicSelector
