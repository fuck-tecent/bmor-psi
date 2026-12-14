import Conjectures.Tfc.Tf022Part01.CriticalRowsIntegrable
open TfcTf000 SmallSetInteraction MeasureTheory Filter Set Topology
namespace CriticalScale
noncomputable def ballCut {N : ℕ} (n : ℕ) (b : Profile N) : Profile N :=
  (Metric.ball (0:Space N) (n:ℝ)).indicator b
theorem ballCut_eventually {N : ℕ} (b : Profile N) (y : Space N) : ∀ᶠ n : ℕ in atTop, ballCut n b y=b y := by
  obtain ⟨m,hm⟩ := exists_nat_gt ‖y‖
  exact (eventually_ge_atTop m).mono fun n hn => indicator_of_mem (by
    simpa using hm.trans_le (Nat.cast_le.mpr hn) : y∈Metric.ball (0:Space N) (n:ℝ)) _
theorem cutoff_interaction {N : ℕ} {α p : ℝ} (ha : 0<α) (han : α<N) (hp : 0<p) (b : Profile N)
    (hm : AEStronglyMeasurable b (lebesgue N))
    (hrow : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N))
    (hi : Integrable (fun x => densityPotential N α (absPow p b) x * absPow p b x) (lebesgue N)) :
    Tendsto (fun n => interaction ⟨N,α,p,0⟩ (ballCut n b)) atTop (𝓝 (interaction ⟨N,α,p,0⟩ b)) := by
  let f := absPow p b
  let g := fun n => absPow p (ballCut n b)
  let K := rieszKernel N α
  have hn n y : 0≤g n y := Real.rpow_nonneg (abs_nonneg _) _
  have hkn y : 0≤K y := rieszKernel_nonneg ha han y
  have hcap n y : g n y≤f y := by
    by_cases h : y∈Metric.ball (0:Space N) (n:ℝ)
    · simp [g,f,absPow,ballCut,indicator_of_mem h]
    · simp only [g,f,absPow,ballCut,indicator_of_notMem h,abs_zero,Real.zero_rpow hp.ne']
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hmeas n : AEStronglyMeasurable (g n) (lebesgue N) :=
    ((hm.indicator measurableSet_ball).aemeasurable.abs.pow_const p).aestronglyMeasurable
  have hkg x n : AEStronglyMeasurable (fun y => K (x-y)*g n y) (lebesgue N) :=
    ((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul (hmeas n)
  have hbound x n y : ‖K (x-y)*g n y‖≤K (x-y)*f y := by
    rw [Real.norm_of_nonneg (mul_nonneg (hkn _) (hn _ _))]
    exact mul_le_mul_of_nonneg_left (hcap n y) (hkn _)
  have hlim y : Tendsto (fun n => g n y) atTop (𝓝 (f y)) := by
    apply tendsto_const_nhds.congr'
    exact (ballCut_eventually b y).mono fun n h => congrArg (fun z : ℝ => |z|^p) h.symm
  let V := fun n => densityPotential N α (g n)
  let W := densityPotential N α f
  have hVlim x : Tendsto (fun n => V n x) atTop (𝓝 (W x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => K (x-y)*f y)
    · exact Eventually.of_forall (hkg x)
    · exact Eventually.of_forall fun n => ae_of_all _ (hbound x n)
    · exact hrow x
    · exact ae_of_all _ fun y => (hlim y).const_mul _
  have hVpos n x : 0≤V n x := integral_nonneg fun y => mul_nonneg (hkn _) (hn _ _)
  have hVcap n x : V n x≤W x := integral_mono ((hrow x).mono' (hkg x n) (ae_of_all _ (hbound x n)))
    (hrow x) (fun y => mul_le_mul_of_nonneg_left (hcap n y) (hkn _))
  apply tendsto_integral_filter_of_dominated_convergence (fun x => W x*f x)
  · exact Eventually.of_forall fun n => (densityPotential_aestronglyMeasurable (hmeas n)).mul (hmeas n)
  · apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro x
    change ‖V n x*g n x‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (hVpos n x) (hn n x))]
    exact mul_le_mul (hVcap n x) (hcap n x) (hn n x) ((hVpos n x).trans (hVcap n x))
  · exact hi
  · exact ae_of_all _ fun y => (hVlim y).mul (hlim y)
end CriticalScale
