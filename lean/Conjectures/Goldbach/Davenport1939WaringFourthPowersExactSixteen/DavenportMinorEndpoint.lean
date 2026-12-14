import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportLowFrequencies
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportMinorInterpolation
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorWaring.HuaMoment

open MeasureTheory
open scoped BigOperators
namespace DavenportMinorEndpoint
open DavenportLowFrequencies
open DavenportShiftedAssembly (trueMinor measurable_trueMinor unitMeasure)
open DavenportMomentBDG (momentCount)
noncomputable section

set_option maxHeartbeats 1200000 in
theorem wave_eq (P : ℕ) (θ : ℝ) : univariateWave P θ =
    ∑ n ∈ Finset.Icc 1 P, Complex.exp (2 * Real.pi * (θ * (n:ℝ)^4) * Complex.I) := by
  unfold univariateWave DavenportMomentBDG.wave
  refine Finset.sum_bij (fun x _ => x.val+1) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro x _ y _ h
    exact Fin.ext (by omega)
  · intro n hn
    have hn' := Finset.mem_Icc.mp hn
    exact ⟨⟨n-1,by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro x _
    have hphase : DavenportMomentBDG.mainPhase (k := 4) 0 ![0,0,0,θ] x =
        θ*((x.val+1:ℕ):ℝ)^4 := by
      simp [DavenportMomentBDG.mainPhase,Fin.sum_univ_succ]
    rw [hphase,DavenportMomentBDG.phase]
    congr 1
    push_cast
    ring

set_option maxHeartbeats 1200000 in
theorem continuous_wave (P : ℕ) : Continuous (univariateWave P) := by
  unfold univariateWave DavenportMomentBDG.wave
  apply continuous_finsetSum
  intro x _
  have h (θ : ℝ) : DavenportMomentBDG.mainPhase (k := 4) 0 ![0,0,0,θ] x =
      θ*((x.val+1:ℕ):ℝ)^4 := by
    simp [DavenportMomentBDG.mainPhase,Fin.sum_univ_succ]
  simp_rw [h]
  let F : ℝ → ℝ := fun θ => θ*((x.val+1:ℕ):ℝ)^4
  have hf : Continuous F := continuous_id.mul continuous_const
  have p : Continuous DavenportMomentBDG.phase := DavenportFourierShift.phase_continuous
  exact p.comp hf

set_option maxHeartbeats 1200000 in
theorem norm_wave_le (P : ℕ) (θ : ℝ) : ‖univariateWave P θ‖ ≤ P := by
  unfold univariateWave DavenportMomentBDG.wave
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [DavenportMomentBDG.phase,Complex.norm_exp_ofReal_mul_I,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 1200000 in
theorem minor_restrict (P : ℕ) : unitMeasure.restrict (trueMinor P) = volume.restrict (trueMinor P) := by
  have hs : trueMinor P ⊆ Set.Ioc (0:ℝ) 1 := fun _ hx => hx.1
  rw [unitMeasure,Measure.restrict_restrict (measurable_trueMinor P),Set.inter_eq_left.mpr hs]

set_option maxHeartbeats 1200000 in
private theorem log_bundle_bound {P : ℕ} (hP : 1 ≤ P) :
    (1+Real.log (P:ℝ))^21 ≤ 505^21*(P:ℝ)^(1/24:ℝ) := by
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hlog := Real.log_le_rpow_div (by positivity : (0:ℝ) ≤ P) (show (0:ℝ) < 1/504 by norm_num)
  have hpw := Real.one_le_rpow hp (show (0:ℝ) ≤ 1/504 by norm_num)
  have h : 1+Real.log (P:ℝ) ≤ 505*(P:ℝ)^(1/504:ℝ) := by
    linarith [hlog, hpw]
  calc
    _ ≤ (505*(P:ℝ)^(1/504:ℝ))^21 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hp]) h 21
    _ = _ := by
      rw [mul_pow,← Real.rpow_natCast ((P:ℝ)^(1/504:ℝ)) 21,← Real.rpow_mul (by positivity)]
      norm_num

set_option maxHeartbeats 1200000 in
/-- The first 1/24 loss is left for the published BDG count; absorbing all log
factors costs the second 1/24. -/
theorem moment20_from_count {C : ℝ} (hC : 0 < C)
    (hc : ∀ P : ℕ, 2 ≤ P → (momentCount 4 10 (2*P):ℝ) ≤ C*(P:ℝ)^(10+1/24:ℝ)) :
    ∃ C20 : ℝ, 0 < C20 ∧ ∀ P : ℕ, 2 ≤ P →
      univariateMoment (trueMinor P) P ≤ C20*(P:ℝ)^(61/4+1/12:ℝ) := by
  refine ⟨441*1130*2^20*505^21*C,by positivity,fun P hP => ?_⟩
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hlog₀ : 0 ≤ 1+Real.log (P:ℝ) := by
    have hP' : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
    linarith [Real.log_nonneg hP']
  calc
    _ ≤ _ := univariateMoment_le_BDG hP
    _ = (441*1130*2^20)*(P:ℝ)^3*(P:ℝ)^(9/4:ℝ) *
        (momentCount 4 10 (2*P):ℝ)*(1+Real.log (P:ℝ))^21 := by ring
    _ ≤ (441*1130*2^20)*(P:ℝ)^3*(P:ℝ)^(9/4:ℝ) *
        (C*(P:ℝ)^(10+1/24:ℝ))*(505^21*(P:ℝ)^(1/24:ℝ)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hc P hP) (by positivity))
        (log_bundle_bound (by omega)) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (P:ℝ) 3]
      calc
        _ = (441*1130*2^20*505^21*C) *
          ((P:ℝ)^(3:ℝ)*(P:ℝ)^(9/4:ℝ)*(P:ℝ)^(10+1/24:ℝ)*(P:ℝ)^(1/24:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]; norm_num

set_option maxHeartbeats 1200000 in
private theorem moment_integrable (P r : ℕ) :
    Integrable (fun θ => ‖univariateWave P θ‖^r) unitMeasure := by
  letI : IsFiniteMeasure unitMeasure := by unfold unitMeasure; infer_instance
  apply Integrable.mono' (integrable_const ((P:ℝ)^r)) ((continuous_wave P).norm.pow r).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun θ => ?_
  change ‖‖univariateWave P θ‖^r‖ ≤ (P:ℝ)^r
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_wave_le _ _) _

set_option maxHeartbeats 1200000 in
theorem minor8_le (P : ℕ) :
    (∫ θ in trueMinor P, ‖univariateWave P θ‖^8) ≤
      ∫ θ in (0:ℝ)..1, ‖univariateWave P θ‖^8 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← minor_restrict]
  change ∫ θ, ‖univariateWave P θ‖^8 ∂unitMeasure.restrict (trueMinor P) ≤
    ∫ θ, ‖univariateWave P θ‖^8 ∂unitMeasure
  exact integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _) (moment_integrable P 8)

set_option maxHeartbeats 1200000 in
theorem minor16_from_count_and_Hua {C C8 : ℝ} (hC : 0 < C) (hC8 : 0 < C8)
    (hc : ∀ P : ℕ, 2 ≤ P → (momentCount 4 10 (2*P):ℝ) ≤ C*(P:ℝ)^(10+1/24:ℝ))
    (h8 : ∀ P : ℕ, (∫ θ in (0:ℝ)..1, ‖univariateWave P θ‖^8) ≤ C8*(P:ℝ)^(5+1/12:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℕ, 2 ≤ P → ∀ w : ℝ → ℂ,
      (∀ᵐ θ ∂volume.restrict (trueMinor P), ‖w θ‖ = 1) →
      ‖∫ θ in trueMinor P, univariateWave P θ ^16*w θ‖ ≤ K*(P:ℝ)^(12-1/12:ℝ) := by
  obtain ⟨C20,hC20,h20⟩ := moment20_from_count hC hc
  refine ⟨C8^(1/3:ℝ)*C20^(2/3:ℝ), by positivity, fun P hP w hw => ?_⟩
  letI : IsFiniteMeasure unitMeasure := by unfold unitMeasure; infer_instance
  letI : IsFiniteMeasure (volume.restrict (trueMinor P)) := by rw [← minor_restrict]; infer_instance
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have E8 := (minor8_le P).trans (h8 P)
  have E20 : (∫ θ in trueMinor P, ‖univariateWave P θ‖^20) ≤ C20*(P:ℝ)^(61/4+1/12:ℝ) := by
    rw [← minor_restrict]
    exact h20 P hP
  have H := DavenportMinorInterpolation.combine_moments (continuous_wave P).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_wave_le P)) hw hp hC8.le hC20.le E8 E20
  convert H using 1
  norm_num

set_option maxHeartbeats 1200000 in
theorem published_Hua_quartic :
    ∃ C8 : ℝ, 0 < C8 ∧ ∀ P : ℕ,
      (∫ θ in (0:ℝ)..1, ‖univariateWave P θ‖^8) ≤ C8*(P:ℝ)^(5+1/12:ℝ) := by
  obtain ⟨C,hC,H⟩ := AnalyticNumberTheory.ExponentialSums.hua_lemma_step (k := 4) (j := 3)
    (by omega) (by omega) (by omega) (show (0:ℝ) < 1/12 by norm_num)
  refine ⟨C,hC,fun P => ?_⟩
  simpa only [wave_eq,show (2:ℕ)^3=8 by norm_num,
    show (2:ℝ)^3-(3:ℕ)=5 by norm_num] using H P

end
end DavenportMinorEndpoint
