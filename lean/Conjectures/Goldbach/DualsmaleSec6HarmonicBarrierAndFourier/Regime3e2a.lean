import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Regime3d
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Analytic
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.TailAndSection6
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Section 6 Regime 3 (`k > 10^15`): Polar/Radial Averages & Fourier Cosine Integrals (`Regime3e2a`)

Helper lemmas for the final Regime 3 Fourier contradiction:
1. `r3_radial_avg_of_ball`: converts a nonnegative ball `L¹` average on `B(0, 2 R₁)` to a
   radial average over `[R₁ / 2, R₁]` of circle integrals `∫_0^{2π} g(circleMap 0 r θ) dθ`.
2. `r3_inv_norm_ball_bound` & `r3_site_inv_ball_avg`: bounds the ball average of
   `∑_i (d_i⁻¹ + √R₁ * (d_i * √d_i)⁻¹)` on `B(0, 2 R₁)` by `20 * k / R₁`.
3. `r3_sum_cube_le_sq_three_halves`: pure Cauchy–Schwarz proof of
   `(∑ a_i)³ ≤ k * (∑ a_i √a_i)²` (no `rpow`).
4. `r3_zlog_inside_bound` & `r3_zlog_outside_bound`: first-cosine Fourier bounds for
   inside (`‖s_i‖ < R`) and outside (`¬ ∃ s_i, ‖s_i‖ ≤ R ∧ zMap s_i = x_i`) sites.
-/

section
noncomputable section

namespace DualSmale.Sec6

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

private lemma polarCoord_symm_eq_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
  simp only [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

private lemma circleMap_periodic (r : ℝ) :
    Function.Periodic (fun θ : ℝ => circleMap 0 r θ) (2 * Real.pi) := by
  intro θ
  simp only [circleMap, zero_add]
  congr 1
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.exp_two_pi_mul_I, mul_one]

set_option maxHeartbeats 800000 in
/-- Convert a nonnegative ball average on `B(0, 2 R₁)` into an integrable radial average on `[R₁ / 2, R₁]`. -/
lemma r3_radial_avg_of_ball {R₁ M : ℝ} (hR₁ : 0 < R₁) {g : ℂ → ℝ}
    (hg_nn : ∀ s, 0 ≤ g s)
    (hg_int : IntegrableOn g (Metric.ball (0 : ℂ) (2 * R₁)) volume)
    (hg_ae : AEStronglyMeasurable (fun p : ℝ × ℝ => g (circleMap 0 p.1 p.2))
      (volume.restrict (Set.Ioo (R₁ / 2) R₁ ×ˢ Set.Ioo (-Real.pi) Real.pi)))
    (havg : (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), g s ≤ M) :
    IntegrableOn (fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ))
      (Set.Icc (R₁ / 2) R₁) volume ∧
    (R₁ - R₁ / 2)⁻¹ * ∫ r in (R₁ / 2)..R₁, (∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ)) ≤
      16 * Real.pi * M := by
  set S_ann : Set (ℝ × ℝ) := Set.Ioo (R₁ / 2) R₁ ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hS_meas : MeasurableSet S_ann := measurableSet_Ioo.prod measurableSet_Ioo
  have hS_sub_tgt : S_ann ⊆ Complex.polarCoord.target := by
    intro ⟨r, θ⟩ ⟨hr, hθ⟩
    rw [Complex.polarCoord_target]
    dsimp only at hr
    exact ⟨lt_trans (half_pos hR₁) hr.1, hθ⟩
  have hS_maps : Set.MapsTo Complex.polarCoord.symm S_ann (Metric.ball (0 : ℂ) (2 * R₁)) := by
    intro ⟨r, θ⟩ ⟨hr, _⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm]
    dsimp only
    rw [abs_of_pos (by linarith only [hr.1, hR₁])]
    linarith only [hr.2, hR₁]
  -- Pull back `HasFiniteIntegral` from `B(0, 2 R₁)` to `S_ann` via `lintegral_comp_polarCoord_symm`:
  have hlint_le : ∫⁻ p in S_ann, ENNReal.ofReal (p.1 * g (circleMap 0 p.1 p.2)) ≤
      ∫⁻ s in Metric.ball (0 : ℂ) (2 * R₁), ENNReal.ofReal (g s) := by
    have h1 : ∫⁻ s in Metric.ball (0 : ℂ) (2 * R₁), ENNReal.ofReal (g s) =
        ∫⁻ s, (Metric.ball (0 : ℂ) (2 * R₁)).indicator (fun z => ENNReal.ofReal (g z)) s :=
      (MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet _).symm
    rw [h1, ← Complex.lintegral_comp_polarCoord_symm,
      show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from Complex.polarCoord_target]
    rw [← MeasureTheory.lintegral_indicator hS_meas,
      ← MeasureTheory.lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ S_ann
    · have hp_t : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
        have := hS_sub_tgt hp; rwa [Complex.polarCoord_target] at this
      have hp_b : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) (2 * R₁) := hS_maps hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp_t, smul_eq_mul, Set.indicator_of_mem hp_b]
      rw [polarCoord_symm_eq_circleMap, ENNReal.ofReal_mul (by linarith only [hp.1.1, hR₁])]
    · rw [Set.indicator_of_notMem hp]; exact bot_le
  have hlint_lt_top : ∫⁻ p in S_ann, ‖p.1 * g (circleMap 0 p.1 p.2)‖ₑ < ⊤ := by
    have heq : ∫⁻ p in S_ann, ‖p.1 * g (circleMap 0 p.1 p.2)‖ₑ =
        ∫⁻ p in S_ann, ENNReal.ofReal (p.1 * g (circleMap 0 p.1 p.2)) := by
      refine MeasureTheory.setLIntegral_congr_fun hS_meas (fun p hp => ?_)
      rw [Real.enorm_eq_ofReal (mul_nonneg (by linarith only [hp.1.1, hR₁]) (hg_nn _))]
    rw [heq]
    have hlt : ∫⁻ s in Metric.ball (0 : ℂ) (2 * R₁), ENNReal.ofReal (g s) < ⊤ := by
      have h2 : ∫⁻ s in Metric.ball (0 : ℂ) (2 * R₁), ENNReal.ofReal (g s) =
          ∫⁻ s in Metric.ball (0 : ℂ) (2 * R₁), ‖g s‖ₑ :=
        MeasureTheory.setLIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun s _ => (Real.enorm_eq_ofReal (hg_nn s)).symm)
      rw [h2]; exact hg_int.2
    exact lt_of_le_of_lt hlint_le hlt
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (circleMap 0 p.1 p.2)) S_ann volume := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * g (circleMap 0 p.1 p.2)) (volume.restrict S_ann) :=
      (continuous_fst.aestronglyMeasurable).mul hg_ae
    exact ⟨hm, hlint_lt_top⟩
  have hprod_int_unwt : IntegrableOn (fun p : ℝ × ℝ => g (circleMap 0 p.1 p.2)) S_ann volume := by
    refine Integrable.mono' (hprod_int.const_mul (2 / R₁)) hg_ae ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn _)]
    have hr_lo : R₁ / 2 ≤ p.1 := hp.1.1.le
    have h1 : (1 : ℝ) ≤ (2 / R₁) * p.1 := by
      have h2 := mul_le_mul_of_nonneg_left hr_lo (by positivity : (0 : ℝ) ≤ 2 / R₁)
      have h3 : (2 / R₁) * (R₁ / 2) = 1 := by field_simp [hR₁.ne']
      linarith only [h2, h3]
    calc g (circleMap 0 p.1 p.2) = 1 * g (circleMap 0 p.1 p.2) := (one_mul _).symm
      _ ≤ ((2 / R₁) * p.1) * g (circleMap 0 p.1 p.2) := mul_le_mul_of_nonneg_right h1 (hg_nn _)
      _ = (2 / R₁) * (p.1 * g (circleMap 0 p.1 p.2)) := by ring
  -- Integral comparison `∫_{S_ann} p.1 * g(circleMap 0 p.1 p.2) ≤ ∫_{B(0, 2 R₁)} g`:
  have hint_prod_le_ball : ∫ p in S_ann, p.1 * g (circleMap 0 p.1 p.2) ≤
      ∫ s in Metric.ball (0 : ℂ) (2 * R₁), g s := by
    have h1 := ENNReal.toReal_mono (by
      have h2 : ∫⁻ s in Metric.ball (0 : ℂ) (2 * R₁), ENNReal.ofReal (g s) =
          ∫⁻ s in Metric.ball (0 : ℂ) (2 * R₁), ‖g s‖ₑ :=
        MeasureTheory.setLIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun s _ => (Real.enorm_eq_ofReal (hg_nn s)).symm)
      rw [h2]; exact hg_int.2.ne) hlint_le
    rw [← MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem hS_meas (fun p hp => mul_nonneg (by linarith only [hp.1.1, hR₁]) (hg_nn _)))
      hprod_int.1] at h1
    rw [← MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nn) hg_int.1] at h1
    exact h1
  -- Apply Fubini (`MeasureTheory.Integrable.integral_prod_left` & `MeasureTheory.setIntegral_prod`)!
  have hvol_prod : (volume : Measure (ℝ × ℝ)).restrict S_ann =
      (volume.restrict (Set.Ioo (R₁ / 2) R₁)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfub_int : Integrable (fun p : ℝ × ℝ => g (circleMap 0 p.1 p.2))
      ((volume.restrict (Set.Ioo (R₁ / 2) R₁)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rwa [← hvol_prod]
  have hrad_int_Ioo : IntegrableOn (fun r : ℝ => ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ))
      (Set.Ioo (R₁ / 2) R₁) volume := hfub_int.integral_prod_left
  -- Equality `∫ θ in Ioo (-π) π, g (circleMap 0 r θ) = ∫ θ in 0..2π, g (circleMap 0 r θ)`:
  have htheta_eq : ∀ r : ℝ, ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) := by
    intro r
    have h1 : ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ) =
        ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [h1]
    have hper : Function.Periodic (fun θ : ℝ => g (circleMap 0 r θ)) (2 * Real.pi) :=
      fun θ => congrArg g (circleMap_periodic r θ)
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    have heq1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have heq2 : 0 + 2 * Real.pi = 2 * Real.pi := by ring
    rwa [heq1, heq2] at hshift
  have hrad_int_Icc : IntegrableOn (fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ))
      (Set.Icc (R₁ / 2) R₁) volume := by
    have h1 : IntegrableOn (fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ))
        (Set.Ioo (R₁ / 2) R₁) volume := by
      simpa only [htheta_eq] using hrad_int_Ioo
    exact h1.congr_set_ae MeasureTheory.Ioo_ae_eq_Icc.symm
  refine ⟨hrad_int_Icc, ?_⟩
  -- Bound the radial integral:
  have hstep1 : (R₁ / 2) * ∫ r in (R₁ / 2)..R₁, (∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ)) ≤
      ∫ p in S_ann, p.1 * g (circleMap 0 p.1 p.2) := by
    have hprod_eq : ∫ p in S_ann, p.1 * g (circleMap 0 p.1 p.2) =
        ∫ r in Set.Ioo (R₁ / 2) R₁, ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * g (circleMap 0 r θ) := by
      rw [hvol_prod]
      exact MeasureTheory.integral_prod _ (by rwa [← hvol_prod])
    rw [hprod_eq, intervalIntegral.integral_of_le (by linarith only [hR₁]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
    have hprod_int' : Integrable (fun p : ℝ × ℝ => p.1 * g (circleMap 0 p.1 p.2))
        ((volume.restrict (Set.Ioo (R₁ / 2) R₁)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rwa [← hvol_prod]
    have hrad_wt : IntegrableOn (fun r : ℝ => ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * g (circleMap 0 r θ))
        (Set.Ioo (R₁ / 2) R₁) volume := hprod_int'.integral_prod_left
    refine MeasureTheory.setIntegral_mono_on (hrad_int_Icc.mono_set Set.Ioo_subset_Icc_self |>.const_mul (R₁ / 2))
      hrad_wt measurableSet_Ioo (fun r hr => ?_)
    rw [← htheta_eq r, MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_right hr.1.le (MeasureTheory.setIntegral_nonneg measurableSet_Ioo (fun _ _ => hg_nn _))
  have hball_le : ∫ s in Metric.ball (0 : ℂ) (2 * R₁), g s ≤ Real.pi * (2 * R₁) ^ 2 * M := by
    have hpi_pos : 0 < Real.pi * (2 * R₁) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left havg hpi_pos.le
    rwa [mul_inv_cancel_left₀ hpi_pos.ne'] at this
  have hcomb : (R₁ / 2) * ∫ r in (R₁ / 2)..R₁, (∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ)) ≤
      Real.pi * (2 * R₁) ^ 2 * M := hstep1.trans (hint_prod_le_ball.trans hball_le)
  have hlen : R₁ - R₁ / 2 = R₁ / 2 := by ring
  rw [hlen, inv_mul_le_iff₀ (half_pos hR₁)]
  have hrew : R₁ / 2 * (16 * Real.pi * M) * (R₁ / 2) = Real.pi * (2 * R₁) ^ 2 * M := by ring
  nlinarith only [hcomb, hrew, half_pos hR₁]

set_option maxHeartbeats 800000 in
/-- Polar-coordinate integral bounds for `‖s - a‖⁻¹` and `(‖s - a‖ * √‖s - a‖)⁻¹` on `B(a, R)`. -/
lemma r3_inv_norm_ball_bound (a : ℂ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun s : ℂ => ‖s - a‖⁻¹) (Metric.ball a R) volume ∧
    (∫ s in Metric.ball a R, ‖s - a‖⁻¹) ≤ 2 * Real.pi * R ∧
    IntegrableOn (fun s : ℂ => (‖s - a‖ * Real.sqrt ‖s - a‖)⁻¹) (Metric.ball a R) volume ∧
    (∫ s in Metric.ball a R, (‖s - a‖ * Real.sqrt ‖s - a‖)⁻¹) ≤ 4 * Real.pi * Real.sqrt R := by
  -- Helper: compute `∫ s in ball a R, f ‖s - a‖` for continuous `f : ℝ → ℝ` on `(0, R)` via polar coordinates!
  have hpolar_rad : ∀ (f : ℝ → ℝ), (∀ r > 0, 0 ≤ f r) → ContinuousOn f (Set.Ioo 0 R) →
      IntegrableOn (fun r : ℝ => r * f r) (Set.Ioo 0 R) volume →
      IntegrableOn (fun s : ℂ => f ‖s - a‖) (Metric.ball a R) volume ∧
      (∫ s in Metric.ball a R, f ‖s - a‖) = 2 * Real.pi * ∫ r in Set.Ioo 0 R, r * f r := by
    intro f hf_nn hf_cont hrf_int
    set S₀ : Set (ℝ × ℝ) := Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi
    have hS₀_m : MeasurableSet S₀ := measurableSet_Ioo.prod measurableSet_Ioo
    -- Measurability of `s ↦ f ‖s - a‖` on `ball a R \ {a}` (continuous there!):
    have hf_ae : AEStronglyMeasurable (fun s : ℂ => f ‖s - a‖) (volume.restrict (Metric.ball a R)) := by
      have hc : ContinuousOn (fun s : ℂ => f ‖s - a‖) (Metric.ball a R \ {a}) := by
        refine hf_cont.comp (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn ?_
        intro s ⟨hs, hne⟩
        have hpos : 0 < ‖s - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using hne))
        have hlt : ‖s - a‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        exact ⟨hpos, hlt⟩
      have h1 := hc.aestronglyMeasurable (μ := volume) (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton a))
      have hnull : volume ({a} : Set ℂ) = 0 := measure_singleton a
      have hreq : volume.restrict (Metric.ball a R \ {a}) = volume.restrict (Metric.ball a R) :=
        Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hnull))
      rwa [hreq] at h1
    -- Lintegral via shift + polar coordinates:
    have hlint_eq : ∫⁻ s in Metric.ball a R, ENNReal.ofReal (f ‖s - a‖) =
        ENNReal.ofReal (2 * Real.pi * ∫ r in Set.Ioo 0 R, r * f r) := by
      have hshift : ∫⁻ s in Metric.ball a R, ENNReal.ofReal (f ‖s - a‖) =
          ∫⁻ w, (Metric.ball (0 : ℂ) R).indicator (fun w => ENNReal.ofReal (f ‖w‖)) w := by
        rw [← MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet]
        have h1 := MeasureTheory.lintegral_add_left_eq_self (μ := (volume : Measure ℂ))
          (fun w => (Metric.ball a R).indicator (fun s => ENNReal.ofReal (f ‖s - a‖)) w) a
        rw [← h1]
        refine MeasureTheory.lintegral_congr fun w => ?_
        by_cases hw : w ∈ Metric.ball (0 : ℂ) R
        · have hw' : a + w ∈ Metric.ball a R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']; simp
        · have hw' : a + w ∉ Metric.ball a R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
      rw [hshift, ← Complex.lintegral_comp_polarCoord_symm,
        show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from Complex.polarCoord_target]
      have hcongr : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) R).indicator (fun w => ENNReal.ofReal (f ‖w‖)) (Complex.polarCoord.symm p) =
          ∫⁻ p in S₀, ENNReal.ofReal (p.1 * f p.1) := by
        rw [← MeasureTheory.lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
          ← MeasureTheory.lintegral_indicator hS₀_m]
        refine MeasureTheory.lintegral_congr fun ⟨r, θ⟩ => ?_
        by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
        · by_cases hr0 : 0 < r
          · by_cases hrR : r < R
            · have hm1 : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hr0, hθ⟩
              have hm2 : (r, θ) ∈ S₀ := ⟨⟨hr0, hrR⟩, hθ⟩
              have hb : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) R := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr0]; exact hrR
              rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, smul_eq_mul, Set.indicator_of_mem hb,
                Complex.norm_polarCoord_symm, abs_of_pos hr0, ENNReal.ofReal_mul hr0.le]
            · have hm1 : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hr0, hθ⟩
              have hm2 : (r, θ) ∉ S₀ := fun h => hrR h.1.2
              have hb : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) R := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr0]; exact hrR
              rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, smul_eq_mul, Set.indicator_of_notMem hb, mul_zero]
          · have hm1 : (r, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hr0 h.1
            have hm2 : (r, θ) ∉ S₀ := fun h => hr0 h.1.1
            rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
        · have hm1 : (r, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
          have hm2 : (r, θ) ∉ S₀ := fun h => hθ h.2
          rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      rw [hcongr]
      have hvol_prod : (volume : Measure (ℝ × ℝ)).restrict S₀ =
          (volume.restrict (Set.Ioo 0 R)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hvol_prod]
      have hmeas_rf : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * f p.1))
          ((volume.restrict (Set.Ioo 0 R)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
        rw [← hvol_prod]
        exact (ENNReal.continuous_ofReal.comp_continuousOn
          (continuousOn_fst.mul (hf_cont.comp continuousOn_fst (fun p (hp : p ∈ S₀) => hp.1)))).aemeasurable hS₀_m
      rw [MeasureTheory.lintegral_prod _ hmeas_rf]
      simp_rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [MeasureTheory.lintegral_mul_const'' _ (by
        exact (ENNReal.continuous_ofReal.comp_continuousOn
          (continuousOn_id.mul hf_cont)).aemeasurable measurableSet_Ioo)]
      have hpi2 : Real.pi - -Real.pi = 2 * Real.pi := by ring
      rw [hpi2, mul_comm, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      congr 1
      have hr_int_nn := MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr => mul_nonneg hr.1.le (hf_nn r hr.1)))
        hrf_int.1
      rw [hr_int_nn, ENNReal.ofReal_toReal]
      have hlt : ∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal (r * f r) = ∫⁻ r in Set.Ioo 0 R, ‖r * f r‖ₑ :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun r hr => (Real.enorm_eq_ofReal (mul_nonneg hr.1.le (hf_nn r hr.1))).symm)
      rw [hlt]; exact hrf_int.2.ne
    have hnn_ae : ∀ᵐ s ∂(volume.restrict (Metric.ball a R)), 0 ≤ f ‖s - a‖ := by
      have hnull : volume ({a} : Set ℂ) = 0 := measure_singleton a
      have hreq : volume.restrict (Metric.ball a R \ {a}) = volume.restrict (Metric.ball a R) :=
        Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hnull))
      rw [← hreq]
      filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton a))] with s ⟨_, hne⟩
      exact hf_nn ‖s - a‖ (norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using hne)))
    have hfin : HasFiniteIntegral (fun s : ℂ => f ‖s - a‖) (volume.restrict (Metric.ball a R)) := by
      unfold HasFiniteIntegral
      have heq : ∫⁻ s in Metric.ball a R, ‖f ‖s - a‖‖ₑ = ∫⁻ s in Metric.ball a R, ENNReal.ofReal (f ‖s - a‖) :=
        MeasureTheory.lintegral_congr_ae (hnn_ae.mono (fun s hs => Real.enorm_eq_ofReal hs))
      rw [heq, hlint_eq]; exact ENNReal.ofReal_lt_top
    refine ⟨⟨hf_ae, hfin⟩, ?_⟩
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn_ae hf_ae, hlint_eq,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity)
        (MeasureTheory.setIntegral_nonneg measurableSet_Ioo (fun r hr => mul_nonneg hr.1.le (hf_nn r hr.1))))]
  -- Case 1: `f r = r⁻¹` (`r * r⁻¹ = 1` on `(0, R)`):
  have h1 := hpolar_rad (fun r => r⁻¹) (fun r hr => inv_nonneg.mpr hr.le)
    (continuousOn_id.inv₀ (fun r hr => hr.1.ne'))
    ((integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne) :
      IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 R) volume).congr_fun
      (fun r hr => (mul_inv_cancel₀ hr.1.ne').symm) measurableSet_Ioo)
  have h1_val : ∫ r in Set.Ioo 0 R, r * r⁻¹ = R := by
    have heq : ∫ r in Set.Ioo 0 R, r * r⁻¹ = ∫ _r in Set.Ioo 0 R, (1 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun r hr => mul_inv_cancel₀ hr.1.ne')
    rw [heq, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hR.le]
  -- Case 2: `f r = (r * √r)⁻¹` (`r * (r * √r)⁻¹ = r ^ (-1/2 : ℝ)` on `(0, R)`):
  have h2_eq : ∀ r ∈ Set.Ioo (0 : ℝ) R, r * (r * Real.sqrt r)⁻¹ = r ^ (-(1 / 2 : ℝ)) := by
    intro r hr
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr.1.ne', one_mul, Real.sqrt_eq_rpow,
      Real.rpow_neg hr.1.le]
  have h2_int : IntegrableOn (fun r : ℝ => r * (r * Real.sqrt r)⁻¹) (Set.Ioo 0 R) volume := by
    have hi : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hi_Ioc : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hi
    exact (hi_Ioc.mono_set Set.Ioo_subset_Ioc_self).congr_fun (fun r hr => (h2_eq r hr).symm) measurableSet_Ioo
  have h2 := hpolar_rad (fun r => (r * Real.sqrt r)⁻¹)
    (fun r hr => inv_nonneg.mpr (mul_nonneg hr.le (Real.sqrt_nonneg r)))
    ((continuousOn_id.mul Real.continuous_sqrt.continuousOn).inv₀
      (fun r hr => mul_ne_zero hr.1.ne' (Real.sqrt_pos.mpr hr.1).ne'))
    h2_int
  have h2_val : ∫ r in Set.Ioo 0 R, r * (r * Real.sqrt r)⁻¹ = 2 * Real.sqrt R := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h2_eq,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by norm_num))]
    have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
    rw [h0, sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  refine ⟨h1.1, by rw [h1.2, h1_val], h2.1, by rw [h2.2, h2_val]; linarith only [Real.pi_pos, Real.sqrt_nonneg R]⟩

set_option maxHeartbeats 800000 in
/-- Ball average bound for the site-distance singular kernel
    `∑_i (d_i(s)⁻¹ + √R₁ * (d_i(s) * √d_i(s))⁻¹)` on `B(0, 2 R₁)`. -/
lemma r3_site_inv_ball_avg {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (D : Regime3Setup d c A_d u₀) :
    let R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ)
    let K_site : ℂ → ℝ := fun s =>
      ∑ i : Fin D.S.k, ((siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
        Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
          Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹)
    IntegrableOn K_site (Metric.ball (0 : ℂ) (2 * R₁)) volume ∧
    (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), K_site s ≤
      40 * (D.S.k : ℝ) / R₁ := by
  intro R₁ K_site
  have hN_pos : (0 : ℝ) < (D.S.N : ℝ) := Nat.cast_pos.mpr (by have := D.S.hN_ge2; omega)
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have h6R1_le : 6 * R₁ ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by
    dsimp [R₁]; nlinarith only [hN_pos]
  have h2R1_le : 2 * R₁ ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by
    dsimp [R₁]; nlinarith only [hN_pos]
  have hterm : ∀ i : Fin D.S.k,
      IntegrableOn (fun s : ℂ => (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
        Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
          Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹)
        (Metric.ball (0 : ℂ) (2 * R₁)) volume ∧
      (∫ s in Metric.ball (0 : ℂ) (2 * R₁),
        ((siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
          Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹)) ≤ 160 * Real.pi * R₁ := by
    intro i
    by_cases hex : ∃ s_i ∈ Metric.ball (0 : ℂ) (6 * R₁), D.zMap s_i = D.S.x i
    · rcases hex with ⟨s_i, hsi_6R, hsi_eq⟩
      have hsi_big : s_i ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) :=
        Metric.ball_subset_ball h6R1_le hsi_6R
      have hsub : Metric.ball (0 : ℂ) (2 * R₁) ⊆ Metric.ball s_i (8 * R₁) := by
        intro s hs
        have h1 : ‖s‖ < 2 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
        have h2 : ‖s_i‖ < 6 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hsi_6R
        rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_sub_le s s_i).trans_lt (by linarith only [h1, h2])
      have hbilip_s : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), (1 / 2 : ℝ) * ‖s - s_i‖ ≤ siteDistD D.S.N D.zMap (D.S.x i) s := by
        intro s hs
        have hs_big : s ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) :=
          Metric.ball_subset_ball h2R1_le hs
        have hbl := (D.hzMap_bilip s hs_big s_i hsi_big).1
        rw [hsi_eq] at hbl
        unfold siteDistD
        have hm := mul_le_mul_of_nonneg_left hbl hN_pos.le
        have hrew : (D.S.N : ℝ) * (1 / (2 * (D.S.N : ℝ)) * ‖s - s_i‖) = (1 / 2 : ℝ) * ‖s - s_i‖ := by
          field_simp [hN_pos.ne']
        linarith only [hm, hrew]
      obtain ⟨hi1, hb1, hi2, hb2⟩ := r3_inv_norm_ball_bound s_i (by positivity : 0 < 8 * R₁)
      have hdom_int : IntegrableOn (fun s : ℂ => 2 * ‖s - s_i‖⁻¹ +
          3 * Real.sqrt R₁ * (‖s - s_i‖ * Real.sqrt ‖s - s_i‖)⁻¹) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
        ((hi1.mono_set hsub).const_mul 2).add ((hi2.mono_set hsub).const_mul (3 * Real.sqrt R₁))
      have hae_meas : AEStronglyMeasurable (fun s : ℂ => (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
          Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹)
          (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
        have hc_d : ContinuousOn (fun s : ℂ => siteDistD D.S.N D.zMap (D.S.x i) s) (Metric.ball (0 : ℂ) (2 * R₁)) :=
          continuousOn_const.mul ((D.hzMap_diff.continuousOn.mono (Metric.ball_subset_ball h2R1_le)).sub continuousOn_const).norm
        have hne_d : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁) \ {s_i}, siteDistD D.S.N D.zMap (D.S.x i) s ≠ 0 := by
          intro s ⟨hs, hne⟩
          have hpos : 0 < ‖s - s_i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using hne))
          linarith only [hbilip_s s hs, hpos]
        have hc : ContinuousOn (fun s : ℂ => (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
            Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
              Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹)
            (Metric.ball (0 : ℂ) (2 * R₁) \ {s_i}) := by
          have hd_m : ContinuousOn (fun s : ℂ => siteDistD D.S.N D.zMap (D.S.x i) s)
              (Metric.ball (0 : ℂ) (2 * R₁) \ {s_i}) := hc_d.mono Set.diff_subset
          refine (hd_m.inv₀ hne_d).add (continuousOn_const.mul
            ((hd_m.mul (Real.continuous_sqrt.comp_continuousOn hd_m)).inv₀ (fun s hs =>
              mul_ne_zero (hne_d s hs) (Real.sqrt_pos.mpr (lt_of_le_of_ne (by unfold siteDistD; positivity) (hne_d s hs).symm)).ne')))
        have h1 := hc.aestronglyMeasurable (μ := volume) (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton s_i))
        have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s_i}) = volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
          Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton s_i)))
        rwa [hreq] at h1
      have hpt_le : ∀ᵐ s ∂(volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))),
          (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
            Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
              Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹ ≤
          2 * ‖s - s_i‖⁻¹ + 3 * Real.sqrt R₁ * (‖s - s_i‖ * Real.sqrt ‖s - s_i‖)⁻¹ := by
        have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s_i}) = volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
          Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton s_i)))
        rw [← hreq]
        filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton s_i))] with s ⟨hs, hne⟩
        have hpos : 0 < ‖s - s_i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using hne))
        have hd_ge := hbilip_s s hs
        have ht1 : (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ ≤ 2 * ‖s - s_i‖⁻¹ := by
          calc (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ ≤ ((1 / 2 : ℝ) * ‖s - s_i‖)⁻¹ :=
                inv_anti₀ (by positivity) hd_ge
            _ = 2 * ‖s - s_i‖⁻¹ := by rw [mul_inv]; norm_num
        have ht2 : (siteDistD D.S.N D.zMap (D.S.x i) s * Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹ ≤
            3 * (‖s - s_i‖ * Real.sqrt ‖s - s_i‖)⁻¹ := by
          have hsq : (1 / 3 : ℝ) * (‖s - s_i‖ * Real.sqrt ‖s - s_i‖) ≤
              siteDistD D.S.N D.zMap (D.S.x i) s * Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s) := by
            have hs_sq := Real.sqrt_le_sqrt hd_ge
            rw [Real.sqrt_mul (by norm_num)] at hs_sq
            have h12 : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (1 / 2) := by
              rw [← sq_le_sq₀ (by norm_num) (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            calc (1 / 3 : ℝ) * (‖s - s_i‖ * Real.sqrt ‖s - s_i‖)
                ≤ ((1 / 2 : ℝ) * Real.sqrt (1 / 2)) * (‖s - s_i‖ * Real.sqrt ‖s - s_i‖) :=
                  mul_le_mul_of_nonneg_right h12 (by positivity)
              _ = ((1 / 2 : ℝ) * ‖s - s_i‖) * (Real.sqrt (1 / 2) * Real.sqrt ‖s - s_i‖) := by ring
              _ ≤ siteDistD D.S.N D.zMap (D.S.x i) s * Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s) :=
                  mul_le_mul hd_ge hs_sq (by positivity) (by unfold siteDistD; positivity)
          calc (siteDistD D.S.N D.zMap (D.S.x i) s * Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹
              ≤ ((1 / 3 : ℝ) * (‖s - s_i‖ * Real.sqrt ‖s - s_i‖))⁻¹ := inv_anti₀ (by positivity) hsq
            _ = 3 * (‖s - s_i‖ * Real.sqrt ‖s - s_i‖)⁻¹ := by rw [mul_inv]; norm_num
        have hm2 := mul_le_mul_of_nonneg_left ht2 (Real.sqrt_nonneg R₁)
        linarith only [ht1, hm2]
      have hint : IntegrableOn (fun s : ℂ => (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
          Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
        refine Integrable.mono' hdom_int hae_meas ?_
        filter_upwards [hpt_le] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (by unfold siteDistD; positivity)]
        exact hs
      refine ⟨hint, ?_⟩
      have hmono := MeasureTheory.integral_mono_ae hint hdom_int hpt_le
      rw [MeasureTheory.integral_add ((hi1.mono_set hsub).const_mul 2) ((hi2.mono_set hsub).const_mul (3 * Real.sqrt R₁)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
      have hm1 : ∫ s in Metric.ball (0 : ℂ) (2 * R₁), ‖s - s_i‖⁻¹ ≤ 2 * Real.pi * (8 * R₁) :=
        (MeasureTheory.setIntegral_mono_set hi1 (Filter.Eventually.of_forall fun _ => by positivity)
          (MeasureTheory.ae_of_all _ (fun _ h => hsub h))).trans hb1
      have hm2 : ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (‖s - s_i‖ * Real.sqrt ‖s - s_i‖)⁻¹ ≤ 4 * Real.pi * Real.sqrt (8 * R₁) :=
        (MeasureTheory.setIntegral_mono_set hi2 (Filter.Eventually.of_forall fun _ => by positivity)
          (MeasureTheory.ae_of_all _ (fun _ h => hsub h))).trans hb2
      have hsq8 : Real.sqrt R₁ * Real.sqrt (8 * R₁) ≤ 3 * R₁ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), ← mul_assoc, mul_comm (Real.sqrt R₁) (Real.sqrt 8),
          mul_assoc, Real.mul_self_sqrt hR₁_pos.le]
        have h8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right h8 hR₁_pos.le
      have h2_le : 3 * Real.sqrt R₁ * (4 * Real.pi * Real.sqrt (8 * R₁)) ≤ 36 * Real.pi * R₁ := by
        have hrew : 3 * Real.sqrt R₁ * (4 * Real.pi * Real.sqrt (8 * R₁)) =
            12 * Real.pi * (Real.sqrt R₁ * Real.sqrt (8 * R₁)) := by ring
        rw [hrew]; nlinarith only [hsq8, Real.pi_pos]
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hm2 (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt R₁))
      nlinarith only [hmono, hcomb, h2_le, Real.pi_pos, hR₁_pos]
    · -- No preimage in `B(0, 6 R₁)`: then `siteDistD D.S.N D.zMap (D.S.x i) s ≥ R₁ / 4` on `B(0, 2 R₁)`!
      have hd_ge : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), R₁ / 4 ≤ siteDistD D.S.N D.zMap (D.S.x i) s := by
        intro s hs
        by_contra hlt; push_neg at hlt
        have hs_big : s ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) := Metric.ball_subset_ball h2R1_le hs
        have hzs_le : ‖D.zMap s‖ ≤ 4 * (10 : ℝ)⁻¹ ^ 9 := by
          have h1 := (D.hzMap_spec s hs_big).2.2.1
          have h2 : ‖s‖ < 2 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
          calc ‖D.zMap s‖ ≤ (2 / (D.S.N : ℝ)) * (2 * R₁) := h1.trans (mul_le_mul_of_nonneg_left h2.le (by positivity))
            _ = 4 * (10 : ℝ)⁻¹ ^ 9 := by dsimp [R₁]; field_simp [hN_pos.ne']; ring
        have hdiff_lt : ‖D.zMap s - D.S.x i‖ < (1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9 := by
          unfold siteDistD at hlt
          have h1 : ‖D.zMap s - D.S.x i‖ < (R₁ / 4) / (D.S.N : ℝ) := (lt_div_iff₀' hN_pos).mpr hlt
          have h2 : (R₁ / 4) / (D.S.N : ℝ) = (1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9 := by dsimp [R₁]; field_simp [hN_pos.ne']
          rwa [h2] at h1
        have hxi_lt : ‖D.S.x i‖ < (17 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9 := by
          have htri : ‖D.S.x i‖ ≤ ‖D.zMap s‖ + ‖D.zMap s - D.S.x i‖ := by
            have := norm_sub_le (D.zMap s) (D.zMap s - D.S.x i); simpa using this
          linarith only [htri, hzs_le, hdiff_lt]
        have hxi_ball : D.S.x i ∈ Metric.ball (0 : ℂ) (4 * (10 : ℝ)⁻¹ ^ 3) := by
          rw [Metric.mem_ball, dist_zero_right]
          have hc : (17 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9 ≤ 4 * (10 : ℝ)⁻¹ ^ 3 := by norm_num
          linarith only [hxi_lt, hc]
        have hlin := r3_sigmaCoord_close_linear D.S D.hk_big hxi_ball
        set s_i : ℂ := sigmaCoord D.S.α (D.S.x i)
        have hsi_norm : ‖s_i‖ < 6 * R₁ := by
          have htri : ‖s_i‖ ≤ (D.S.N : ℝ) * ‖D.S.x i‖ + ‖s_i - (D.S.N : ℂ) * D.S.x i‖ := by
            have := norm_add_le ((D.S.N : ℂ) * D.S.x i) (s_i - (D.S.N : ℂ) * D.S.x i)
            rw [norm_mul, Complex.norm_natCast] at this; simpa using this
          have h1 : ‖s_i‖ ≤ (11 / 10 : ℝ) * (D.S.N : ℝ) * ‖D.S.x i‖ := by linarith only [htri, hlin]
          have h2 : (11 / 10 : ℝ) * (D.S.N : ℝ) * ‖D.S.x i‖ < (11 / 10 : ℝ) * (D.S.N : ℝ) * ((17 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9) :=
            mul_lt_mul_of_pos_left hxi_lt (by positivity)
          have h3 : (11 / 10 : ℝ) * (D.S.N : ℝ) * ((17 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9) < 6 * R₁ := by
            dsimp [R₁]; nlinarith only [hN_pos]
          linarith only [h1, h2, h3]
        -- Also `D.zMap s_i = D.S.x i` since `sigmaCoord D.S.α (D.zMap s_i) = s_i = sigmaCoord D.S.α (D.S.x i)` and `sigmaCoord` is injective!
        -- Wait: prove `D.zMap s_i = D.S.x i` directly via `sigmaCoord_univalent_inverse`!
        have hsi_big : s_i ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) :=
          Metric.ball_subset_ball h6R1_le (by rw [Metric.mem_ball, dist_zero_right]; exact hsi_norm)
        have hN_ge_A₀ : 16 * (3 : ℝ) ^ 2 ≤ (D.S.N : ℝ) := by
          have h1 : (10 : ℝ) ^ 15 ≤ (D.S.N : ℝ) := by
            have := D.S.hNk; have := D.hk_big; exact_mod_cast (show 10 ^ 15 ≤ D.S.N by
              have hN_ge := D.S.hN_ge; have hd := D.S.hd_big
              have : (10 : ℝ) ^ 99 ≤ (D.S.N : ℝ) := by
                have h2 : (1 / 2 : ℝ) ≤ 1 - 2 * (10 : ℝ)⁻¹ ^ 40 := by norm_num
                have h3 : (1 / 2 : ℝ) * (d : ℝ) ≤ (D.S.N : ℝ) := (mul_le_mul_of_nonneg_right h2 (by linarith only [hd])).trans hN_ge
                have h4 : (10 : ℝ) ^ 99 ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 100 := by norm_num
                exact h4.trans ((mul_le_mul_of_nonneg_left hd (by norm_num)).trans h3)
              exact_mod_cast (show (10 : ℝ) ^ 15 ≤ (D.S.N : ℝ) by
                have hc : (10 : ℝ) ^ 15 ≤ (10 : ℝ) ^ 99 := by norm_num
                linarith only [hc, this]))
          have hc : 16 * (3 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 15 := by norm_num
          linarith only [hc, h1]
        have hinv := sigmaCoord_univalent_inverse (A₀ := 3) (h₀ := (10 : ℝ)⁻¹ ^ 3)
          (by norm_num) (by positivity) (by norm_num) hN_ge_A₀ D.S.α D.S.hmean D.S.hα_bdd
          (D.S.hvc_le.trans (by norm_num))
        obtain ⟨_, _, _, _, zM, _, _, _, _, hleft⟩ := hinv
        have hzM1 : zM s_i = D.zMap s_i := by
          have h1 := (D.hzMap_spec s_i hsi_big).1
          have h2 := (D.hzMap_spec s_i hsi_big).2.1
          simpa [h2] using hleft (D.zMap s_i) h1 (by rwa [h2])
        have hzM2 : zM s_i = D.S.x i := hleft (D.S.x i) hxi_ball hsi_big
        exact hex ⟨s_i, by rw [Metric.mem_ball, dist_zero_right]; exact hsi_norm, hzM1.symm.trans hzM2⟩
      have hpt_le : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁),
          (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
            Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
              Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹ ≤ 12 / R₁ := by
        intro s hs
        have hd := hd_ge s hs
        have hd_pos : 0 < siteDistD D.S.N D.zMap (D.S.x i) s := by linarith only [hd, hR₁_pos]
        have ht1 : (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ ≤ 4 / R₁ := by
          calc (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ ≤ (R₁ / 4)⁻¹ := inv_anti₀ (by positivity) hd
            _ = 4 / R₁ := by field_simp [hR₁_pos.ne']
        have ht2 : Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹ ≤ 8 / R₁ := by
          have hsq : Real.sqrt (R₁ / 4) = Real.sqrt R₁ / 2 := by
            rw [Real.sqrt_div hR₁_pos.le, show Real.sqrt 4 = 2 by norm_num]
          have hprod : (R₁ / 4) * (Real.sqrt R₁ / 2) ≤
              siteDistD D.S.N D.zMap (D.S.x i) s * Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s) :=
            mul_le_mul hd (by rw [← hsq]; exact Real.sqrt_le_sqrt hd) (by positivity) hd_pos.le
          have hinv' := inv_anti₀ (by positivity : 0 < (R₁ / 4) * (Real.sqrt R₁ / 2)) hprod
          have hm := mul_le_mul_of_nonneg_left hinv' (Real.sqrt_nonneg R₁)
          have hrew : Real.sqrt R₁ * ((R₁ / 4) * (Real.sqrt R₁ / 2))⁻¹ = 8 / R₁ := by
            have hsr : Real.sqrt R₁ ≠ 0 := (Real.sqrt_pos.mpr hR₁_pos).ne'
            field_simp [hR₁_pos.ne', hsr]; ring
          rw [hrew] at hm; exact hm
        linarith only [ht1, ht2, show (4 : ℝ) / R₁ + 8 / R₁ = 12 / R₁ by ring]
      have hvol_ball : (volume (Metric.ball (0 : ℂ) (2 * R₁))).toReal = Real.pi * (2 * R₁) ^ 2 := by
        rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
          ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
      have hvol_lt : volume (Metric.ball (0 : ℂ) (2 * R₁)) ≠ ⊤ := by
        rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
      have hc_d : ContinuousOn (fun s : ℂ => siteDistD D.S.N D.zMap (D.S.x i) s) (Metric.ball (0 : ℂ) (2 * R₁)) :=
        continuousOn_const.mul ((D.hzMap_diff.continuousOn.mono (Metric.ball_subset_ball h2R1_le)).sub continuousOn_const).norm
      have hc : ContinuousOn (fun s : ℂ => (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
          Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹) (Metric.ball (0 : ℂ) (2 * R₁)) :=
        (hc_d.inv₀ (fun s hs => (by linarith only [hd_ge s hs, hR₁_pos] : 0 < siteDistD D.S.N D.zMap (D.S.x i) s).ne')).add
          (continuousOn_const.mul ((hc_d.mul (Real.continuous_sqrt.comp_continuousOn hc_d)).inv₀ (fun s hs =>
            mul_ne_zero (by linarith only [hd_ge s hs, hR₁_pos] : 0 < siteDistD D.S.N D.zMap (D.S.x i) s).ne'
              (Real.sqrt_pos.mpr (by linarith only [hd_ge s hs, hR₁_pos])).ne')))
      have hint : IntegrableOn (fun s : ℂ => (siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
          Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
        refine Integrable.mono' (integrableOn_const hvol_lt : IntegrableOn (fun _ : ℂ => 12 / R₁) _ _)
          (hc.aestronglyMeasurable Metric.isOpen_ball.measurableSet) ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (by unfold siteDistD; positivity)]
        exact hpt_le s hs
      refine ⟨hint, ?_⟩
      have hmono := MeasureTheory.setIntegral_mono_on hint (integrableOn_const hvol_lt) Metric.isOpen_ball.measurableSet hpt_le
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, hvol_ball] at hmono
      have hrew : Real.pi * (2 * R₁) ^ 2 * (12 / R₁) = 48 * Real.pi * R₁ := by field_simp [hR₁_pos.ne']; ring
      rw [hrew] at hmono; nlinarith only [hmono, Real.pi_pos, hR₁_pos]
  have hint_all : IntegrableOn K_site (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
    integrableOn_finset_sum_aux Finset.univ _ (fun i _ => (hterm i).1)
  refine ⟨hint_all, ?_⟩
  rw [show ∫ s in Metric.ball (0 : ℂ) (2 * R₁), K_site s =
      ∑ i : Fin D.S.k, ∫ s in Metric.ball (0 : ℂ) (2 * R₁),
        ((siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
          Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
            Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹) from
    setIntegral_finset_sum_aux Finset.univ _ (fun i _ => (hterm i).1)]
  have hsum_le : ∑ i : Fin D.S.k, ∫ s in Metric.ball (0 : ℂ) (2 * R₁),
      ((siteDistD D.S.N D.zMap (D.S.x i) s)⁻¹ +
        Real.sqrt R₁ * (siteDistD D.S.N D.zMap (D.S.x i) s *
          Real.sqrt (siteDistD D.S.N D.zMap (D.S.x i) s))⁻¹) ≤
      (D.S.k : ℝ) * (160 * Real.pi * R₁) := by
    calc _ ≤ ∑ _i : Fin D.S.k, (160 * Real.pi * R₁) := Finset.sum_le_sum (fun i _ => (hterm i).2)
      _ = (D.S.k : ℝ) * (160 * Real.pi * R₁) := by simp
  have hpi_pos : 0 < Real.pi * (2 * R₁) ^ 2 := by positivity
  calc (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∑ i : Fin D.S.k, _
      ≤ (Real.pi * (2 * R₁) ^ 2)⁻¹ * ((D.S.k : ℝ) * (160 * Real.pi * R₁)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpi_pos.le)
    _ = 40 * (D.S.k : ℝ) / R₁ := by field_simp [Real.pi_pos.ne', hR₁_pos.ne']; ring

/-- Elementary `rpow`-free Hölder inequality: `(∑ a_i)³ ≤ k * (∑ a_i √a_i)²` for `a_i ≥ 0`. -/
lemma r3_sum_cube_le_sq_three_halves {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin k, a i) ^ 3 ≤ (k : ℝ) * (∑ i : Fin k, a i * Real.sqrt (a i)) ^ 2 := by
  set S₁ : ℝ := ∑ i : Fin k, a i
  set S_half : ℝ := ∑ i : Fin k, Real.sqrt (a i)
  set S_32 : ℝ := ∑ i : Fin k, a i * Real.sqrt (a i)
  have hS1_nn : 0 ≤ S₁ := Finset.sum_nonneg (fun i _ => ha i)
  by_cases hS1_0 : S₁ = 0
  · rw [hS1_0]; simp [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)]
  have hS1_pos : 0 < S₁ := lt_of_le_of_ne hS1_nn (Ne.symm hS1_0)
  -- CS #1: `S_half² ≤ k * S₁`:
  have hcs1 : S_half ^ 2 ≤ (k : ℝ) * S₁ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1 : ℝ)) (fun i => Real.sqrt (a i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have hsq : ∑ i : Fin k, (Real.sqrt (a i)) ^ 2 = S₁ :=
      Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (ha i))
    rwa [hsq] at h
  -- CS #2: `S₁² ≤ S_half * S_32` using `a_i = (a_i^{1/4}) * (a_i^{3/4})`:
  have hcs2 : S₁ ^ 2 ≤ S_half * S_32 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin k => Real.sqrt (Real.sqrt (a i)))
      (fun i : Fin k => Real.sqrt (a i * Real.sqrt (a i)))
    have hprod : ∑ i : Fin k, Real.sqrt (Real.sqrt (a i)) * Real.sqrt (a i * Real.sqrt (a i)) = S₁ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Real.sqrt_mul (Real.sqrt_nonneg _),
        show Real.sqrt (a i) * (a i * Real.sqrt (a i)) = a i * (Real.sqrt (a i) * Real.sqrt (a i)) by ring,
        Real.mul_self_sqrt (ha i), Real.sqrt_mul_self (ha i)]
    have hsq1 : ∑ i : Fin k, (Real.sqrt (Real.sqrt (a i))) ^ 2 = S_half :=
      Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (Real.sqrt_nonneg _))
    have hsq2 : ∑ i : Fin k, (Real.sqrt (a i * Real.sqrt (a i))) ^ 2 = S_32 :=
      Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (mul_nonneg (ha i) (Real.sqrt_nonneg _)))
    rwa [hprod, hsq1, hsq2] at h
  -- Combine: `S₁⁴ ≤ S_half² * S_32² ≤ k * S₁ * S_32²`, divide by `S₁ > 0`!
  have h4 : S₁ ^ 4 ≤ (k : ℝ) * S₁ * S_32 ^ 2 := by
    calc S₁ ^ 4 = (S₁ ^ 2) ^ 2 := by ring
      _ ≤ (S_half * S_32) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs2 2
      _ = S_half ^ 2 * S_32 ^ 2 := mul_pow _ _ _
      _ ≤ ((k : ℝ) * S₁) * S_32 ^ 2 := mul_le_mul_of_nonneg_right hcs1 (sq_nonneg _)
  have hrew : S₁ ^ 3 * S₁ ≤ ((k : ℝ) * S_32 ^ 2) * S₁ := by linarith only [h4]
  exact le_of_mul_le_mul_right hrew hS1_pos

set_option maxHeartbeats 800000 in
/-- First-cosine Fourier upper bound for an **inside** site `i` (`∃ s_i, ‖s_i‖ < R ∧ zMap s_i = S.x i`). -/
lemma r3_zlog_inside_bound {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (D : Regime3Setup d c A_d u₀) {R : ℝ}
    (hR_lo : (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2 ≤ R)
    (hR_hi : R ≤ (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ))
    (i : Fin D.S.k) {s_i : ℂ} (hsi_lt : ‖s_i‖ < R) (hsi_eq : D.zMap s_i = D.S.x i) :
    IntervalIntegrable (fun θ : ℝ => Real.cos θ * Real.log ‖1 - D.zMap (circleMap 0 R θ) / D.S.x i‖) volume 0 (2 * Real.pi) ∧
    -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.log ‖1 - D.zMap (circleMap 0 R θ) / D.S.x i‖) ≤
      Real.pi * R ^ 2 / (D.S.N : ℝ) * (1 + 2000 * (10 : ℝ)⁻¹ ^ 9 + (10 : ℝ)⁻¹ ^ 4) := by
  have hN_le_d : (D.S.N : ℝ) ≤ (d : ℝ) := by have := D.S.hNk; exact_mod_cast (show D.S.N ≤ d by omega)
  obtain ⟨hk_pos, hN_pos, _, hkN_le, hlog_ge1, hkN_log1, _, _, _, _, _, _, _⟩ :=
    r3_scale_arith D.S.hd_big D.hk_big D.S.hk_le D.S.hN_ge hN_le_d
  set R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ)
  have hR1_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have hR_pos : 0 < R := by linarith only [hR_lo, hR1_pos]
  have h2R1_le : 2 * R₁ ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by dsimp [R₁]; nlinarith only [hN_pos]
  have hsi_ne : s_i ≠ 0 := fun h0 => D.S.hx_ne i (by rw [← hsi_eq, h0, D.hzMap_0])
  have hsi_2R1 : s_i ∈ Metric.ball (0 : ℂ) (2 * R₁) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith only [hsi_lt, hR_hi, hR1_pos]
  have hsi_big : s_i ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) := Metric.ball_subset_ball h2R1_le hsi_2R1
  -- Define removable-singularity quotient `q(s) = (1 - zMap s / x_i) / (1 - s / s_i)` on `B(0, 2 R₁)`:
  let f : ℂ → ℂ := fun s => 1 - D.zMap s / D.S.x i
  let q : ℂ → ℂ := fun s => if s = s_i then (deriv D.zMap s_i / D.S.x i) * s_i else f s / (1 - s / s_i)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 (2 * R₁)) :=
    (differentiableOn_const 1).sub ((D.hzMap_diff.mono (Metric.ball_subset_ball h2R1_le)).div_const (D.S.x i))
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 (2 * R₁)) := by
    have hq_punct : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) (2 * R₁) \ {s_i}) := by
      intro s ⟨hs, hne⟩
      have hne' : s ≠ s_i := by simpa using hne
      have hden_ne : 1 - s / s_i ≠ 0 := fun h0 => hne' ((div_eq_one_iff_eq hsi_ne).mp (sub_eq_zero.mp h0).symm)
      have hda : DifferentiableAt ℂ (fun w => f w / (1 - w / s_i)) s :=
        (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs)).div
          ((differentiableAt_const 1).sub (differentiableAt_id.div_const s_i)) hden_ne
      refine (hda.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hne'] with w hw
      simp [q, hw]
    have hq_cont_si : ContinuousAt q s_i := by
      have hf_d : HasDerivAt f (-(deriv D.zMap s_i / D.S.x i)) s_i := by
        have hz_d := (D.hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hsi_big)).hasDerivAt
        exact ((hasDerivAt_const s_i (1 : ℂ)).sub (hz_d.div_const (D.S.x i))).congr_deriv (by ring)
      have hfsi : f s_i = 0 := by simp [f, hsi_eq, div_self (D.S.hx_ne i)]
      have hslope := hasDerivAt_iff_tendsto_slope.mp hf_d
      have hlim : Tendsto (fun w => f w / (1 - w / s_i)) (𝓝[≠] s_i) (𝓝 ((deriv D.zMap s_i / D.S.x i) * s_i)) := by
        have hmul := hslope.mul_const (-s_i)
        rw [show -(deriv D.zMap s_i / D.S.x i) * -s_i = (deriv D.zMap s_i / D.S.x i) * s_i by ring] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hne : w - s_i ≠ 0 := sub_ne_zero.mpr hw
        simp only [slope_def_field, hfsi, sub_zero]
        have hden : 1 - w / s_i = -(w - s_i) / s_i := by field_simp [hsi_ne]; ring
        rw [hden]; field_simp [hsi_ne, hne]
      exact continuousWithinAt_compl_self.mp (by
        rw [ContinuousWithinAt]; simpa [q] using hlim.congr' (by
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hne : w ≠ s_i := hw
          simp [q, hne]))
    exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.isOpen_ball.mem_nhds hsi_2R1)).mp ⟨hq_punct, hq_cont_si⟩
  have hq_ne : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), q s ≠ 0 := by
    intro s hs
    by_cases heq : s = s_i
    · rw [heq]; simp only [q, if_pos rfl]
      exact mul_ne_zero (div_ne_zero (D.hzMap_dne s_i hsi_big) (D.S.hx_ne i)) hsi_ne
    · simp only [q, if_neg heq]
      have hden_ne : 1 - s / s_i ≠ 0 := fun h0 => heq ((div_eq_one_iff_eq hsi_ne).mp (sub_eq_zero.mp h0).symm)
      have hf_ne : f s ≠ 0 := by
        intro h0
        have hz_eq : D.zMap s = D.S.x i := (div_eq_one_iff_eq (D.S.hx_ne i)).mp (sub_eq_zero.mp h0).symm
        exact heq (D.hzMap_inj (Metric.ball_subset_ball h2R1_le hs) hsi_big (hz_eq.trans hsi_eq.symm))
      exact div_ne_zero hf_ne hden_ne
  obtain ⟨H, hH_diff, hH_spec⟩ := exists_holomorphic_neg_log_ball (by positivity : 0 < 2 * R₁) hq_diff hq_ne
  -- Set `h s := -H s`: holomorphic on `B(0, 2 R₁)`, `exp (h s) = q s`, `(h s).re = Real.log ‖q s‖`:
  let h : ℂ → ℂ := fun s => -H s
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 (2 * R₁)) := hH_diff.neg
  have hh_exp : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), Complex.exp (h s) = q s := fun s hs => by
    dsimp [h]; exact (hH_spec s hs).1
  have hh_re : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), (h s).re = Real.log ‖q s‖ := fun s hs => by
    dsimp [h]; rw [(hH_spec s hs).2, neg_neg]
  -- Compute `deriv h 0 = s_i⁻¹ - (deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹` via differentiating `f s = (1 - s / s_i) * exp (h s)` at `0`!
  have h0_2R1 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * R₁) := Metric.mem_ball_self (by positivity)
  have h0_big : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) := Metric.ball_subset_ball h2R1_le h0_2R1
  have hdh0 : deriv h 0 = s_i⁻¹ - (deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹ := by
    have hev_eq : f =ᶠ[𝓝 (0 : ℂ)] fun s => (1 - s / s_i) * Complex.exp (h s) := by
      have hnh : Metric.ball (0 : ℂ) (2 * R₁) ∩ {s : ℂ | s ≠ s_i} ∈ 𝓝 (0 : ℂ) :=
        (Metric.isOpen_ball.inter isOpen_ne).mem_nhds ⟨h0_2R1, hsi_ne.symm⟩
      filter_upwards [hnh] with s ⟨hs_b, hs_ne⟩
      rw [hh_exp s hs_b]; simp only [q, if_neg hs_ne]
      have hden_ne : 1 - s / s_i ≠ 0 := fun h0 => hs_ne ((div_eq_one_iff_eq hsi_ne).mp (sub_eq_zero.mp h0).symm)
      rw [mul_div_cancel₀ _ hden_ne]
    have hq0 : q 0 = 1 := by simp [q, hsi_ne.symm, f, D.hzMap_0]
    have hexp0 : Complex.exp (h 0) = 1 := by rw [hh_exp 0 h0_2R1, hq0]
    have hd_lhs : HasDerivAt f (-(deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹) 0 := by
      have hz0 := (D.hzMap_spec 0 h0_big).2.2.2.1; rw [D.hzMap_0] at hz0
      refine ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hz0.div_const (D.S.x i))).congr_deriv ?_
      rw [zero_sub, div_eq_mul_inv, mul_inv, mul_comm]
    have hd_rhs : HasDerivAt (fun s => (1 - s / s_i) * Complex.exp (h s)) (-(s_i⁻¹) + deriv h 0) 0 := by
      have hd1 : HasDerivAt (fun s : ℂ => 1 - s / s_i) (-(s_i⁻¹)) 0 := by
        refine ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (0 : ℂ)).div_const s_i)).congr_deriv ?_
        ring
      have hd2 : HasDerivAt (fun s => Complex.exp (h s)) (deriv h 0 * Complex.exp (h 0)) 0 := by
        have hh_d := (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0_2R1)).hasDerivAt
        exact (Complex.hasDerivAt_exp (h 0)).comp 0 hh_d |> fun hd => hd.congr_deriv (by ring)
      have hmul := hd1.mul hd2
      refine hmul.congr_deriv ?_
      rw [zero_div, sub_zero, hexp0]; ring
    have heq_d : -(deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹ = -(s_i⁻¹) + deriv h 0 := by
      rw [← hd_lhs.deriv, hev_eq.deriv_eq, hd_rhs.deriv]
    linear_combination -heq_d
  -- On `circleMap 0 R θ`, `log ‖f s‖ = log ‖1 - s / s_i‖ + (h s).re`:
  have hsplit_θ : ∀ θ : ℝ, Real.log ‖1 - D.zMap (circleMap 0 R θ) / D.S.x i‖ =
      Real.log ‖1 - circleMap 0 R θ / s_i‖ + (h (circleMap 0 R θ)).re := by
    intro θ
    set s : ℂ := circleMap 0 R θ
    have hs_norm : ‖s‖ = R := by simp [s, circleMap, abs_of_pos hR_pos]
    have hs_2R1 : s ∈ Metric.ball (0 : ℂ) (2 * R₁) := by rw [Metric.mem_ball, dist_zero_right, hs_norm]; linarith only [hR_hi, hR1_pos]
    have hs_ne_si : s ≠ s_i := fun h0 => by rw [h0] at hs_norm; linarith only [hsi_lt, hs_norm]
    have hden_ne : 1 - s / s_i ≠ 0 := fun h0 => hs_ne_si ((div_eq_one_iff_eq hsi_ne).mp (sub_eq_zero.mp h0).symm)
    have hq_ne_s : q s ≠ 0 := hq_ne s hs_2R1
    have hprod : 1 - D.zMap s / D.S.x i = (1 - s / s_i) * q s := by
      dsimp [q]; rw [if_neg hs_ne_si]; dsimp [f]; field_simp [hden_ne]
    rw [hprod, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hden_ne) (norm_ne_zero_iff.mpr hq_ne_s), hh_re s hs_2R1]
  have hint1 : IntervalIntegrable (fun θ : ℝ => Real.cos θ * Real.log ‖1 - circleMap 0 R θ / s_i‖) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable (fun θ _ => ?_)
    have hcm_c : ContinuousAt (fun t : ℝ => circleMap 0 R t) θ := (continuous_circleMap 0 R).continuousAt
    have hne : 1 - circleMap 0 R θ / s_i ≠ 0 := by
      intro h0
      have heq : circleMap 0 R θ = s_i := (div_eq_one_iff_eq hsi_ne).mp (sub_eq_zero.mp h0).symm
      have hn : ‖circleMap 0 R θ‖ = R := by simp [circleMap, abs_of_pos hR_pos]
      rw [heq] at hn; linarith only [hsi_lt, hn]
    have h1 : ContinuousAt (fun t : ℝ => 1 - circleMap 0 R t / s_i) θ :=
      continuousAt_const.sub (hcm_c.div_const s_i)
    have hlog_c : ContinuousAt (fun t : ℝ => Real.log ‖1 - circleMap 0 R t / s_i‖) θ :=
      ContinuousAt.comp (g := Real.log) (f := fun t => ‖1 - circleMap 0 R t / s_i‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)) h1.norm
    exact (Real.continuous_cos.continuousAt.mul hlog_c).continuousWithinAt
  have hcb_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (2 * R₁) :=
    Metric.closedBall_subset_ball (by linarith only [hR_hi, hR1_pos])
  have hint2 : IntervalIntegrable (fun θ : ℝ => Real.cos θ * (h (circleMap 0 R θ)).re) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable (fun θ _ => ?_)
    have hcm_m : circleMap 0 R θ ∈ Metric.ball (0 : ℂ) (2 * R₁) :=
      hcb_sub (by rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap, abs_of_pos hR_pos])
    have hc_h : ContinuousAt (fun t : ℝ => (h (circleMap 0 R t)).re) θ :=
      Complex.continuous_re.continuousAt.comp
        ((hh_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hcm_m)).comp (continuous_circleMap 0 R).continuousAt)
    exact (Real.continuous_cos.continuousAt.mul hc_h).continuousWithinAt
  have hfun_eq : (fun θ : ℝ => Real.cos θ * Real.log ‖1 - D.zMap (circleMap 0 R θ) / D.S.x i‖) =
      fun θ => Real.cos θ * Real.log ‖1 - circleMap 0 R θ / s_i‖ + Real.cos θ * (h (circleMap 0 R θ)).re := by
    ext θ; rw [hsplit_θ θ, mul_add]
  refine ⟨by rw [hfun_eq]; exact hint1.add hint2, ?_⟩
  rw [hfun_eq, intervalIntegral.integral_add hint1 hint2]
  have hI1 := fourier_cos_log_one_sub_inside hR_pos hsi_ne hsi_lt
  have hI2 := fourier_cos_re_holomorphic hR_pos (hh_diff.mono hcb_sub) (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0_2R1))
  rw [hI1, hI2, hdh0]
  -- Evaluate `-2 * R * (-π * (s_i.re / R) + π * R * Re(s_i⁻¹ - (σ'₀ * x_i)⁻¹))`:
  have h2nd := r3_sigma_second_order D.S D.hk_big D.hzMap_spec D.hσ_d0 hsi_ne
    (by have hlt2 : ‖s_i‖ ≤ 2 * R₁ := by linarith only [hsi_lt, hR_hi, hR1_pos]
        dsimp [R₁] at hlt2; linarith only [hlt2])
  rw [hsi_eq] at h2nd
  have hre_2nd : -2 * (s_i⁻¹.re - (deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹.re) ≤
      (1 / (D.S.N : ℝ)) * (1 + 2000 * (10 : ℝ)⁻¹ ^ 9) := by
    have habs := Complex.abs_re_le_norm (s_i⁻¹ - (deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹ + 1 / (2 * (D.S.N : ℂ)))
    have hre_c : (s_i⁻¹ - (deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹ + 1 / (2 * (D.S.N : ℂ))).re =
        (s_i⁻¹ - (deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹).re + 1 / (2 * (D.S.N : ℝ)) := by
      rw [Complex.add_re]; congr 1
      rw [show (1 : ℂ) / (2 * (D.S.N : ℂ)) = ((1 / (2 * (D.S.N : ℝ)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [hre_c] at habs
    have hlo := (abs_le.mp (habs.trans h2nd)).1
    rw [Complex.sub_re] at hlo
    have hmul : -2 * (s_i⁻¹.re - (deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹.re) ≤
        2 * (1 / (2 * (D.S.N : ℝ))) + 2 * (1000 * (10 : ℝ)⁻¹ ^ 9 / (D.S.N : ℝ)) := by linarith only [hlo]
    have hrew : 2 * (1 / (2 * (D.S.N : ℝ))) + 2 * (1000 * (10 : ℝ)⁻¹ ^ 9 / (D.S.N : ℝ)) =
        (1 / (D.S.N : ℝ)) * (1 + 2000 * (10 : ℝ)⁻¹ ^ 9) := by ring
    linarith only [hmul, hrew]
  have hre_si : s_i.re ≤ 15 * (D.S.k : ℝ) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ))) :=
    D.hsite_re_abs i s_i (by
      have hR0 : R ≤ 2 * ((10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200) := by
        have hc : (10 : ℝ)⁻¹ ^ 9 ≤ 2 * ((10 : ℝ)⁻¹ ^ 3 / 200) := by norm_num
        calc R ≤ (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) := hR_hi
          _ ≤ (2 * ((10 : ℝ)⁻¹ ^ 3 / 200)) * (D.S.N : ℝ) := mul_le_mul_of_nonneg_right hc hN_pos.le
          _ = 2 * ((10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) / 200) := by ring
      linarith only [hsi_lt, hR0]) hsi_eq
  have hre_si_tiny : 2 * Real.pi * s_i.re ≤ Real.pi * R ^ 2 / (D.S.N : ℝ) * (10 : ℝ)⁻¹ ^ 4 := by
    have hR2_ge : (1 / 4 : ℝ) * ((10 : ℝ)⁻¹ ^ 9) ^ 2 * (D.S.N : ℝ) ^ 2 ≤ R ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hR_lo 2
      have hrew : ((10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2) ^ 2 = (1 / 4 : ℝ) * ((10 : ℝ)⁻¹ ^ 9) ^ 2 * (D.S.N : ℝ) ^ 2 := by ring
      rwa [hrew] at h1
    have hkl : (D.S.k : ℝ) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ))) ≤ (10 : ℝ)⁻¹ ^ 28 * (D.S.N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hkN_log1 hN_pos.le
      have hrew : (D.S.k : ℝ) / (D.S.N : ℝ) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ))) * (D.S.N : ℝ) =
          (D.S.k : ℝ) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ))) := by field_simp [hN_pos.ne']
      rwa [hrew] at hm
    have hc : 30 * (10 : ℝ)⁻¹ ^ 28 ≤ (1 / 4 : ℝ) * ((10 : ℝ)⁻¹ ^ 9) ^ 2 * (10 : ℝ)⁻¹ ^ 4 := by norm_num
    have h2si : 2 * s_i.re ≤ R ^ 2 / (D.S.N : ℝ) * (10 : ℝ)⁻¹ ^ 4 := by
      calc 2 * s_i.re ≤ 30 * ((D.S.k : ℝ) * (1 + Real.log ((D.S.N : ℝ) / (D.S.k : ℝ)))) := by linarith only [hre_si]
        _ ≤ 30 * ((10 : ℝ)⁻¹ ^ 28 * (D.S.N : ℝ)) := mul_le_mul_of_nonneg_left hkl (by norm_num)
        _ = (30 * (10 : ℝ)⁻¹ ^ 28) * (D.S.N : ℝ) := by ring
        _ ≤ ((1 / 4 : ℝ) * ((10 : ℝ)⁻¹ ^ 9) ^ 2 * (10 : ℝ)⁻¹ ^ 4) * (D.S.N : ℝ) := mul_le_mul_of_nonneg_right hc hN_pos.le
        _ = ((1 / 4 : ℝ) * ((10 : ℝ)⁻¹ ^ 9) ^ 2 * (D.S.N : ℝ) ^ 2) / (D.S.N : ℝ) * (10 : ℝ)⁻¹ ^ 4 := by
            field_simp [hN_pos.ne']
        _ ≤ R ^ 2 / (D.S.N : ℝ) * (10 : ℝ)⁻¹ ^ 4 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR2_ge hN_pos.le) (by positivity)
    have hm := mul_le_mul_of_nonneg_left h2si Real.pi_pos.le
    calc 2 * Real.pi * s_i.re = Real.pi * (2 * s_i.re) := by ring
      _ ≤ Real.pi * (R ^ 2 / (D.S.N : ℝ) * (10 : ℝ)⁻¹ ^ 4) := hm
      _ = Real.pi * R ^ 2 / (D.S.N : ℝ) * (10 : ℝ)⁻¹ ^ 4 := by ring
  have hrew_tot : -2 * R * (-Real.pi * (s_i.re / R) + Real.pi * R * (s_i⁻¹ - (deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹).re) =
      2 * Real.pi * s_i.re + Real.pi * R ^ 2 * (-2 * (s_i⁻¹.re - (deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹.re)) := by
    rw [Complex.sub_re]; field_simp [hR_pos.ne']; ring
  rw [hrew_tot]
  have ht2 : Real.pi * R ^ 2 * (-2 * (s_i⁻¹.re - (deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹.re)) ≤
      Real.pi * R ^ 2 / (D.S.N : ℝ) * (1 + 2000 * (10 : ℝ)⁻¹ ^ 9) := by
    have hm := mul_le_mul_of_nonneg_left hre_2nd (by positivity : (0 : ℝ) ≤ Real.pi * R ^ 2)
    have hrew : Real.pi * R ^ 2 * (1 / (D.S.N : ℝ) * (1 + 2000 * (10 : ℝ)⁻¹ ^ 9)) =
        Real.pi * R ^ 2 / (D.S.N : ℝ) * (1 + 2000 * (10 : ℝ)⁻¹ ^ 9) := by ring
    rwa [hrew] at hm
  linarith only [hre_si_tiny, ht2]

set_option maxHeartbeats 800000 in
/-- First-cosine Fourier upper bound for an **outside** site `i` (`∀ s, ‖s‖ ≤ R → zMap s ≠ S.x i`). -/
lemma r3_zlog_outside_bound {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (D : Regime3Setup d c A_d u₀) {R : ℝ}
    (hR_lo : (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2 ≤ R)
    (hR_hi : R ≤ (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ))
    (i : Fin D.S.k) (hout : ∀ s : ℂ, ‖s‖ ≤ R → D.zMap s ≠ D.S.x i) :
    IntervalIntegrable (fun θ : ℝ => Real.cos θ * Real.log ‖1 - D.zMap (circleMap 0 R θ) / D.S.x i‖) volume 0 (2 * Real.pi) ∧
    -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.log ‖1 - D.zMap (circleMap 0 R θ) / D.S.x i‖) ≤
      Real.pi * R ^ 2 / (D.S.N : ℝ) * (3 / 2 + (10 : ℝ)⁻¹ ^ 4) := by
  have hN_le_d : (D.S.N : ℝ) ≤ (d : ℝ) := by have := D.S.hNk; exact_mod_cast (show D.S.N ≤ d by omega)
  obtain ⟨_, hN_pos, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    r3_scale_arith D.S.hd_big D.hk_big D.S.hk_le D.S.hN_ge hN_le_d
  have hN_big : (10 : ℝ) ^ 99 ≤ (D.S.N : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (d : ℝ) ≤ (D.S.N : ℝ) := by
      have hc : (1 / 2 : ℝ) ≤ 1 - 2 * (10 : ℝ)⁻¹ ^ 40 := by norm_num
      exact (mul_le_mul_of_nonneg_right hc (by linarith [D.S.hd_big])).trans D.S.hN_ge
    have h2 : (10 : ℝ) ^ 99 ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 100 := by norm_num
    exact h2.trans ((mul_le_mul_of_nonneg_left D.S.hd_big (by norm_num)).trans h1)
  set R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ)
  have hR1_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have hR_pos : 0 < R := by linarith only [hR_lo, hR1_pos]
  have h2R1_le : 2 * R₁ ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by dsimp [R₁]; nlinarith only [hN_pos]
  -- Step 1: `f(s) := 1 - D.zMap s / D.S.x i` is zero-free on an open ball `B(0, R_ex)` with `R < R_ex ≤ 2 R₁`!
  let f : ℂ → ℂ := fun s => 1 - D.zMap s / D.S.x i
  have hf_diff2 : DifferentiableOn ℂ f (Metric.ball 0 (2 * R₁)) :=
    (differentiableOn_const 1).sub ((D.hzMap_diff.mono (Metric.ball_subset_ball h2R1_le)).div_const (D.S.x i))
  have hex_Rex : ∃ R_ex : ℝ, R < R_ex ∧ R_ex ≤ 2 * R₁ ∧ ∀ s ∈ Metric.ball (0 : ℂ) R_ex, f s ≠ 0 := by
    by_cases hex_z : ∃ s₀ ∈ Metric.ball (0 : ℂ) (2 * R₁), D.zMap s₀ = D.S.x i
    · rcases hex_z with ⟨s₀, hs₀_b, hs₀_eq⟩
      have hgt : R < ‖s₀‖ := lt_of_not_ge (fun hle => hout s₀ hle hs₀_eq)
      refine ⟨‖s₀‖, hgt, (by simpa [Metric.mem_ball, dist_zero_right] using hs₀_b : ‖s₀‖ < 2 * R₁).le, fun s hs h0 => ?_⟩
      have hz_eq : D.zMap s = D.S.x i := (div_eq_one_iff_eq (D.S.hx_ne i)).mp (sub_eq_zero.mp h0).symm
      have hs_b : s ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) :=
        Metric.ball_subset_ball h2R1_le (Metric.ball_subset_ball (by simpa [Metric.mem_ball, dist_zero_right] using hs₀_b : ‖s₀‖ < 2 * R₁).le hs)
      have hs_eq := D.hzMap_inj hs_b (Metric.ball_subset_ball h2R1_le hs₀_b) (hz_eq.trans hs₀_eq.symm)
      have hlt : ‖s‖ < ‖s₀‖ := by simpa [Metric.mem_ball, dist_zero_right] using hs
      rw [hs_eq] at hlt; exact lt_irrefl _ hlt
    · refine ⟨2 * R₁, by linarith only [hR_hi, hR1_pos], le_rfl, fun s hs h0 => ?_⟩
      have hz_eq : D.zMap s = D.S.x i := (div_eq_one_iff_eq (D.S.hx_ne i)).mp (sub_eq_zero.mp h0).symm
      exact hex_z ⟨s, hs, hz_eq⟩
  obtain ⟨R_ex, hRex_gt, hRex_le, hf_ne_Rex⟩ := hex_Rex
  obtain ⟨H, hH_diff, hH_spec⟩ := exists_holomorphic_neg_log_ball (by linarith only [hR_pos, hRex_gt])
    (hf_diff2.mono (Metric.ball_subset_ball hRex_le)) hf_ne_Rex
  let h : ℂ → ℂ := fun s => -H s
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 R_ex) := hH_diff.neg
  have hh_re : ∀ s ∈ Metric.ball (0 : ℂ) R_ex, (h s).re = Real.log ‖f s‖ := fun s hs => by
    dsimp [h]; rw [(hH_spec s hs).2, neg_neg]
  have h0_Rex : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_ex := Metric.mem_ball_self (by linarith only [hR_pos, hRex_gt])
  have h0_big : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) := Metric.mem_ball_self (by positivity)
  have hdh0 : deriv h 0 = -(deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹ := by
    have hev : (fun s => Complex.exp (h s)) =ᶠ[𝓝 (0 : ℂ)] f := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by linarith only [hR_pos, hRex_gt] : 0 < R_ex)] with s hs
      dsimp [h]; exact (hH_spec s hs).1
    have hf0 : f 0 = 1 := by simp [f, D.hzMap_0]
    have hexp0 : Complex.exp (h 0) = 1 := by dsimp [h]; rw [(hH_spec 0 h0_Rex).1, hf0]
    have hd_lhs : HasDerivAt (fun s => Complex.exp (h s)) (deriv h 0) 0 := by
      have hh_d := (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0_Rex)).hasDerivAt
      have hc := (Complex.hasDerivAt_exp (h 0)).comp 0 hh_d
      refine hc.congr_deriv ?_; rw [hexp0, one_mul]
    have hd_rhs : HasDerivAt f (-(deriv (sigmaCoord D.S.α) 0 * D.S.x i)⁻¹) 0 := by
      have hz0 := (D.hzMap_spec 0 h0_big).2.2.2.1; rw [D.hzMap_0] at hz0
      refine ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hz0.div_const (D.S.x i))).congr_deriv ?_
      rw [zero_sub, div_eq_mul_inv, mul_inv, mul_comm]
    rw [← hd_lhs.deriv, hev.deriv_eq, hd_rhs.deriv]
  have hcb_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) R_ex := Metric.closedBall_subset_ball hRex_gt
  have hfun_eq : (fun θ : ℝ => Real.cos θ * Real.log ‖1 - D.zMap (circleMap 0 R θ) / D.S.x i‖) =
      fun θ => Real.cos θ * (h (circleMap 0 R θ)).re := by
    ext θ; congr 1
    exact (hh_re (circleMap 0 R θ) (hcb_sub (by rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap, abs_of_pos hR_pos]))).symm
  have hint : IntervalIntegrable (fun θ : ℝ => Real.cos θ * (h (circleMap 0 R θ)).re) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable (fun θ _ => ?_)
    have hcm_m : circleMap 0 R θ ∈ Metric.ball (0 : ℂ) R_ex :=
      hcb_sub (by rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap, abs_of_pos hR_pos])
    have hc_h : ContinuousAt (fun t : ℝ => (h (circleMap 0 R t)).re) θ :=
      Complex.continuous_re.continuousAt.comp
        ((hh_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hcm_m)).comp (continuous_circleMap 0 R).continuousAt)
    exact (Real.continuous_cos.continuousAt.mul hc_h).continuousWithinAt
  refine ⟨by rw [hfun_eq]; exact hint, ?_⟩
  rw [hfun_eq, fourier_cos_re_holomorphic hR_pos (hh_diff.mono hcb_sub) (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0_Rex)), hdh0]
  -- Step 2: Prove `(1 / 4) * 10⁻⁹ ≤ ‖D.S.x i‖`:
  have hxi_ge : (1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9 ≤ ‖D.S.x i‖ := by
    by_contra hlt; push_neg at hlt
    have hxi_ball : D.S.x i ∈ Metric.ball (0 : ℂ) (4 * (10 : ℝ)⁻¹ ^ 3) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hc : (1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9 ≤ 4 * (10 : ℝ)⁻¹ ^ 3 := by norm_num
      linarith only [hlt, hc]
    have hlin := r3_sigmaCoord_close_linear D.S D.hk_big hxi_ball
    set s_i : ℂ := sigmaCoord D.S.α (D.S.x i)
    have hsi_le_R : ‖s_i‖ ≤ R := by
      have htri : ‖s_i‖ ≤ (D.S.N : ℝ) * ‖D.S.x i‖ + ‖s_i - (D.S.N : ℂ) * D.S.x i‖ := by
        have := norm_add_le ((D.S.N : ℂ) * D.S.x i) (s_i - (D.S.N : ℂ) * D.S.x i)
        rw [norm_mul, Complex.norm_natCast] at this; simpa using this
      have h1 : ‖s_i‖ ≤ (11 / 10 : ℝ) * (D.S.N : ℝ) * ‖D.S.x i‖ := by linarith only [htri, hlin]
      have h2 : (11 / 10 : ℝ) * (D.S.N : ℝ) * ‖D.S.x i‖ ≤ (11 / 10 : ℝ) * (D.S.N : ℝ) * ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9) :=
        mul_le_mul_of_nonneg_left hlt.le (by positivity)
      have h3 : (11 / 10 : ℝ) * (D.S.N : ℝ) * ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9) ≤ (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2 := by
        have hc : (11 / 10 : ℝ) * ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9) ≤ (10 : ℝ)⁻¹ ^ 9 / 2 := by norm_num
        calc (11 / 10 : ℝ) * (D.S.N : ℝ) * ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9)
            = ((11 / 10 : ℝ) * ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9)) * (D.S.N : ℝ) := by ring
          _ ≤ ((10 : ℝ)⁻¹ ^ 9 / 2) * (D.S.N : ℝ) := mul_le_mul_of_nonneg_right hc hN_pos.le
          _ = (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2 := by ring
      have hR_lo' : (10 : ℝ)⁻¹ ^ 9 * (D.S.N : ℝ) / 2 ≤ R := hR_lo
      linarith only [h1, h2, h3, hR_lo']
    have hsi_big : s_i ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖s_i‖ ≤ R := hsi_le_R
        _ ≤ R₁ := hR_hi
        _ < 2 * (10 : ℝ)⁻¹ ^ 3 * (D.S.N : ℝ) := by dsimp [R₁]; linarith only [hN_pos]
    have hN_ge_A₀ : 16 * (3 : ℝ) ^ 2 ≤ (D.S.N : ℝ) := by
      have hc : 16 * (3 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 99 := by norm_num
      linarith only [hc, hN_big]
    obtain ⟨_, _, _, _, zM, _, _, _, _, hleft⟩ := sigmaCoord_univalent_inverse (A₀ := 3) (h₀ := (10 : ℝ)⁻¹ ^ 3)
      (by norm_num) (by positivity) (by norm_num) hN_ge_A₀ D.S.α D.S.hmean D.S.hα_bdd
      (D.S.hvc_le.trans (by norm_num))
    have hzM1 : zM s_i = D.zMap s_i := by
      have h1 := (D.hzMap_spec s_i hsi_big).1; have h2 := (D.hzMap_spec s_i hsi_big).2.1
      simpa [h2] using hleft (D.zMap s_i) h1 (by rwa [h2])
    exact hout s_i hsi_le_R (hzM1.symm.trans (hleft (D.S.x i) hxi_ball hsi_big))
  have hre_xi : (D.S.x i)⁻¹.re < 3 / 4 := D.hnonsmall_re i hxi_ge
  -- Step 3: Compare `Re ((σ'₀ * x_i)⁻¹)` with `(1 / N) * Re (x_i⁻¹)`!
  set σ'₀ : ℂ := deriv (sigmaCoord D.S.α) 0
  have hσ_diff : ‖σ'₀ - (D.S.N : ℂ)‖ ≤ 2 := by
    have hrew : σ'₀ - (D.S.N : ℂ) = 1 + ((D.S.N : ℂ)⁻¹) * ∑ l : Fin D.S.N, (D.S.α l - 1) ^ 2 := by
      dsimp [σ'₀]; rw [D.hσ_d0]; ring
    rw [hrew]
    have h1 := norm_add_le (1 : ℂ) (((D.S.N : ℂ)⁻¹) * ∑ l : Fin D.S.N, (D.S.α l - 1) ^ 2)
    rw [norm_one] at h1
    have hvc : ‖((D.S.N : ℂ)⁻¹) * ∑ l : Fin D.S.N, (D.S.α l - 1) ^ 2‖ ≤ 1 := D.S.hvc_le.trans (by norm_num)
    linarith only [h1, hvc]
  have hσ_lo : (D.S.N : ℝ) / 2 ≤ ‖σ'₀‖ := by
    have h1 := norm_sub_norm_le (D.S.N : ℂ) σ'₀
    rw [Complex.norm_natCast, norm_sub_rev] at h1
    have hN4 : (4 : ℝ) ≤ (D.S.N : ℝ) := by
      have hc : (4 : ℝ) ≤ (10 : ℝ) ^ 99 := by norm_num
      linarith only [hc, hN_big]
    linarith only [h1, hσ_diff, hN4]
  have hinv_diff : ‖σ'₀⁻¹ - ((D.S.N : ℂ))⁻¹‖ ≤ 4 / (D.S.N : ℝ) ^ 2 := by
    have hN_ne : (D.S.N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
    have hrew : σ'₀⁻¹ - ((D.S.N : ℂ))⁻¹ = -(σ'₀ - (D.S.N : ℂ)) / (σ'₀ * (D.S.N : ℂ)) := by
      have hσ_ne : σ'₀ ≠ 0 := D.hσ_d0_ne
      field_simp [hσ_ne, hN_ne]; ring
    rw [hrew, norm_div, norm_neg, norm_mul, Complex.norm_natCast]
    calc ‖σ'₀ - (D.S.N : ℂ)‖ / (‖σ'₀‖ * (D.S.N : ℝ))
        ≤ 2 / (((D.S.N : ℝ) / 2) * (D.S.N : ℝ)) :=
          div_le_div₀ (by norm_num) hσ_diff (by positivity) (mul_le_mul_of_nonneg_right hσ_lo hN_pos.le)
      _ = 4 / (D.S.N : ℝ) ^ 2 := by field_simp [hN_pos.ne']; ring
  have hxi_inv_le : ‖(D.S.x i)⁻¹‖ ≤ 4 * (10 : ℝ) ^ 9 := by
    rw [norm_inv]
    calc ‖D.S.x i‖⁻¹ ≤ ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9)⁻¹ := inv_anti₀ (by positivity) hxi_ge
      _ = 4 * (10 : ℝ) ^ 9 := by norm_num
  have herr_re : ((σ'₀ * D.S.x i)⁻¹).re ≤ (D.S.x i)⁻¹.re / (D.S.N : ℝ) + (10 : ℝ)⁻¹ ^ 4 / (2 * (D.S.N : ℝ)) := by
    have hsub : (σ'₀ * D.S.x i)⁻¹ - ((D.S.N : ℂ))⁻¹ * (D.S.x i)⁻¹ = (σ'₀⁻¹ - ((D.S.N : ℂ))⁻¹) * (D.S.x i)⁻¹ := by
      rw [mul_inv]; ring
    have hre_le := Complex.re_le_norm ((σ'₀ * D.S.x i)⁻¹ - ((D.S.N : ℂ))⁻¹ * (D.S.x i)⁻¹)
    have hre_N : (((D.S.N : ℂ))⁻¹ * (D.S.x i)⁻¹).re = (D.S.x i)⁻¹.re / (D.S.N : ℝ) := by
      rw [show ((D.S.N : ℂ))⁻¹ = (((D.S.N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inv_mul_eq_div]
    rw [Complex.sub_re, hre_N] at hre_le
    rw [hsub, norm_mul] at hre_le
    have hprod_le : ‖σ'₀⁻¹ - ((D.S.N : ℂ))⁻¹‖ * ‖(D.S.x i)⁻¹‖ ≤ (10 : ℝ)⁻¹ ^ 4 / (2 * (D.S.N : ℝ)) := by
      calc ‖σ'₀⁻¹ - ((D.S.N : ℂ))⁻¹‖ * ‖(D.S.x i)⁻¹‖
          ≤ (4 / (D.S.N : ℝ) ^ 2) * (4 * (10 : ℝ) ^ 9) := mul_le_mul hinv_diff hxi_inv_le (norm_nonneg _) (by positivity)
        _ = 16 * (10 : ℝ) ^ 9 / (D.S.N : ℝ) ^ 2 := by ring
        _ ≤ ((10 : ℝ)⁻¹ ^ 4 / 2 * (10 : ℝ) ^ 99) / (D.S.N : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ ((10 : ℝ)⁻¹ ^ 4 / 2 * (D.S.N : ℝ)) / (D.S.N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_big (by positivity)) (by positivity)
        _ = (10 : ℝ)⁻¹ ^ 4 / (2 * (D.S.N : ℝ)) := by field_simp [hN_pos.ne']
    linarith only [hre_le, hprod_le]
  have h2re : 2 * ((σ'₀ * D.S.x i)⁻¹).re ≤ (3 / 2 + (10 : ℝ)⁻¹ ^ 4) / (D.S.N : ℝ) := by
    have h1 : 2 * ((D.S.x i)⁻¹.re / (D.S.N : ℝ)) ≤ (3 / 2 : ℝ) / (D.S.N : ℝ) := by
      have hm := div_le_div_of_nonneg_right hre_xi.le hN_pos.le
      have hrew : 2 * ((3 / 4 : ℝ) / (D.S.N : ℝ)) = (3 / 2 : ℝ) / (D.S.N : ℝ) := by ring
      linarith only [hm, hrew]
    have h2 : 2 * ((10 : ℝ)⁻¹ ^ 4 / (2 * (D.S.N : ℝ))) = (10 : ℝ)⁻¹ ^ 4 / (D.S.N : ℝ) := by ring
    linarith only [herr_re, h1, h2, show (3 / 2 : ℝ) / (D.S.N : ℝ) + (10 : ℝ)⁻¹ ^ 4 / (D.S.N : ℝ) =
      (3 / 2 + (10 : ℝ)⁻¹ ^ 4) / (D.S.N : ℝ) by ring]
  have hrew : -2 * R * (Real.pi * R * (-(σ'₀ * D.S.x i)⁻¹).re) = Real.pi * R ^ 2 * (2 * ((σ'₀ * D.S.x i)⁻¹).re) := by
    rw [Complex.neg_re]; ring
  rw [hrew]
  have hm := mul_le_mul_of_nonneg_left h2re (by positivity : (0 : ℝ) ≤ Real.pi * R ^ 2)
  have hrew2 : Real.pi * R ^ 2 * ((3 / 2 + (10 : ℝ)⁻¹ ^ 4) / (D.S.N : ℝ)) =
      Real.pi * R ^ 2 / (D.S.N : ℝ) * (3 / 2 + (10 : ℝ)⁻¹ ^ 4) := by ring
  linarith only [hm, hrew2]

end DualSmale.Sec6
end section
