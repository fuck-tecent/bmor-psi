import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightFrac1
import Conjectures.Tfc.UniversalUniqueness.NightFrac2
import Conjectures.Tfc.UniversalUniqueness.NightFrac3

-- TF006 quadratic fractional case with the common Newton and mass definitions.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary OriginalPositiveInverse

theorem compactDensity_potential_power_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha gamma R L K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hg1 : gamma < 1) (hga : gamma < alpha)
    (hR : 0 < R) (hL : 0 ≤ L) (hK : 0 ≤ K) {rho : Profile N}
    (hbound : ∀ z, ‖rho z‖ ≤ K) (hzero : ∀ z, R ≤ ‖z‖ → rho z = 0)
    (hrow : ∀ x, Integrable (fun z => rieszKernel N alpha (x - z) * rho z) (lebesgue N))
    {x y : Space N} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    ‖(∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N) -
      (∫ z, rieszKernel N alpha (y - z) * rho z ∂lebesgue N)‖ ≤
      (K * traceBoundedIncrementCoefficient N alpha gamma (L + R) *
        traceWeightedIncrementCoefficient N gamma 0) * ‖x - y‖ ^ gamma := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hgN : gamma < (N : ℝ) := hga.trans haN
  have hLR : 0 < L + R := add_pos_of_nonneg_of_pos hL hR
  let C : ℝ := traceBoundedIncrementCoefficient N alpha gamma (L + R)
  have hC : 0 ≤ C := (traceBoundedIncrementCoefficient_pos ha haN hg hgN hLR).le
  have hW := (weightedRieszKernelIncrement_finite_bound hN hg hgN
    (show (0 : ℝ) ≤ 0 from le_rfl) (by simpa only [add_zero] using hg1)).2 (x - y)
  have hI : Integrable (fun v : Space N => ‖rieszKernelIncrement N gamma (x - y) v‖)
      (lebesgue N) := by
    have hfun : weightedRieszKernelIncrement N gamma 0 (x - y) =
        (fun v : Space N => ‖rieszKernelIncrement N gamma (x - y) v‖) := by
      funext v
      simp only [weightedRieszKernelIncrement, Real.rpow_zero, mul_one]
    have hI0 := hW.1
    rw [hfun] at hI0
    exact hI0
  have hB : Integrable (fun z : Space N =>
      (K * C) * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖) (lebesgue N) :=
    (hI.comp_sub_left y).const_mul (K * C)
  have hneqx := ae_sub_ne_zero N hN x
  have hneqy := ae_sub_ne_zero N hN y
  have hnorm : ∀ᵐ z ∂lebesgue N,
      ‖(rieszKernel N alpha (x - z) - rieszKernel N alpha (y - z)) * rho z‖ ≤
        (K * C) * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ := by
    filter_upwards [hneqx, hneqy] with z hzx hzy
    by_cases hz : rho z = 0
    · rw [hz, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hK hC) (norm_nonneg _)
    · have hzR : ‖z‖ < R := lt_of_not_ge fun hn => hz (hzero z hn)
      have hxR : ‖x - z‖ ≤ L + R := (norm_sub_le x z).trans (by linarith)
      have hyR : ‖y - z‖ ≤ L + R := (norm_sub_le y z).trans (by linarith)
      have he : (y - z) + (x - y) = x - z := by abel
      have hd := rieszKernelIncrement_bounded_by_lower_exponent (h := x - y) (z := y - z) ha haN hg hga hLR hzy
        (by rwa [he]) hyR (by rwa [he])
      have hn : ‖rieszKernel N alpha (x - z) - rieszKernel N alpha (y - z)‖ ≤
          C * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ := by
        simpa only [rieszKernelIncrement, he, C] using hd
      rw [norm_mul]
      calc
        _ ≤ (C * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖) * ‖rho z‖ :=
          mul_le_mul_of_nonneg_right hn (norm_nonneg _)
        _ ≤ (C * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖) * K :=
          mul_le_mul_of_nonneg_left (hbound z) (mul_nonneg hC (norm_nonneg _))
        _ = _ := by ring
  have heq : (∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N) -
      (∫ z, rieszKernel N alpha (y - z) * rho z ∂lebesgue N) =
      ∫ z, (rieszKernel N alpha (x - z) - rieszKernel N alpha (y - z)) * rho z ∂lebesgue N := by
    rw [← integral_sub (hrow x) (hrow y)]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)
  rw [heq]
  have hlow : (∫ v, ‖rieszKernelIncrement N gamma (x - y) v‖ ∂lebesgue N) ≤
      traceWeightedIncrementCoefficient N gamma 0 * ‖x - y‖ ^ gamma := by
    simpa only [weightedRieszKernelIncrement, Real.rpow_zero, mul_one, add_zero] using hW.2
  calc
    _ ≤ ∫ z, (K * C) * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ ∂lebesgue N :=
      norm_integral_le_of_norm_le hB hnorm
    _ = (K * C) * (∫ v, ‖rieszKernelIncrement N gamma (x - y) v‖ ∂lebesgue N) := by
      have hr : (∫ z : Space N, ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ ∂lebesgue N) =
          ∫ v : Space N, ‖rieszKernelIncrement N gamma (x - y) v‖ ∂lebesgue N :=
        MeasureTheory.integral_sub_left_eq_self
          (fun v : Space N => ‖rieszKernelIncrement N gamma (x - y) v‖) (lebesgue N) y
      rw [integral_const_mul]
      exact congrArg (fun t : ℝ => (K * C) * t) hr
    _ ≤ (K * C) * (traceWeightedIncrementCoefficient N gamma 0 * ‖x - y‖ ^ gamma) :=
      mul_le_mul_of_nonneg_left hlow (mul_nonneg hK hC)
    _ = _ := by dsimp only [C]; ring

theorem ground_potential_halfPower_on_ball {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space params.N, ‖x‖ ≤ L → ‖y‖ ≤ L →
      ‖potential params u x - potential params u y‖ ≤ C * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hR : 0 < w.supportRadius := (ground_support_p_eq_two w hu hp.p_eq_two).1
  have hgN : (1 / 2 : ℝ) < (params.N : ℝ) := by linarith [hp.isAdmissible.alpha_lt_N]
  let C : ℝ := K * traceBoundedIncrementCoefficient params.N params.alpha (1 / 2) (L + w.supportRadius) *
    traceWeightedIncrementCoefficient params.N (1 / 2) 0
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hK
    (traceBoundedIncrementCoefficient_pos hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
      (by norm_num : (0 : ℝ) < 1 / 2) hgN (by linarith)).le)
    (weightedRieszKernelIncrement_finite_bound hp.1 (by norm_num : (0 : ℝ) < 1 / 2) hgN
      (show (0 : ℝ) ≤ 0 from le_rfl) (by norm_num : (1 / 2 : ℝ) + 0 < 1)).1.le
  refine ⟨C, hC, fun x y hx hy => ?_⟩
  rw [ground_potential_eq_plasmaDensity_convolution w hu hp.p_eq_two x,
    ground_potential_eq_plasmaDensity_convolution w hu hp.p_eq_two y]
  exact compactDensity_potential_power_bound hp.1 hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by linarith)
    hR hL hK hbound (fun z hz => plasmaDensity_zero_exterior w hz)
    (ground_potential_row_plasmaDensity w hu hp.p_eq_two) hx hy

theorem ground_plasmaDensity_halfPower_modulus {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) :
    HasUniformPowerModulus (plasmaDensity (params := params) w) (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  obtain ⟨L, hL, hnonlin⟩ := ground_plasmaDensity_modulus_bound hp w hu
  have hR : 0 < w.supportRadius := (ground_support_p_eq_two w hu hp.p_eq_two).1
  obtain ⟨C, hC, hpotential⟩ := ground_potential_halfPower_on_ball hp w hu ha1
    (L := w.supportRadius + 1) (by linarith)
  refine ⟨L * C + 2 * K, by positivity, fun x y => ?_⟩
  by_cases hlarge : 1 ≤ ‖x - y‖
  · calc
      _ ≤ 2 * K := (norm_sub_le _ _).trans (by linarith [hbound x, hbound y])
      _ ≤ (2 * K) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow hlarge (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by linarith : 0 ≤ 2 * K)
      _ ≤ (L * C + 2 * K) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hsmall : ‖x - y‖ < 1 := lt_of_not_ge hlarge
    by_cases hboth : w.supportRadius ≤ ‖x‖ ∧ w.supportRadius ≤ ‖y‖
    · rw [plasmaDensity_zero_exterior w hboth.1, plasmaDensity_zero_exterior w hboth.2,
        sub_self, norm_zero]
      positivity
    · have hballs : ‖x‖ ≤ w.supportRadius + 1 ∧ ‖y‖ ≤ w.supportRadius + 1 := by
        by_cases hxR : w.supportRadius ≤ ‖x‖
        · have hyR : ‖y‖ < w.supportRadius := lt_of_not_ge fun hyR => hboth ⟨hxR, hyR⟩
          have hxnorm := norm_add_le (x - y) y
          rw [sub_add_cancel] at hxnorm
          constructor <;> linarith
        · have hxR' : ‖x‖ < w.supportRadius := lt_of_not_ge hxR
          have hynorm := norm_add_le (y - x) x
          rw [sub_add_cancel, norm_sub_rev] at hynorm
          constructor <;> linarith
      calc
        _ ≤ L * ‖potential params u x - potential params u y‖ := hnonlin x y
        _ ≤ L * (C * ‖x - y‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpotential x y hballs.1 hballs.2) hL.le
        _ = (L * C) * ‖x - y‖ ^ (1 / 2 : ℝ) := by ring
        _ ≤ (L * C + 2 * K) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem traceGradient_cancelled_integrable_of_modulus {N : ℕ} (hN : 1 ≤ N)
    {alpha beta : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1)
    (hthreshold : 1 - alpha < beta) (hb1 : beta < 1) {rho : Profile N}
    (hc : Continuous rho) {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ x, ‖rho x‖ ≤ K)
    (hmodulus : HasUniformPowerModulus rho beta) (x : Space N) :
    Integrable (fun z : Space N => (rho (x - z) - rho x) • rieszTraceGradient N alpha z)
      (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  obtain ⟨H, hH, hmod⟩ := hmodulus
  let F : Space N → (Space N →L[ℝ] ℝ) :=
    fun z => (rho (x - z) - rho x) • rieszTraceGradient N alpha z
  let C : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha)
  have hC : 0 ≤ C := mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hmeas : AEStronglyMeasurable F (lebesgue N) := by
    exact (((hc.comp (continuous_const.sub continuous_id)).measurable.sub measurable_const).smul
      (rieszTraceGradient_measurable N alpha)).aestronglyMeasurable
  have hnearbound : ∀ z : Space N, ‖F z‖ ≤
      (C * H) * ‖z‖ ^ (alpha - (N : ℝ) - 1 + beta) := by
    intro z
    by_cases hz : z = 0
    · subst z
      simp only [F, sub_zero, sub_self, zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hC hH) (Real.rpow_nonneg (show (0 : ℝ) ≤ 0 from le_rfl) _)
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hm := hmod (x - z) x
      rw [show (x - z) - x = -z by abel, norm_neg] at hm
      change ‖(rho (x - z) - rho x) • rieszTraceGradient N alpha z‖ ≤ _
      rw [norm_smul, rieszTraceGradient_norm ha haN]
      calc
        _ ≤ (H * ‖z‖ ^ beta) * (C * ‖z‖ ^ (alpha - (N : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hm (mul_nonneg hC (Real.rpow_nonneg hn.le _))
        _ = (C * H) * (‖z‖ ^ (alpha - (N : ℝ) - 1) * ‖z‖ ^ beta) := by ring
        _ = _ := by rw [← Real.rpow_add hn]
  have hnear : IntegrableOn F (Metric.ball (0 : Space N) 2) (lebesgue N) := by
    have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
    have hsing : (N : ℝ) + 1 - alpha - beta < (Module.finrank ℝ (Space N) : ℝ) := by
      simp only [finrank_euclideanSpace_fin]
      linarith
    apply integrableOn_ball_of_norm_le_rpow hdim hsing (C := C * H) ?_ hmeas
    exact Eventually.of_forall fun z => by
      rw [show -((N : ℝ) + 1 - alpha - beta) = alpha - (N : ℝ) - 1 + beta by ring]
      exact hnearbound z
  have hfarbound : ∀ z : Space N, ‖F z‖ ≤ (2 * K * C) * ‖z‖ ^ (alpha - (N : ℝ) - 1) := by
    intro z
    have hd : ‖rho (x - z) - rho x‖ ≤ 2 * K :=
      (norm_sub_le _ _).trans (by linarith [hbound (x - z), hbound x])
    change ‖(rho (x - z) - rho x) • rieszTraceGradient N alpha z‖ ≤ _
    rw [norm_smul, rieszTraceGradient_norm ha haN]
    calc
      _ ≤ (2 * K) * (C * ‖z‖ ^ (alpha - (N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hd (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  have hfar : IntegrableOn F (Metric.closedBall (0 : Space N) 1)ᶜ (lebesgue N) := by
    have hP := norm_rpow_spatial_tail_integrable hN (by norm_num : (0 : ℝ) < 1)
      (by linarith : (N : ℝ) + (alpha - (N : ℝ) - 1) < 0)
    apply (hP.const_mul (2 * K * C)).mono' hmeas.restrict
    exact Eventually.of_forall hfarbound
  have hcover : Metric.ball (0 : Space N) 2 ∪ (Metric.closedBall (0 : Space N) 1)ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · exact Or.inl (mem_ball_zero_iff.mpr (by linarith))
    · exact Or.inr (by simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hz)
  have hI := integrableOn_union.mpr ⟨hnear, hfar⟩
  rw [hcover, integrableOn_univ] at hI
  exact hI

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

def traceGradientMajorant (N : ℕ) (alpha beta H K : ℝ) (z : Space N) : ℝ :=
  ‖rieszTraceGradient N alpha z‖ * min (H * ‖z‖ ^ beta) (2 * K)

def traceGradientLimitError (N : ℕ) (alpha beta H K y : ℝ) (z : Space N) : ℝ :=
  ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ *
    min (H * ‖z‖ ^ beta) (2 * K)

private theorem traceGradient_cutoff_nonneg {N : ℕ} {beta H K : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (z : Space N) :
    0 ≤ min (H * ‖z‖ ^ beta) (2 * K) :=
  le_min (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)

theorem traceGradientMajorant_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha beta H K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (ha1 : alpha < 1) (hb : 1 - alpha < beta) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    Integrable (traceGradientMajorant N alpha beta H K) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let C : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha)
  have hC : 0 ≤ C := mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hmeas : AEStronglyMeasurable (traceGradientMajorant N alpha beta H K)
      (lebesgue N) := by
    have hcut : Measurable (fun z : Space N => min (H * ‖z‖ ^ beta) (2 * K)) :=
      (measurable_const.mul (measurable_norm.pow measurable_const)).min measurable_const
    exact ((rieszTraceGradient_measurable N alpha).norm.mul hcut).aestronglyMeasurable
  have hnonneg (z : Space N) : 0 ≤ traceGradientMajorant N alpha beta H K z :=
    mul_nonneg (norm_nonneg _) (traceGradient_cutoff_nonneg hH hK z)
  have hnearbound (z : Space N) : ‖traceGradientMajorant N alpha beta H K z‖ ≤
      (C * H) * ‖z‖ ^ (alpha - (N : ℝ) - 1 + beta) := by
    rw [Real.norm_of_nonneg (hnonneg z)]
    by_cases hz : z = 0
    · subst z
      have hg : rieszTraceGradient N alpha (0 : Space N) = 0 := by
        simp [rieszTraceGradient, TfcTf000.NewtonHarmonic.normPowerGradient]
      simp only [traceGradientMajorant, hg, norm_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hC hH) (Real.rpow_nonneg (show (0 : ℝ) ≤ 0 from le_rfl) _)
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      unfold traceGradientMajorant
      rw [rieszTraceGradient_norm ha haN]
      calc
        _ ≤ (C * ‖z‖ ^ (alpha - (N : ℝ) - 1)) * (H * ‖z‖ ^ beta) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hC (Real.rpow_nonneg hn.le _))
        _ = (C * H) * (‖z‖ ^ (alpha - (N : ℝ) - 1) * ‖z‖ ^ beta) := by ring
        _ = _ := by rw [← Real.rpow_add hn]
  have hnear : IntegrableOn (traceGradientMajorant N alpha beta H K)
      (Metric.ball (0 : Space N) 2) (lebesgue N) := by
    have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
    have hsing : (N : ℝ) + 1 - alpha - beta < (Module.finrank ℝ (Space N) : ℝ) := by
      simp only [finrank_euclideanSpace_fin]
      linarith
    apply integrableOn_ball_of_norm_le_rpow hdim hsing (C := C * H) ?_ hmeas
    exact Eventually.of_forall fun z => by
      rw [show -((N : ℝ) + 1 - alpha - beta) = alpha - (N : ℝ) - 1 + beta by ring]
      exact hnearbound z
  have hfarbound (z : Space N) : ‖traceGradientMajorant N alpha beta H K z‖ ≤
      (2 * K * C) * ‖z‖ ^ (alpha - (N : ℝ) - 1) := by
    rw [Real.norm_of_nonneg (hnonneg z)]
    unfold traceGradientMajorant
    rw [rieszTraceGradient_norm ha haN]
    calc
      _ ≤ (C * ‖z‖ ^ (alpha - (N : ℝ) - 1)) * (2 * K) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  have hfar : IntegrableOn (traceGradientMajorant N alpha beta H K)
      (Metric.closedBall (0 : Space N) 1)ᶜ (lebesgue N) := by
    have hP := norm_rpow_spatial_tail_integrable hN (by norm_num : (0 : ℝ) < 1)
      (by linarith : (N : ℝ) + (alpha - (N : ℝ) - 1) < 0)
    apply (hP.const_mul (2 * K * C)).mono' hmeas.restrict
    exact Eventually.of_forall hfarbound
  have hcover : Metric.ball (0 : Space N) 2 ∪ (Metric.closedBall (0 : Space N) 1)ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · exact Or.inl (mem_ball_zero_iff.mpr (by linarith))
    · exact Or.inr (by simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hz)
  have hI := integrableOn_union.mpr ⟨hnear, hfar⟩
  rw [hcover, integrableOn_univ] at hI
  exact hI

theorem traceGradientLimitError_bound {N : ℕ} {alpha beta H K y : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hy : 0 < y) (z : Space N) :
    0 ≤ traceGradientLimitError N alpha beta H K y z ∧
    ‖traceGradientLimitError N alpha beta H K y z‖ ≤
      2 * traceGradientMajorant N alpha beta H K z := by
  have hcut := traceGradient_cutoff_nonneg (beta := beta) hH hK z
  have hg : ‖extendedRieszSpatialGradient N alpha z y‖ ≤ ‖rieszTraceGradient N alpha z‖ := by
    by_cases hz : z = 0
    · subst z
      simp [extendedRieszSpatialGradient, rieszTraceGradient, TfcTf000.NewtonHarmonic.normPowerGradient]
    · exact extendedRieszSpatialGradient_norm_le_trace ha haN hz hy
  have he : ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
      2 * ‖rieszTraceGradient N alpha z‖ :=
    (norm_sub_le _ _).trans (by linarith)
  have hE : 0 ≤ traceGradientLimitError N alpha beta H K y z := mul_nonneg (norm_nonneg _) hcut
  refine ⟨hE, ?_⟩
  rw [Real.norm_of_nonneg hE]
  change ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ *
    min (H * ‖z‖ ^ beta) (2 * K) ≤ 2 *
      (‖rieszTraceGradient N alpha z‖ * min (H * ‖z‖ ^ beta) (2 * K))
  calc
    _ ≤ (2 * ‖rieszTraceGradient N alpha z‖) * min (H * ‖z‖ ^ beta) (2 * K) :=
      mul_le_mul_of_nonneg_right he hcut
    _ = _ := by ring

theorem traceGradientLimitError_measurable (N : ℕ) (alpha beta H K : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Measurable (traceGradientLimitError N alpha beta H K y) := by
  have hcut : Measurable (fun z : Space N => min (H * ‖z‖ ^ beta) (2 * K)) :=
    (measurable_const.mul (measurable_norm.pow measurable_const)).min measurable_const
  exact (((extendedRieszSpatialGradient_continuous N alpha hy).measurable.sub
    (rieszTraceGradient_measurable N alpha)).norm.mul hcut)

theorem traceGradientLimitError_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha beta H K y : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (ha1 : alpha < 1) (hb : 1 - alpha < beta) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hy : 0 < y) :
    Integrable (traceGradientLimitError N alpha beta H K y) (lebesgue N) := by
  apply ((traceGradientMajorant_integrable hN ha haN ha1 hb hH hK).const_mul 2).mono'
    (traceGradientLimitError_measurable N alpha beta H K hy).aestronglyMeasurable
  exact Eventually.of_forall fun z => (traceGradientLimitError_bound ha haN hH hK hy z).2

theorem traceGradientLimitError_integral_tendsto_zero {N : ℕ} (hN : 1 ≤ N)
    {alpha beta H K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (ha1 : alpha < 1) (hb : 1 - alpha < beta) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    Tendsto (fun y : ℝ => ∫ z, traceGradientLimitError N alpha beta H K y z ∂lebesgue N)
      (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hm : ∀ᶠ y : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (traceGradientLimitError N alpha beta H K y) (lebesgue N) :=
    hpos.mono fun y hy => (traceGradientLimitError_measurable N alpha beta H K hy).aestronglyMeasurable
  have hbnd : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ z ∂lebesgue N,
      ‖traceGradientLimitError N alpha beta H K y z‖ ≤ 2 * traceGradientMajorant N alpha beta H K z :=
    hpos.mono fun y hy => Eventually.of_forall fun z => (traceGradientLimitError_bound ha haN hH hK hy z).2
  have hlim : ∀ᵐ z ∂lebesgue N,
      Tendsto (fun y : ℝ => traceGradientLimitError N alpha beta H K y z) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    exact Eventually.of_forall fun z => by
      by_cases hz : z = 0
      · subst z
        simp only [traceGradientLimitError, extendedRieszSpatialGradient, rieszTraceGradient,
          TfcTf000.NewtonHarmonic.normPowerGradient, map_zero, smul_zero, sub_self, norm_zero, zero_mul]
        exact tendsto_const_nhds
      · have hconst : Tendsto (fun _ : ℝ => rieszTraceGradient N alpha z)
            (𝓝[>] 0) (𝓝 (rieszTraceGradient N alpha z)) := tendsto_const_nhds
        have hdiff : Tendsto (fun y : ℝ =>
            extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z)
            (𝓝[>] 0) (𝓝 (rieszTraceGradient N alpha z - rieszTraceGradient N alpha z)) :=
          (extendedRieszSpatialGradient_tendsto_trace N alpha hz).sub hconst
        have ht := hdiff.norm.mul
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => min (H * ‖z‖ ^ beta) (2 * K))
            (𝓝[>] 0) (𝓝 (min (H * ‖z‖ ^ beta) (2 * K))))
        simpa only [traceGradientLimitError, sub_self, norm_zero, zero_mul] using ht
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun z : Space N => 2 * traceGradientMajorant N alpha beta H K z) hm hbnd
    ((traceGradientMajorant_integrable hN ha haN ha1 hb hH hK).const_mul 2) hlim
  simpa only [integral_zero] using ht

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem extendedRieszSpatialGradient_integrable_and_integral_zero {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun z : Space N => extendedRieszSpatialGradient N alpha z y) (lebesgue N) ∧
      (∫ z, extendedRieszSpatialGradient N alpha z y ∂lebesgue N) = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let G : Space N → (Space N →L[ℝ] ℝ) := fun z => extendedRieszSpatialGradient N alpha z y
  let C : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha)
  have hC : 0 ≤ C := mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hm : AEStronglyMeasurable G (lebesgue N) :=
    (extendedRieszSpatialGradient_continuous N alpha hy).measurable.aestronglyMeasurable
  have hbound (z : Space N) : ‖G z‖ ≤ C * ‖z‖ ^ (alpha - (N : ℝ) - 1) := by
    have hd : ‖G z‖ ≤ ‖rieszTraceGradient N alpha z‖ := by
      by_cases hz : z = 0
      · subst z
        simp [G, extendedRieszSpatialGradient, rieszTraceGradient, TfcTf000.NewtonHarmonic.normPowerGradient]
      · exact extendedRieszSpatialGradient_norm_le_trace ha haN hz hy
    exact hd.trans_eq (rieszTraceGradient_norm ha haN z)
  have hnear : IntegrableOn G (Metric.ball (0 : Space N) 2) (lebesgue N) :=
    (extendedRieszSpatialGradient_finite_ball_cancellation N alpha hy 2).1
  have hfar : IntegrableOn G (Metric.closedBall (0 : Space N) 1)ᶜ (lebesgue N) := by
    have hP := norm_rpow_spatial_tail_integrable hN (by norm_num : (0 : ℝ) < 1)
      (by linarith : (N : ℝ) + (alpha - (N : ℝ) - 1) < 0)
    apply (hP.const_mul C).mono' hm.restrict
    exact Eventually.of_forall hbound
  have hcover : Metric.ball (0 : Space N) 2 ∪ (Metric.closedBall (0 : Space N) 1)ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · exact Or.inl (mem_ball_zero_iff.mpr (by linarith))
    · exact Or.inr (by simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hz)
  have hI := integrableOn_union.mpr ⟨hnear, hfar⟩
  rw [hcover, integrableOn_univ] at hI
  refine ⟨hI, ?_⟩
  have he : (∫ z, G z ∂lebesgue N) = -(∫ z, G z ∂lebesgue N) := by
    calc
      _ = ∫ z, G (0 - z) ∂lebesgue N := (integral_sub_left_eq_self G (lebesgue N) 0).symm
      _ = ∫ z, -G z ∂lebesgue N := integral_congr_ae (Eventually.of_forall fun z => by
        simp only [G, zero_sub, extendedRieszSpatialGradient_neg])
      _ = _ := integral_neg G
  ext v
  have hv := congrArg (fun L : Space N →L[ℝ] ℝ => L v) he
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply] at hv ⊢
  linarith

theorem rieszExtension_cancelled_hasFDerivAt {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1)
    {rho : Profile N} (hrho : Integrable rho (lebesgue N)) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun z : Space N =>
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y) (lebesgue N) ∧
    HasFDerivAt (fun w : Space N => rieszExtension alpha rho w y)
      (∫ z, (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hG := extendedRieszSpatialGradient_integrable_and_integral_zero hN ha haN ha1 hy
  have hraw := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hf : Integrable (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
      (lebesgue N) := by
    apply (hraw.comp_sub_left x).congr
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [show x - (x - z) = z by abel]
  have hconst : Integrable (fun z : Space N => rho x • extendedRieszSpatialGradient N alpha z y)
      (lebesgue N) := MeasureTheory.Integrable.fun_smul (rho x) hG.1
  have hcancel : Integrable (fun z : Space N =>
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y) (lebesgue N) := by
    apply (hf.sub hconst).congr
    exact Eventually.of_forall fun z => by
      dsimp only [Pi.sub_apply]
      exact (sub_smul (rho (x - z)) (rho x) (extendedRieszSpatialGradient N alpha z y)).symm
  have htransform : (∫ z, rho z • extendedRieszSpatialGradient N alpha (x - z) y ∂lebesgue N) =
      ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    calc
      _ = ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha (x - (x - z)) y ∂lebesgue N :=
        (integral_sub_left_eq_self
          (fun z : Space N => rho z • extendedRieszSpatialGradient N alpha (x - z) y)
          (lebesgue N) x).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        rw [show x - (x - z) = z by abel])
  have he : (∫ z, (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) =
      ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    calc
      _ = ∫ z, (rho (x - z) • extendedRieszSpatialGradient N alpha z y -
          rho x • extendedRieszSpatialGradient N alpha z y) ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall fun z => sub_smul _ _ _)
      _ = (∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z, rho x • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := integral_sub hf hconst
      _ = _ := by rw [integral_smul, hG.2, smul_zero, sub_zero]
  exact ⟨hcancel, (rieszExtension_hasFDerivAt_spatial ha haN hrho x hy).congr_fderiv
    (htransform.trans he.symm)⟩

theorem ground_rieszExtension_cancelled_hasFDerivAt {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) (x : Space params.N)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun z : Space params.N =>
      (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x) •
        extendedRieszSpatialGradient params.N params.alpha z y) (lebesgue params.N) ∧
    HasFDerivAt (fun v : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) v y)
      (∫ z, (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x) •
        extendedRieszSpatialGradient params.N params.alpha z y ∂lebesgue params.N) x :=
  rieszExtension_cancelled_hasFDerivAt hp.1 hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N ha1
    (plasmaDensity_integrable w hu hp.p_eq_two) x hy

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def cancelledTraceGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  ∫ z, (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N

def cancelledHeightGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (y : ℝ) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  ∫ z, (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N

private theorem cancelledGradient_error_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha beta H K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (ha1 : alpha < 1) (hb : 1 - alpha < beta) (hb1 : beta < 1)
    {rho : Profile N} (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hbound : ∀ x, ‖rho x‖ ≤ K)
    (hmod : ∀ a b, ‖rho a - rho b‖ ≤ H * ‖a - b‖ ^ beta)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖cancelledHeightGradient N alpha rho y x - cancelledTraceGradient N alpha rho x‖ ≤
      ∫ z, traceGradientLimitError N alpha beta H K y z ∂lebesgue N := by
  have ht : Integrable (fun z : Space N => (rho (x - z) - rho x) • rieszTraceGradient N alpha z)
      (lebesgue N) :=
    traceGradient_cancelled_integrable_of_modulus hN ha haN ha1 hb hb1 hc hK hbound ⟨H, hH, hmod⟩ x
  have hh := (rieszExtension_cancelled_hasFDerivAt hN ha haN ha1 hrho x hy).1
  unfold cancelledHeightGradient cancelledTraceGradient
  rw [← integral_sub hh ht]
  apply norm_integral_le_of_norm_le (traceGradientLimitError_integrable hN ha haN ha1 hb hH hK hy)
  exact Eventually.of_forall fun z => by
    have hm := hmod (x - z) x
    rw [show (x - z) - x = -z by abel, norm_neg] at hm
    have hk : ‖rho (x - z) - rho x‖ ≤ 2 * K :=
      (norm_sub_le _ _).trans (by linarith [hbound (x - z), hbound x])
    have hd : ‖rho (x - z) - rho x‖ ≤ min (H * ‖z‖ ^ beta) (2 * K) := le_min hm hk
    have hs : (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y -
        (rho (x - z) - rho x) • rieszTraceGradient N alpha z =
        (rho (x - z) - rho x) •
          (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) := by
      ext v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
      ring
    rw [hs, norm_smul]
    change ‖rho (x - z) - rho x‖ *
      ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
        ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ *
          min (H * ‖z‖ ^ beta) (2 * K)
    exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem cancelledHeightGradient_tendstoUniformly {N : ℕ} (hN : 1 ≤ N)
    {alpha beta K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1)
    (hb : 1 - alpha < beta) (hb1 : beta < 1) {rho : Profile N}
    (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hK : 0 ≤ K) (hbound : ∀ x, ‖rho x‖ ≤ K) (hmod : HasUniformPowerModulus rho beta) :
    TendstoUniformly (cancelledHeightGradient N alpha rho) (cancelledTraceGradient N alpha rho)
      (𝓝[>] 0) := by
  obtain ⟨H, hH, hm⟩ := hmod
  have hE := traceGradientLimitError_integral_tendsto_zero hN ha haN ha1 hb hH hK
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  rw [Metric.tendstoUniformly_iff]
  intro epsilon hepsilon
  have hs : ∀ᶠ y : ℝ in 𝓝[>] 0,
      (∫ z, traceGradientLimitError N alpha beta H K y z ∂lebesgue N) < epsilon :=
    hE.eventually (gt_mem_nhds hepsilon)
  filter_upwards [hpos, hs] with y hy hsmall
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact (cancelledGradient_error_bound hN ha haN ha1 hb hb1 hc hrho hH hK hbound hm x hy).trans_lt hsmall

private theorem ground_cancelledGradient_tendstoUniformly {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) :
    TendstoUniformly (cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w))
      (cancelledTraceGradient params.N params.alpha (plasmaDensity (params := params) w)) (𝓝[>] 0) := by
  obtain ⟨beta, hb, hb1, hmod⟩ := ground_plasmaDensity_holder_above_threshold hp w hu ha1
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  exact cancelledHeightGradient_tendstoUniformly hp.1 hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N ha1 hb hb1 (plasmaDensity_continuous w hu hp.p_eq_two)
    (plasmaDensity_integrable w hu hp.p_eq_two) hK hbound hmod

theorem ground_potential_hasFDerivAt_singular {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) (x : Space params.N) :
    HasFDerivAt (potential params u)
      (cancelledTraceGradient params.N params.alpha (plasmaDensity (params := params) w) x) x := by
  have hU := ground_cancelledGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hD : ∀ᶠ p : ℝ × Space params.N in (𝓝[>] 0) ×ˢ 𝓝 x,
      HasFDerivAt (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v p.1)
        (cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w) p.1 p.2) p.2 := by
    have htrue : ∀ᶠ v : Space params.N in 𝓝 x, True := Eventually.of_forall fun _ => True.intro
    exact (hpos.prod_mk htrue).mono fun p hp' =>
      (ground_rieszExtension_cancelled_hasFDerivAt hp w hu ha1 p.2 hp'.1).2
  have htrace : ∀ᶠ v : Space params.N in 𝓝 x,
      Tendsto (fun y : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) v y)
        (𝓝[>] 0) (𝓝 (potential params u v)) :=
    Eventually.of_forall fun v => ground_rieszExtension_tendsto_potential w hu hp.p_eq_two v
  exact hasFDerivAt_of_tendstoUniformlyOnFilter
    (hU.tendstoUniformlyOnFilter.mono_right le_top) hD htrace

theorem ground_potential_contDiff_one_singular {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) :
    ContDiff ℝ 1 (potential params u) := by
  have hU := ground_cancelledGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hc : ∀ᶠ y : ℝ in 𝓝[>] 0,
      Continuous (cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y) := by
    refine hpos.mono fun y hy => ?_
    have he : (fderiv ℝ (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v y)) =
        cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y := by
      funext v
      exact (ground_rieszExtension_cancelled_hasFDerivAt hp w hu ha1 v hy).2.fderiv
    rw [← he]
    exact continuous_iff_continuousAt.mpr fun v =>
      (rieszExtension_fderiv_hasFDerivAt_spatial hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) v hy).continuousAt
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, hU.continuous hc.frequently, ?_⟩
  intro x
  exact ground_potential_hasFDerivAt_singular hp w hu ha1 x

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem ground_localizedGradient_tendstoUniformly {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) :
    TendstoUniformly (localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w))
      (localizedTraceGradient params.N params.alpha (plasmaDensity (params := params) w)) (𝓝[>] 0) := by
  exact localizedHeightGradient_tendstoUniformly hp.1 hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith : 1 - params.alpha < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    (plasmaDensity_continuous w hu hp.p_eq_two) (plasmaDensity_integrable w hu hp.p_eq_two)
    (ground_plasmaDensity_halfPower_modulus hp w hu ha1)

theorem ground_potential_hasFDerivAt_localized {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) (x : Space params.N) :
    HasFDerivAt (potential params u)
      (localizedTraceGradient params.N params.alpha (plasmaDensity (params := params) w) x) x := by
  have hU := ground_localizedGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hD : ∀ᶠ p : ℝ × Space params.N in (𝓝[>] 0) ×ˢ 𝓝 x,
      HasFDerivAt (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v p.1)
        (localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w) p.1 p.2) p.2 := by
    have htrue : ∀ᶠ v : Space params.N in 𝓝 x, True := Eventually.of_forall fun _ => True.intro
    exact (hpos.prod_mk htrue).mono fun p hp' =>
      (rieszExtension_localized_hasFDerivAt hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) p.2 hp'.1).2
  have htrace : ∀ᶠ v : Space params.N in 𝓝 x,
      Tendsto (fun y : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) v y)
        (𝓝[>] 0) (𝓝 (potential params u v)) :=
    Eventually.of_forall fun v => ground_rieszExtension_tendsto_potential w hu hp.p_eq_two v
  exact hasFDerivAt_of_tendstoUniformlyOnFilter
    (hU.tendstoUniformlyOnFilter.mono_right le_top) hD htrace

theorem ground_potential_contDiff_one_localized {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) :
    ContDiff ℝ 1 (potential params u) := by
  have hU := ground_localizedGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hc : ∀ᶠ y : ℝ in 𝓝[>] 0,
      Continuous (localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y) := by
    refine hpos.mono fun y hy => ?_
    have he : (fderiv ℝ (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v y)) =
        localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y := by
      funext v
      exact (rieszExtension_localized_hasFDerivAt hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) v hy).2.fderiv
    rw [← he]
    exact continuous_iff_continuousAt.mpr fun v =>
      (rieszExtension_fderiv_hasFDerivAt_spatial hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) v hy).continuousAt
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, hU.continuous hc.frequently, ?_⟩
  intro x
  exact ground_potential_hasFDerivAt_localized hp w hu ha1 x

theorem ground_potential_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : ContDiff ℝ 1 (potential params u) := by
  by_cases ha1 : params.alpha < 1
  · exact ground_potential_contDiff_one_singular hp w hu ha1
  · exact ground_potential_contDiff_one_localized hp w hu (le_of_not_gt ha1)

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def plasmaNonlinearity (kappa : ℝ) (t : ℝ) : ℝ :=
  max t 0 ^ kappa

private theorem plasmaNonlinearity_hasDerivAt_nonzero {kappa x : ℝ}
    (hk : 1 < kappa) (hx : x ≠ 0) :
    HasDerivAt (plasmaNonlinearity kappa) (kappa * max x 0 ^ (kappa - 1)) x := by
  by_cases hxp : 0 < x
  · have he : plasmaNonlinearity kappa =ᶠ[𝓝 x] (fun t : ℝ => t ^ kappa) := by
      filter_upwards [Ioi_mem_nhds hxp] with t ht
      have htpos : (0 : ℝ) < t := Set.mem_Ioi.mp ht
      simp only [plasmaNonlinearity, max_eq_left htpos.le]
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := kappa) (Or.inl hx)).congr_of_eventuallyEq he
    simpa only [max_eq_left hxp.le] using hd
  · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx
    have he : plasmaNonlinearity kappa =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hxn] with t ht
      have htneg : t < (0 : ℝ) := Set.mem_Iio.mp ht
      simp only [plasmaNonlinearity, max_eq_right htneg.le,
        Real.zero_rpow (by linarith : kappa ≠ 0)]
    have hd := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
    simpa only [max_eq_right hxn.le, Real.zero_rpow (by linarith : kappa - 1 ≠ 0),
      mul_zero] using hd

theorem plasmaNonlinearity_hasDerivAt {kappa : ℝ} (hk : 1 < kappa) (x : ℝ) :
    HasDerivAt (plasmaNonlinearity kappa) (kappa * max x 0 ^ (kappa - 1)) x := by
  have hc : Continuous (plasmaNonlinearity kappa) := by
    exact (continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ kappa))
  have hD : Continuous (fun t : ℝ => kappa * max t 0 ^ (kappa - 1)) :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ kappa - 1)))
  exact hasDerivAt_of_hasDerivAt_of_ne' (x := 0)
    (fun t ht => plasmaNonlinearity_hasDerivAt_nonzero hk ht)
    hc.continuousAt hD.continuousAt x

theorem plasmaNonlinearity_contDiff_one {kappa : ℝ} (hk : 1 < kappa) :
    ContDiff ℝ 1 (plasmaNonlinearity kappa) := by
  have hderiv : deriv (plasmaNonlinearity kappa) =
      (fun t : ℝ => kappa * max t 0 ^ (kappa - 1)) := by
    funext t
    exact (plasmaNonlinearity_hasDerivAt hk t).deriv
  refine contDiff_one_iff_deriv.mpr ⟨fun t =>
    (plasmaNonlinearity_hasDerivAt hk t).differentiableAt, ?_⟩
  rw [hderiv]
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (by linarith : 0 ≤ kappa - 1)))

theorem ground_plasmaDensity_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : ContDiff ℝ 1 (plasmaDensity (params := params) w) := by
  have hV : ContDiff ℝ 1 (fun x : Space params.N => potential params u x - 1) :=
    (ground_potential_contDiff_one hp w hu).sub
      (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ)))
  have hc := (plasmaNonlinearity_contDiff_one hp.exponent_gt_one).comp hV
  have he : (plasmaNonlinearity (plasmaExponent params.q) ∘
      (fun x : Space params.N => potential params u x - 1)) =
      plasmaDensity (params := params) w := by
    funext x
    exact (plasmaDensity_eq_positivePart w hu hp.p_eq_two x).symm
  rw [he] at hc
  exact hc

theorem ground_plasmaDensity_fderiv_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (plasmaDensity (params := params) w) x‖ ≤ C := by
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hcompact : HasCompactSupport (fderiv ℝ (plasmaDensity (params := params) w)) :=
    (plasmaDensity_hasCompactSupport (params := params) w).fderiv ℝ
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  exact ⟨C, (norm_nonneg (fderiv ℝ (plasmaDensity (params := params) w) 0)).trans (hC 0), hC⟩

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Convolution

namespace TfcTf000.P2Fractional

open RadialBoundary

def rieszSourceGradient {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (x : Space N) : Space N →L[ℝ] ℝ :=
  ∫ z, rieszKernel N alpha (x - z) • fderiv ℝ rho z ∂lebesgue N

theorem rieszSourceGradient_row_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x : Space N) :
    Integrable (fun z => rieszKernel N alpha (x - z) • fderiv ℝ rho z) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hi := (hcompact.fderiv ℝ).convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] (Space N →L[ℝ] ℝ) →L[ℝ] (Space N →L[ℝ] ℝ))
    (rieszKernel_locallyIntegrable hN ha haN) (hc.continuous_fderiv one_ne_zero) x
  simpa only [ContinuousLinearMap.lsmul_apply] using hi.integrable_swap

theorem compactDensity_rieszPotential_hasFDerivAt_source {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x : Space N) :
    HasFDerivAt (fun v : Space N =>
      ∫ z, rieszKernel N alpha (v - z) * rho z ∂lebesgue N)
      (rieszSourceGradient alpha rho x) x := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hd := hcompact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (rieszKernel_locallyIntegrable hN ha haN) hc x
  have he : ((rieszKernel N alpha) ⋆[ContinuousLinearMap.mul ℝ ℝ, lebesgue N] rho) =
      (fun v : Space N => ∫ z, rieszKernel N alpha (v - z) * rho z ∂lebesgue N) := by
    funext v
    change (∫ z, rieszKernel N alpha z * rho (v - z) ∂lebesgue N) = _
    have h := integral_sub_left_eq_self
      (fun z : Space N => rieszKernel N alpha (v - z) * rho z) (lebesgue N) v
    simpa only [sub_sub_cancel] using h
  have hD : (((rieszKernel N alpha) ⋆[
      (ContinuousLinearMap.mul ℝ ℝ).precompR (Space N), lebesgue N] fderiv ℝ rho) x) =
      rieszSourceGradient alpha rho x := by
    calc
      _ = ∫ z, rieszKernel N alpha z • fderiv ℝ rho (x - z) ∂lebesgue N := by
        unfold convolution
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        ext v
        simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
          ContinuousLinearMap.smul_apply, smul_eq_mul]
      _ = _ := by
        have h := integral_sub_left_eq_self
          (fun z : Space N => rieszKernel N alpha (x - z) • fderiv ℝ rho z)
          (lebesgue N) x
        simpa only [sub_sub_cancel, rieszSourceGradient] using h
  rw [he, hD] at hd
  exact HasFDerivAt.of_isLittleOTVS hd.isLittleOTVS

theorem rieszSourceGradient_apply {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x v : Space N) :
    (rieszSourceGradient alpha rho x) v =
      ∫ z, rieszKernel N alpha (x - z) * (fderiv ℝ rho z) v ∂lebesgue N := by
  have hi := rieszSourceGradient_row_integrable hN ha haN hc hcompact x
  unfold rieszSourceGradient
  rw [ContinuousLinearMap.integral_apply hi v]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul])

theorem ground_potential_fderiv_eq_rieszSourceGradient {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (x : Space params.N) :
    fderiv ℝ (potential params u) x =
      rieszSourceGradient params.alpha (plasmaDensity (params := params) w) x := by
  have hd := compactDensity_rieszPotential_hasFDerivAt_source hp.1
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (ground_plasmaDensity_contDiff_one hp w hu)
    (plasmaDensity_hasCompactSupport (params := params) w) x
  have he : (fun v : Space params.N =>
      ∫ z, rieszKernel params.N params.alpha (v - z) *
        plasmaDensity (params := params) w z ∂lebesgue params.N) = potential params u := by
    funext v
    exact (ground_potential_eq_plasmaDensity_convolution w hu hp.p_eq_two v).symm
  rw [he] at hd
  exact hd.fderiv

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Convolution

namespace TfcTf000.P2Fractional

open RadialBoundary

def extensionSourceGradient {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (x : Space N) (y : ℝ) : Space N →L[ℝ] ℝ :=
  ∫ z, extendedRieszKernel N alpha (x - z) y • fderiv ℝ rho z ∂lebesgue N

def extensionDirectionalSourceHessian {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (theta x : Space N) (y : ℝ) : Space N →L[ℝ] ℝ :=
  ∫ z, (extendedRieszSpatialGradient N alpha (x - z) y) theta •
    fderiv ℝ rho z ∂lebesgue N

private theorem compactSource_gradientRow_integrable {N : ℕ} {rho k : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (hk : LocallyIntegrable k (lebesgue N)) (x : Space N) :
    Integrable (fun z => k (x - z) • fderiv ℝ rho z) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hi := (hcompact.fderiv ℝ).convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] (Space N →L[ℝ] ℝ) →L[ℝ] (Space N →L[ℝ] ℝ))
    hk (hc.continuous_fderiv one_ne_zero) x
  simpa only [ContinuousLinearMap.lsmul_apply] using hi.integrable_swap

private theorem compactSource_convolution_hasFDerivAt {N : ℕ} {rho k : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (hk : LocallyIntegrable k (lebesgue N)) (x : Space N) :
    HasFDerivAt (fun v : Space N => ∫ z, k (v - z) * rho z ∂lebesgue N)
      (∫ z, k (x - z) • fderiv ℝ rho z ∂lebesgue N) x := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hd := hcompact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hk hc x
  have he : (k ⋆[ContinuousLinearMap.mul ℝ ℝ, lebesgue N] rho) =
      (fun v : Space N => ∫ z, k (v - z) * rho z ∂lebesgue N) := by
    funext v
    rw [convolution_eq_swap]
    rfl
  have hD : ((k ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR (Space N),
      lebesgue N] fderiv ℝ rho) x) =
      ∫ z, k (x - z) • fderiv ℝ rho z ∂lebesgue N := by
    rw [convolution_eq_swap]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    ext v
    simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [he, hD] at hd
  exact HasFDerivAt.of_isLittleOTVS hd.isLittleOTVS

theorem extensionSourceGradient_row_integrable {N : ℕ} {alpha : ℝ} {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszKernel N alpha (x - z) y • fderiv ℝ rho z)
      (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hk : Continuous (fun z : Space N => extendedRieszKernel N alpha z y) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (extendedRieszKernel_hasFDerivAt_spatial N alpha z hy).continuousAt
  exact compactSource_gradientRow_integrable hc hcompact hk.locallyIntegrable x

theorem rieszExtension_hasFDerivAt_source {N : ℕ} {alpha : ℝ} {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun v : Space N => rieszExtension alpha rho v y)
      (extensionSourceGradient alpha rho x y) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hk : Continuous (fun z : Space N => extendedRieszKernel N alpha z y) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (extendedRieszKernel_hasFDerivAt_spatial N alpha z hy).continuousAt
  exact compactSource_convolution_hasFDerivAt hc hcompact hk.locallyIntegrable x

theorem extensionSourceGradient_apply {N : ℕ} {alpha : ℝ} {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (x v : Space N)
    {y : ℝ} (hy : 0 < y) :
    (extensionSourceGradient alpha rho x y) v =
      ∫ z, extendedRieszKernel N alpha (x - z) y * (fderiv ℝ rho z) v ∂lebesgue N := by
  have hi := extensionSourceGradient_row_integrable (alpha := alpha) hc hcompact x hy
  unfold extensionSourceGradient
  rw [ContinuousLinearMap.integral_apply hi v]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul])

theorem extensionDirectionalSourceHessian_row_integrable {N : ℕ} {alpha : ℝ}
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (theta x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => (extendedRieszSpatialGradient N alpha (x - z) y) theta •
      fderiv ℝ rho z) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hk : Continuous (fun z : Space N =>
      (extendedRieszSpatialGradient N alpha z y) theta) :=
    (ContinuousLinearMap.apply ℝ ℝ theta).continuous.comp
      (extendedRieszSpatialGradient_continuous N alpha hy)
  exact compactSource_gradientRow_integrable hc hcompact hk.locallyIntegrable x

theorem rieszExtension_directionalGradient_hasFDerivAt_source {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hc : ContDiff ℝ 1 rho)
    (hcompact : HasCompactSupport rho) (theta x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun v : Space N =>
      (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) v) theta)
      (extensionDirectionalSourceHessian alpha rho theta x y) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hk : Continuous (fun z : Space N =>
      (extendedRieszSpatialGradient N alpha z y) theta) :=
    (ContinuousLinearMap.apply ℝ ℝ theta).continuous.comp
      (extendedRieszSpatialGradient_continuous N alpha hy)
  have hd := compactSource_convolution_hasFDerivAt hc hcompact hk.locallyIntegrable x
  have he : (fun v : Space N => ∫ z,
      (extendedRieszSpatialGradient N alpha (v - z) y) theta * rho z ∂lebesgue N) =
      (fun v : Space N =>
        (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) v) theta) := by
    funext v
    rw [rieszExtension_fderiv_spatial ha haN hrho v hy,
      ContinuousLinearMap.integral_apply
        (extendedRieszSpatialGradient_row_integrable ha haN hrho v hy) theta]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm])
  rw [he] at hd
  exact hd

theorem rieszExtension_ray_deriv_hasDerivAt_source {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hc : ContDiff ℝ 1 rho)
    (hcompact : HasCompactSupport rho) (theta : Space N) (r : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (fun t : ℝ => rieszExtension alpha rho (t • theta) y))
      ((extensionDirectionalSourceHessian alpha rho theta (r • theta) y) theta) r := by
  have hline (t : ℝ) : HasDerivAt (fun a : ℝ => a • theta) theta t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const theta
  have he : (fun t : ℝ =>
      (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) (t • theta)) theta) =
      deriv (fun t : ℝ => rieszExtension alpha rho (t • theta) y) := by
    funext t
    have hF : HasFDerivAt (fun a : Space N => rieszExtension alpha rho a y)
        (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) (t • theta))
        (t • theta) :=
      (rieszExtension_hasFDerivAt_source hc hcompact (t • theta) hy).differentiableAt.hasFDerivAt
    have hd : HasDerivAt (fun a : ℝ => rieszExtension alpha rho (a • theta) y)
        ((fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) (t • theta)) theta) t := by
      rw [hasDerivAt_iff_hasFDerivAt]
      apply HasFDerivAt.of_isLittleOTVS
      have hrem := (hF.comp_hasDerivAt t (hline t)).hasFDerivAt.isLittleOTVS
      exact hrem.congr_left fun a => by
        simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact hd.deriv.symm
  have hd := (rieszExtension_directionalGradient_hasFDerivAt_source ha haN hrho hc
    hcompact theta (r • theta) hy).comp_hasDerivAt r (hline r)
  change HasDerivAt (fun t : ℝ =>
    (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) (t • theta)) theta)
    ((extensionDirectionalSourceHessian alpha rho theta (r • theta) y) theta) r at hd
  rw [he] at hd
  exact hd

set_option maxHeartbeats 3000000 in

theorem rieszExtension_directionalGradient_tendsto_source {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho) (theta x : Space N) :
    Tendsto (fun y : ℝ =>
      (fderiv ℝ (fun a : Space N => rieszExtension alpha rho a y) x) theta)
      (𝓝[>] 0) (𝓝 ((rieszSourceGradient alpha rho x) theta)) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let rhoV : Profile N := fun z => (fderiv ℝ rho z) theta
  have hcV : Continuous rhoV :=
    (hc.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const : Continuous (fun _ : Space N => theta))
  have hsV : HasCompactSupport rhoV := hcompact.fderiv_apply ℝ theta
  have hiV : Integrable rhoV (lebesgue N) := hcV.integrable_of_hasCompactSupport hsV
  have hrV : Integrable (fun z => rieszKernel N alpha (x - z) * rhoV z) (lebesgue N) :=
    (hsV.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (rieszKernel_locallyIntegrable hN ha haN) hcV x).integrable_swap
  have ht : Tendsto (fun y : ℝ => rieszExtension alpha rhoV x y)
      (𝓝[>] 0) (𝓝 ((rieszSourceGradient alpha rho x) theta)) := by
    rw [rieszSourceGradient_apply hN ha haN hc hcompact x theta]
    exact rieszExtension_tendsto_trace hN ha haN hiV x hrV
  apply Filter.Tendsto.congr' _ ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hypos : 0 < y := Set.mem_Ioi.mp hy
  symm
  rw [(rieszExtension_hasFDerivAt_source hc hcompact x hypos).fderiv,
    extensionSourceGradient_apply hc hcompact x theta hypos]
  rfl

theorem ground_rieszExtension_ray_deriv_tendsto_potential {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ) :
    Tendsto (fun y : ℝ => deriv (fun t : ℝ =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta) y) r)
      (𝓝[>] 0) (𝓝 (deriv (fun t : ℝ => potential params u (t • theta)) r)) := by
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hs := plasmaDensity_hasCompactSupport (params := params) w
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hpot : HasDerivAt (fun t : ℝ => potential params u (t • theta))
      ((fderiv ℝ (potential params u) (r • theta)) theta) r :=
    (ground_potential_contDiff_one hp w hu).differentiable one_ne_zero
      |>.differentiableAt.hasFDerivAt.comp_hasDerivAt r hline
  rw [hpot.deriv, ground_potential_fderiv_eq_rieszSourceGradient hp w hu (r • theta)]
  have ht := rieszExtension_directionalGradient_tendsto_source hp.1 hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N hc hs theta (r • theta)
  apply Filter.Tendsto.congr' _ ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hF : HasFDerivAt (fun a : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) a y)
      (fderiv ℝ (fun a : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) a y) (r • theta))
      (r • theta) :=
    (rieszExtension_hasFDerivAt_source hc hs (r • theta) (Set.mem_Ioi.mp hy)).differentiableAt.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta) y)
      ((fderiv ℝ (fun a : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) a y) (r • theta)) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := (hF.comp_hasDerivAt r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun a => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact hd.deriv.symm

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Convolution

namespace TfcTf000.P2Fractional

open RadialBoundary

def poissonSourceGradient {N : ℕ} (s : ℝ) (rho : Profile N)
    (x : Space N) (y : ℝ) : Space N →L[ℝ] ℝ :=
  ∫ z, poissonKernel N s z y • fderiv ℝ rho (x - z) ∂lebesgue N

theorem poissonSourceGradient_row_integrable (N : ℕ) {s : ℝ} (hs : 0 < s)
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => poissonKernel N s z y • fderiv ℝ rho (x - z)) (lebesgue N) := by
  have hk := poissonKernel_integrable N hs hy
  have hm : AEStronglyMeasurable
      (fun z : Space N => poissonKernel N s z y • fderiv ℝ rho (x - z)) (lebesgue N) :=
    (poissonKernel_continuous N s hy).aestronglyMeasurable.smul
      ((hc.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (hk.const_mul C).mono' hm
  apply Eventually.of_forall
  intro z
  change ‖poissonKernel N s z y • fderiv ℝ rho (x - z)‖ ≤ C * poissonKernel N s z y
  rw [norm_smul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
  exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq (mul_comm _ _)

theorem poissonExtension_hasFDerivAt_source (N : ℕ) {s : ℝ} (hs : 0 < s)
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun v : Space N => poissonExtension s rho v y)
      (poissonSourceGradient s rho x y) x := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddLeftInvariant := by unfold lebesgue; infer_instance
  have hd := hcompact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (poissonKernel_integrable N hs hy).locallyIntegrable hc x
  have he : ((fun z : Space N => poissonKernel N s z y) ⋆[
      ContinuousLinearMap.mul ℝ ℝ, lebesgue N] rho) =
      (fun v : Space N => poissonExtension s rho v y) := by
    funext v
    rfl
  have hD : (((fun z : Space N => poissonKernel N s z y) ⋆[
      (ContinuousLinearMap.mul ℝ ℝ).precompR (Space N), lebesgue N] fderiv ℝ rho) x) =
      poissonSourceGradient s rho x y := by
    unfold convolution poissonSourceGradient
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    ext v
    simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [he, hD] at hd
  exact HasFDerivAt.of_isLittleOTVS hd.isLittleOTVS

theorem poissonSourceGradient_norm_bound (N : ℕ) {s : ℝ} (hs : 0 < s)
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖poissonSourceGradient s rho x y‖ ≤ C := by
  have hi := poissonSourceGradient_row_integrable N hs hc hC x hy
  have hk := poissonKernel_integrable N hs hy
  unfold poissonSourceGradient
  calc
    _ ≤ ∫ z, ‖poissonKernel N s z y • fderiv ℝ rho (x - z)‖ ∂lebesgue N :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * poissonKernel N s z y ∂lebesgue N := by
      apply integral_mono_ae hi.norm (hk.const_mul C)
      apply Eventually.of_forall
      intro z
      change ‖poissonKernel N s z y • fderiv ℝ rho (x - z)‖ ≤ C * poissonKernel N s z y
      rw [norm_smul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
      exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq (mul_comm _ _)
    _ = C := by rw [integral_const_mul, poissonKernel_integral N hs hy, mul_one]

theorem rieszExtension_heightGradient_hasFDerivAt_source {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hc : ContDiff ℝ 1 rho)
    (hcompact : HasCompactSupport rho) (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun v : Space N => deriv (fun t : ℝ => rieszExtension (2 * s) rho v t) y)
      (-((extensionConstant s * y ^ (1 - 2 * s))⁻¹) •
        poissonSourceGradient (1 - s) rho x y) x := by
  let A : ℝ := extensionConstant s * y ^ (1 - 2 * s)
  have hA : A ≠ 0 := (mul_pos (extensionConstant_pos hs hs1)
    (Real.rpow_pos_of_pos hy _)).ne'
  have he : (fun v : Space N => deriv (fun t : ℝ => rieszExtension (2 * s) rho v t) y) =
      (fun v : Space N => -(A⁻¹) * poissonExtension (1 - s) rho v y) := by
    funext v
    have hf : -A * deriv (fun t : ℝ => rieszExtension (2 * s) rho v t) y =
        poissonExtension (1 - s) rho v y := by
      simpa only [A, neg_mul] using rieszExtension_normalized_flux_eq_poisson hs hs1 hN hrho v hy
    calc
      _ = -(A⁻¹) * (-A * deriv (fun t : ℝ => rieszExtension (2 * s) rho v t) y) := by
        field_simp [hA] <;> ring
      _ = _ := by rw [hf]
  have hd := (poissonExtension_hasFDerivAt_source N (sub_pos.mpr hs1) hc hcompact x hy).const_mul (-(A⁻¹))
  rw [← he] at hd
  exact HasFDerivAt.of_isLittleOTVS hd.isLittleOTVS

theorem rieszExtension_heightGradient_fderiv_bound {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hc : ContDiff ℝ 1 rho)
    (hcompact : HasCompactSupport rho) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun v : Space N => deriv (fun t : ℝ => rieszExtension (2 * s) rho v t) y) x‖ ≤
      (C / extensionConstant s) * y ^ (2 * s - 1) := by
  have hA : 0 < extensionConstant s * y ^ (1 - 2 * s) :=
    mul_pos (extensionConstant_pos hs hs1) (Real.rpow_pos_of_pos hy _)
  rw [(rieszExtension_heightGradient_hasFDerivAt_source hs hs1 hN hrho hc hcompact x hy).fderiv,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hA]
  have hinv : (y ^ (1 - 2 * s))⁻¹ = y ^ (2 * s - 1) := by
    rw [← Real.rpow_neg hy.le]
    congr 1
    ring
  calc
    _ ≤ (extensionConstant s * y ^ (1 - 2 * s))⁻¹ * C :=
      mul_le_mul_of_nonneg_left (poissonSourceGradient_norm_bound N (sub_pos.mpr hs1) hc hC x hy)
        (inv_nonneg.mpr hA.le)
    _ = _ := by rw [mul_inv_rev, hinv, div_eq_mul_inv]; ring

theorem ground_rieszExtension_heightGradient_spatial_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N, ∀ y : ℝ, 0 < y →
      DifferentiableAt ℝ
        (fun v : Space params.N => deriv (fun t : ℝ =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) v t) y) x ∧
      ‖fderiv ℝ (fun v : Space params.N => deriv (fun t : ℝ =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) v t) y) x‖ ≤
        C * y ^ (params.alpha - 1) := by
  obtain ⟨D, hD, hb⟩ := ground_plasmaDensity_fderiv_bound hp w hu
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hcompact := plasmaDensity_hasCompactSupport (params := params) w
  have hi := plasmaDensity_integrable w hu hp.p_eq_two
  have hs := hp.order_pos_lt_one
  have hd := extensionConstant_pos hs.1 hs.2
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  refine ⟨D / extensionConstant (fractionalOrder params.alpha), div_nonneg hD hd.le, ?_⟩
  intro x y hy
  constructor
  · have h := (rieszExtension_heightGradient_hasFDerivAt_source hs.1 hs.2
      hp.dimension_gt_twice_order hi hc hcompact x hy).differentiableAt
    simpa only [hAlpha] using h
  · have h := rieszExtension_heightGradient_fderiv_bound hs.1 hs.2
      hp.dimension_gt_twice_order hi hc hcompact hb x hy
    simpa only [hAlpha] using h

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem rieszExtension_ray_deriv_eq_source_extension {N : ℕ} {alpha : ℝ}
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (theta : Space N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ => rieszExtension alpha rho (t • theta) y) r =
      rieszExtension alpha (fun z : Space N => (fderiv ℝ rho z) theta) (r • theta) y := by
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hd : HasDerivAt (fun t : ℝ => rieszExtension alpha rho (t • theta) y)
      ((extensionSourceGradient alpha rho (r • theta) y) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := ((rieszExtension_hasFDerivAt_source (alpha := alpha) hc hcompact (r • theta) hy).comp_hasDerivAt
      r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun a => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  calc
    _ = (extensionSourceGradient alpha rho (r • theta) y) theta := hd.deriv
    _ = ∫ z : Space N, extendedRieszKernel N alpha (r • theta - z) y *
        (fderiv ℝ rho z) theta ∂lebesgue N :=
      extensionSourceGradient_apply hc hcompact (r • theta) theta hy
    _ = _ := rfl

theorem poissonSourceGradient_apply_source_extension {N : ℕ} {s : ℝ} (hs : 0 < s)
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (theta x : Space N) {y : ℝ} (hy : 0 < y) :
    (poissonSourceGradient s rho x y) theta =
      poissonExtension s (fun z : Space N => (fderiv ℝ rho z) theta) x y := by
  obtain ⟨C, hC⟩ := (hcompact.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  have hi := poissonSourceGradient_row_integrable N hs hc hC x hy
  unfold poissonSourceGradient poissonExtension
  rw [ContinuousLinearMap.integral_apply hi theta]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul])

set_option maxHeartbeats 3000000 in

theorem rieszExtension_ray_mixed_hasDerivAt_height {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ))
    {rho : Profile N} (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (theta : Space N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun a : ℝ => deriv (fun t : ℝ =>
      rieszExtension (2 * s) rho (t • theta) a) r)
      (deriv (fun t : ℝ => deriv (fun a : ℝ =>
        rieszExtension (2 * s) rho (t • theta) a) y) r) y := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let rhoV : Profile N := fun z => (fderiv ℝ rho z) theta
  let x : Space N := r • theta
  let A : ℝ := extensionConstant s * y ^ (1 - 2 * s)
  let M : ℝ := -(A⁻¹) * poissonExtension (1 - s) rhoV x y
  have hrho : Integrable rho (lebesgue N) :=
    hc.continuous.integrable_of_hasCompactSupport hcompact
  have hcV : Continuous rhoV :=
    (hc.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const : Continuous (fun _ : Space N => theta))
  have hsV : HasCompactSupport rhoV := hcompact.fderiv_apply ℝ theta
  have hiV : Integrable rhoV (lebesgue N) := hcV.integrable_of_hasCompactSupport hsV
  have hA : A ≠ 0 := (mul_pos (extensionConstant_pos hs hs1)
    (Real.rpow_pos_of_pos hy _)).ne'
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hD : HasDerivAt (fun t : ℝ => deriv (fun a : ℝ =>
        rieszExtension (2 * s) rho (t • theta) a) y)
      ((-((extensionConstant s * y ^ (1 - 2 * s))⁻¹) •
        poissonSourceGradient (1 - s) rho x y) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := ((rieszExtension_heightGradient_hasFDerivAt_source hs hs1 hN hrho hc
      hcompact x hy).comp_hasDerivAt r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun a => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hmix : deriv (fun t : ℝ => deriv (fun a : ℝ =>
        rieszExtension (2 * s) rho (t • theta) a) y) r = M := by
    rw [hD.deriv]
    dsimp only [M, A]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [poissonSourceGradient_apply_source_extension (sub_pos.mpr hs1) hc hcompact theta x hy]
  have hY := (rieszExtension_hasDerivAt_height (by linarith : 0 < 2 * s) hN hiV x hy).2
  have hf : -A * deriv (fun a : ℝ => rieszExtension (2 * s) rhoV x a) y =
      poissonExtension (1 - s) rhoV x y := by
    simpa only [A, neg_mul] using
      rieszExtension_normalized_flux_eq_poisson hs hs1 hN hiV x hy
  rw [hY.deriv] at hf
  have hvalue : (∫ z : Space N, extendedRieszHeightDerivative N (2 * s) (x - z) y *
      rhoV z ∂lebesgue N) = M := by
    calc
      _ = -(A⁻¹) * (-A * (∫ z : Space N,
          extendedRieszHeightDerivative N (2 * s) (x - z) y * rhoV z ∂lebesgue N)) := by
        field_simp [hA] <;> ring
      _ = -(A⁻¹) * poissonExtension (1 - s) rhoV x y := by rw [hf]
      _ = M := rfl
  rw [hvalue] at hY
  have he : (fun a : ℝ => deriv (fun t : ℝ =>
      rieszExtension (2 * s) rho (t • theta) a) r) =ᶠ[𝓝 y]
        (fun a : ℝ => rieszExtension (2 * s) rhoV x a) := by
    filter_upwards [Ioi_mem_nhds hy] with a ha
    exact rieszExtension_ray_deriv_eq_source_extension hc hcompact theta r (Set.mem_Ioi.mp ha)
  rw [hmix, hasDerivAt_iff_hasFDerivAt]
  exact hY.hasFDerivAt.congr_of_eventuallyEq he

theorem ground_rieszExtension_ray_mixed_hasDerivAt_height {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun a : ℝ => deriv (fun t : ℝ => rieszExtension params.alpha
      (plasmaDensity (params := params) w) (t • theta) a) r)
      (deriv (fun t : ℝ => deriv (fun a : ℝ => rieszExtension params.alpha
        (plasmaDensity (params := params) w) (t • theta) a) y) r) y := by
  have hs := hp.order_pos_lt_one
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  have h := rieszExtension_ray_mixed_hasDerivAt_height hs.1 hs.2 hp.dimension_gt_twice_order
    (ground_plasmaDensity_contDiff_one hp w hu)
    (plasmaDensity_hasCompactSupport (params := params) w) theta r hy
  simpa only [hAlpha] using h

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def boundarySpatialKernelCoefficient (N : ℕ) (alpha gamma : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) / rieszConstant N gamma

def boundarySpatialBallCoefficient (N : ℕ) (alpha gamma T : ℝ) : ℝ :=
  boundarySpatialKernelCoefficient N alpha gamma *
    (∫ z : Space N in Metric.ball 0 T, rieszKernel N gamma z ∂lebesgue N)

private theorem kernelBallIntegral_nonneg {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (T : ℝ) :
    0 ≤ ∫ z : Space N in Metric.ball 0 T, rieszKernel N alpha z ∂lebesgue N :=
  integral_nonneg (fun z => rieszKernel_nonneg ha haN z)

theorem boundarySpatialKernelCoefficient_pos {N : ℕ} {alpha gamma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hgN : gamma < (N : ℝ)) :
    0 < boundarySpatialKernelCoefficient N alpha gamma := by
  unfold boundarySpatialKernelCoefficient
  exact div_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN))
    (rieszConstant_pos hg hgN)

theorem extendedRieszSpatialGradient_le_lower_kernel {N : ℕ} {alpha gamma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hgN : gamma < (N : ℝ)) (hgap : alpha - 1 < gamma)
    {z : Space N} (hz : z ≠ 0) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha z y‖ ≤
      boundarySpatialKernelCoefficient N alpha gamma * rieszKernel N gamma z *
        y ^ (alpha - gamma - 1) := by
  let B : ℝ := ‖z‖ ^ 2 + y ^ 2
  let p : ℝ := (gamma - (N : ℝ)) / 2
  let q : ℝ := (alpha - gamma - 1) / 2
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖z‖, sq_pos_of_pos hy]
  have hp : p < 0 := by dsimp [p]; linarith
  have hq : q < 0 := by dsimp [q]; linarith
  have hsum : p + q = (alpha - (N : ℝ) - 1) / 2 := by dsimp [p, q]; ring
  have hpow : B ^ ((alpha - (N : ℝ) - 1) / 2) ≤
      ‖z‖ ^ (gamma - (N : ℝ)) * y ^ (alpha - gamma - 1) := by
    rw [← hsum, Real.rpow_add hB]
    have hpr : (‖z‖ ^ 2) ^ p = ‖z‖ ^ (gamma - (N : ℝ)) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg z)]
      norm_num only [Nat.cast_ofNat]
      congr 1
      dsimp [p]
      ring
    have hpy : (y ^ 2) ^ q = y ^ (alpha - gamma - 1) := by
      rw [← Real.rpow_natCast_mul hy.le]
      norm_num only [Nat.cast_ofNat]
      congr 1
      dsimp [q]
      ring
    calc
      _ ≤ (‖z‖ ^ 2) ^ p * (y ^ 2) ^ q :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hzpos)
          (by dsimp [B]; nlinarith [sq_nonneg y]) hp.le)
          (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy)
            (by dsimp [B]; nlinarith [sq_nonneg ‖z‖]) hq.le)
          (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg (sq_nonneg ‖z‖) _)
      _ = _ := by rw [hpr, hpy]
  have hC : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  calc
    _ ≤ rieszGradientEnvelope N alpha z y :=
      extendedRieszSpatialGradient_energy_bound ha haN z hy
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖z‖ ^ (gamma - (N : ℝ)) * y ^ (alpha - gamma - 1)) := by
      exact mul_le_mul_of_nonneg_left hpow hC
    _ = _ := by
      rw [rieszKernel_eq_of_ne_zero N gamma hz]
      unfold boundarySpatialKernelCoefficient
      field_simp [(rieszConstant_pos hg hgN).ne'] <;> ring

theorem extensionSourceGradient_local_norm_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha R L D : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hR : 0 < R) (hL : 0 ≤ L) (hD : 0 ≤ D) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (hbound : ∀ z, ‖fderiv ℝ rho z‖ ≤ D)
    (hzero : ∀ z, R ≤ ‖z‖ → fderiv ℝ rho z = 0)
    {x : Space N} (hx : ‖x‖ ≤ L) {y : ℝ} (hy : 0 < y) :
    ‖extensionSourceGradient alpha rho x y‖ ≤
      D * (∫ z : Space N in Metric.ball 0 (L + R + 1), rieszKernel N alpha z ∂lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let T : ℝ := L + R + 1
  let J : Profile N := (Metric.ball (0 : Space N) T).indicator (rieszKernel N alpha)
  have hiJ : Integrable J (lebesgue N) :=
    (MeasureTheory.integrable_indicator_iff (f := rieszKernel N alpha)
      (μ := lebesgue N) measurableSet_ball).mpr (rieszKernel_integrableOn_ball hN ha haN T)
  have hJ : ∀ z, 0 ≤ J z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) T
    · simpa only [J, indicator_of_mem hz] using rieszKernel_nonneg ha haN z
    · simp only [J, indicator_of_notMem hz, Pi.zero_apply, le_refl]
  have hB : Integrable (fun z : Space N => D * J (x - z)) (lebesgue N) :=
    (hiJ.comp_sub_left x).const_mul D
  have hn : ∀ᵐ z ∂lebesgue N,
      ‖extendedRieszKernel N alpha (x - z) y • fderiv ℝ rho z‖ ≤ D * J (x - z) := by
    filter_upwards [ae_sub_ne_zero N hN x] with z hzx
    by_cases hz : fderiv ℝ rho z = 0
    · rw [hz, smul_zero, norm_zero]
      exact mul_nonneg hD (hJ (x - z))
    · have hzR : ‖z‖ < R := lt_of_not_ge fun hn => hz (hzero z hn)
      have hin : x - z ∈ Metric.ball (0 : Space N) T := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (norm_sub_le x z).trans_lt (by dsimp [T]; linarith)
      rw [norm_smul, Real.norm_of_nonneg (extendedRieszKernel_nonneg ha haN (x - z) y),
        show J (x - z) = rieszKernel N alpha (x - z) from indicator_of_mem hin _]
      calc
        _ ≤ rieszKernel N alpha (x - z) * ‖fderiv ℝ rho z‖ :=
          mul_le_mul_of_nonneg_right (extendedRieszKernel_le_trace ha haN hzx y) (norm_nonneg _)
        _ ≤ rieszKernel N alpha (x - z) * D :=
          mul_le_mul_of_nonneg_left (hbound z) (rieszKernel_nonneg ha haN (x - z))
        _ = _ := mul_comm _ _
  have hi := extensionSourceGradient_row_integrable (alpha := alpha) hc hcompact x hy
  unfold extensionSourceGradient
  calc
    _ ≤ ∫ z, D * J (x - z) ∂lebesgue N := norm_integral_le_of_norm_le hB hn
    _ = D * ∫ z, J z ∂lebesgue N := by
      rw [integral_const_mul, integral_sub_left_eq_self J (lebesgue N) x]
    _ = _ := by rw [show (∫ z, J z ∂lebesgue N) =
        ∫ z in Metric.ball (0 : Space N) T, rieszKernel N alpha z ∂lebesgue N from
        integral_indicator measurableSet_ball]

theorem extensionDirectionalSourceHessian_near_norm_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha gamma R L D : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hgN : gamma < (N : ℝ)) (hgap : alpha - 1 < gamma)
    (hR : 0 < R) (hL : 0 ≤ L) (hD : 0 ≤ D) {rho : Profile N}
    (hc : ContDiff ℝ 1 rho) (hcompact : HasCompactSupport rho)
    (hbound : ∀ z, ‖fderiv ℝ rho z‖ ≤ D)
    (hzero : ∀ z, R ≤ ‖z‖ → fderiv ℝ rho z = 0)
    (theta : Space N) {x : Space N} (hx : ‖x‖ ≤ L) {y : ℝ} (hy : 0 < y) :
    ‖extensionDirectionalSourceHessian alpha rho theta x y‖ ≤
      (D * boundarySpatialBallCoefficient N alpha gamma (L + R + 1) * ‖theta‖) *
        y ^ (alpha - gamma - 1) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let T : ℝ := L + R + 1
  let J : Profile N := (Metric.ball (0 : Space N) T).indicator (rieszKernel N gamma)
  let A : ℝ := D * boundarySpatialKernelCoefficient N alpha gamma * ‖theta‖ *
    y ^ (alpha - gamma - 1)
  have hC : 0 ≤ boundarySpatialKernelCoefficient N alpha gamma :=
    (boundarySpatialKernelCoefficient_pos ha haN hg hgN).le
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg hD hC) (norm_nonneg theta))
    (Real.rpow_nonneg hy.le _)
  have hiJ : Integrable J (lebesgue N) :=
    (MeasureTheory.integrable_indicator_iff (f := rieszKernel N gamma)
      (μ := lebesgue N) measurableSet_ball).mpr (rieszKernel_integrableOn_ball hN hg hgN T)
  have hJ : ∀ z, 0 ≤ J z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) T
    · simpa only [J, indicator_of_mem hz] using rieszKernel_nonneg hg hgN z
    · simp only [J, indicator_of_notMem hz, Pi.zero_apply, le_refl]
  have hB : Integrable (fun z : Space N => A * J (x - z)) (lebesgue N) :=
    (hiJ.comp_sub_left x).const_mul A
  have hn : ∀ᵐ z ∂lebesgue N,
      ‖(extendedRieszSpatialGradient N alpha (x - z) y) theta • fderiv ℝ rho z‖ ≤
        A * J (x - z) := by
    filter_upwards [ae_sub_ne_zero N hN x] with z hzx
    by_cases hz : fderiv ℝ rho z = 0
    · rw [hz, smul_zero, norm_zero]
      exact mul_nonneg hA (hJ (x - z))
    · have hzR : ‖z‖ < R := lt_of_not_ge fun hn => hz (hzero z hn)
      have hin : x - z ∈ Metric.ball (0 : Space N) T := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (norm_sub_le x z).trans_lt (by dsimp [T]; linarith)
      rw [norm_smul,
        show J (x - z) = rieszKernel N gamma (x - z) from indicator_of_mem hin _]
      calc
        _ ≤ (‖extendedRieszSpatialGradient N alpha (x - z) y‖ * ‖theta‖) *
            ‖fderiv ℝ rho z‖ :=
          mul_le_mul_of_nonneg_right
            ((extendedRieszSpatialGradient N alpha (x - z) y).le_opNorm theta) (norm_nonneg _)
        _ ≤ (‖extendedRieszSpatialGradient N alpha (x - z) y‖ * ‖theta‖) * D :=
          mul_le_mul_of_nonneg_left (hbound z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ ((boundarySpatialKernelCoefficient N alpha gamma * rieszKernel N gamma (x - z) *
            y ^ (alpha - gamma - 1)) * ‖theta‖) * D :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (extendedRieszSpatialGradient_le_lower_kernel ha haN hg hgN hgap hzx hy)
              (norm_nonneg theta)) hD
        _ = _ := by dsimp [A]; ring
  have hi := extensionDirectionalSourceHessian_row_integrable (alpha := alpha) hc hcompact theta x hy
  unfold extensionDirectionalSourceHessian
  calc
    _ ≤ ∫ z, A * J (x - z) ∂lebesgue N := norm_integral_le_of_norm_le hB hn
    _ = A * ∫ z, J z ∂lebesgue N := by
      rw [integral_const_mul, integral_sub_left_eq_self J (lebesgue N) x]
    _ = _ := by
      rw [show (∫ z, J z ∂lebesgue N) =
        ∫ z in Metric.ball (0 : Space N) T, rieszKernel N gamma z ∂lebesgue N from
        integral_indicator measurableSet_ball]
      dsimp only [A, boundarySpatialBallCoefficient, T]
      ring

theorem ground_rieszExtension_ray_boundary_spatial_bounds {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ theta : Space params.N, ‖theta‖ = 1 → ∀ r : ℝ, |r| ≤ L → ∀ y : ℝ, 0 < y →
        |deriv (fun t : ℝ => rieszExtension params.alpha
          (plasmaDensity (params := params) w) (t • theta) y) r| ≤ C ∧
        |deriv (deriv (fun t : ℝ => rieszExtension params.alpha
          (plasmaDensity (params := params) w) (t • theta) y)) r| ≤
            D * y ^ (fractionalOrder params.alpha - 1) := by
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have hg := hp.order_pos_lt_one
  have hgN : fractionalOrder params.alpha < (params.N : ℝ) := by
    dsimp [fractionalOrder]
    linarith
  have hgap : params.alpha - 1 < fractionalOrder params.alpha := by
    dsimp [fractionalOrder]
    linarith [hp.2.2.1]
  obtain ⟨B, hB, hbound⟩ := ground_plasmaDensity_fderiv_bound hp w hu
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hs := plasmaDensity_hasCompactSupport (params := params) w
  have hrho := plasmaDensity_integrable w hu hp.p_eq_two
  obtain ⟨R, hR, hRB⟩ := (hs.fderiv ℝ).isCompact.isBounded.exists_pos_norm_lt
  have hzero : ∀ z : Space params.N, R ≤ ‖z‖ →
      fderiv ℝ (plasmaDensity (params := params) w) z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport fun hmem => (not_lt_of_ge hz) (hRB z hmem)
  let C : ℝ := B * ∫ z : Space params.N in Metric.ball 0 (L + R + 1),
    rieszKernel params.N params.alpha z ∂lebesgue params.N
  let D : ℝ := B * boundarySpatialBallCoefficient params.N params.alpha
    (fractionalOrder params.alpha) (L + R + 1)
  have hC : 0 ≤ C := mul_nonneg hB (kernelBallIntegral_nonneg ha haN _)
  have hD : 0 ≤ D := mul_nonneg hB
    (mul_nonneg (boundarySpatialKernelCoefficient_pos ha haN hg.1 hgN).le
      (kernelBallIntegral_nonneg hg.1 hgN _))
  refine ⟨C, D, hC, hD, ?_⟩
  intro theta htheta r hr y hy
  have hx : ‖r • theta‖ ≤ L := by
    rw [norm_smul, htheta, mul_one, Real.norm_eq_abs]
    exact hr
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hfirst : HasDerivAt (fun t : ℝ => rieszExtension params.alpha
      (plasmaDensity (params := params) w) (t • theta) y)
      ((extensionSourceGradient params.alpha (plasmaDensity (params := params) w)
        (r • theta) y) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := ((rieszExtension_hasFDerivAt_source (alpha := params.alpha) hc hs (r • theta) hy).comp_hasDerivAt
      r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun a => by
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  constructor
  · have hb := extensionSourceGradient_local_norm_bound hp.1 ha haN hR hL hB hc hs
      hbound hzero hx hy
    rw [hfirst.deriv]
    change ‖(extensionSourceGradient params.alpha (plasmaDensity (params := params) w)
      (r • theta) y) theta‖ ≤ C
    calc
      _ ≤ ‖extensionSourceGradient params.alpha (plasmaDensity (params := params) w)
          (r • theta) y‖ * ‖theta‖ :=
        (extensionSourceGradient params.alpha (plasmaDensity (params := params) w)
          (r • theta) y).le_opNorm theta
      _ ≤ C * ‖theta‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg theta)
      _ = C := by rw [htheta, mul_one]
  · have hsecond := rieszExtension_ray_deriv_hasDerivAt_source ha haN hrho hc hs theta r hy
    have hb := extensionDirectionalSourceHessian_near_norm_bound hp.1 ha haN hg.1 hgN hgap
      hR hL hB hc hs hbound hzero theta hx hy
    rw [hsecond.deriv]
    change ‖(extensionDirectionalSourceHessian params.alpha (plasmaDensity (params := params) w)
      theta (r • theta) y) theta‖ ≤ D * y ^ (fractionalOrder params.alpha - 1)
    calc
      _ ≤ ‖extensionDirectionalSourceHessian params.alpha (plasmaDensity (params := params) w)
          theta (r • theta) y‖ * ‖theta‖ :=
        (extensionDirectionalSourceHessian params.alpha (plasmaDensity (params := params) w)
          theta (r • theta) y).le_opNorm theta
      _ ≤ ((B * boundarySpatialBallCoefficient params.N params.alpha
          (fractionalOrder params.alpha) (L + R + 1) * ‖theta‖) *
          y ^ (params.alpha - fractionalOrder params.alpha - 1)) * ‖theta‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg theta)
      _ = _ := by
        rw [htheta, mul_one, mul_one,
          show params.alpha - fractionalOrder params.alpha - 1 =
            fractionalOrder params.alpha - 1 by unfold fractionalOrder; ring]

end TfcTf000.P2Fractional
end
