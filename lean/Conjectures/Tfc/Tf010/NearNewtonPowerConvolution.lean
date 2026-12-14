import Conjectures.Tfc.Tf010.CriticalProfileRadialEnvelope
import Conjectures.Tfc.Tf010.NearNewtonRieszDecay
import Conjectures.Tfc.Tf010.P2FractionalEnergySpatialTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# All three literal power-convolution cases, including the logarithm

F043 / TF008, all-ground-state-compactness Section6, (6.2).
The gamma<N and gamma=N cases use actual truncated spatial integrals and
four integrable region majorants. The gamma>N case reuses RieszDecay3.
Density envelopes are analytic inputs here; the original ground consumer
pays them later. No original density L1 or desired convolution rate is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace TfcTf000.NearNewtonPowerConvolution
open TfcTf000.NearNewtonRieszDecay TfcTf000.PotentialRegularity
  TfcTf000.SmallSetInteraction TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue; infer_instance
local instance (N : ℕ) : (lebesgue N).IsAddLeftInvariant := by
  unfold lebesgue; infer_instance
local instance (N : ℕ) : (lebesgue N).IsNegInvariant := by
  unfold lebesgue; infer_instance
local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue; infer_instance

/-- The true spatial tail integral, obtained from the paid radial Haar map. -/
theorem norm_power_tail_integral {N : ℕ} (hN : 1 ≤ N) {e R : ℝ}
    (he : e < -(N : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun y : Space N => ‖y‖ ^ e)
      (Metric.ball (0 : Space N) R)ᶜ (lebesgue N) ∧
    (∫ y in (Metric.ball (0 : Space N) R)ᶜ, ‖y‖ ^ e ∂lebesgue N) =
      sphereCoefficient N / (-(N : ℝ)-e) * R ^ ((N : ℝ)+e) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : ℝ → ℝ := (Ici R).indicator (fun r => r ^ e)
  have hexp : (N : ℝ)-1+e < -1 := by linarith
  have heq (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (N-1) * f r =
        (Ici R).indicator (fun r : ℝ => r ^ ((N : ℝ)-1+e)) r := by
    by_cases hrR : r ∈ Ici R
    · simp only [f, indicator_of_mem hrR]
      rw [← Real.rpow_natCast r (N-1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_add (mem_Ioi.mp hr)]
    · simp only [f, indicator_of_notMem hrR, mul_zero]
  have hrepr : ((Metric.ball (0 : Space N) R)ᶜ).indicator (fun y => ‖y‖ ^ e) =
      fun y => f ‖y‖ := by
    funext y
    simp only [f, Set.indicator, mem_compl_iff, Metric.mem_ball,
      dist_zero_right, mem_Ici, not_lt]
  have hradial : (∫ r in Ioi (0 : ℝ), r ^ (N-1) * f r) =
      -R ^ ((N : ℝ)+e) / ((N : ℝ)+e) := by
    calc
      _ = ∫ r in Ioi (0 : ℝ),
          (Ici R).indicator (fun r : ℝ => r ^ ((N : ℝ)-1+e)) r :=
        setIntegral_congr_fun measurableSet_Ioi heq
      _ = ∫ r in Ici R, r ^ ((N : ℝ)-1+e) := by
        have hsub : Ici R ⊆ Ioi (0 : ℝ) := fun r hr => hR.trans_le hr
        have hinter : Ioi (0 : ℝ) ∩ Ici R = Ici R := inter_eq_right.mpr hsub
        rw [setIntegral_indicator measurableSet_Ici, hinter]
      _ = ∫ r in Ioi R, r ^ ((N : ℝ)-1+e) := integral_Ici_eq_integral_Ioi
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt hexp hR,
          show (N : ℝ)-1+e+1 = (N : ℝ)+e by ring]
  have hi : IntegrableOn (fun y : Space N => ‖y‖ ^ e)
      (Metric.ball (0 : Space N) R)ᶜ (lebesgue N) := by
    have hclosed := TfcTf000.P2Fractional.norm_rpow_spatial_tail_integrable
      (N := N) (e := e) (R := R/2) hN (half_pos hR)
      (show (N : ℝ)+e < 0 by linarith)
    apply hclosed.mono_set
    intro y hy
    have hyR : R ≤ ‖y‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy
    have hyhalf : R/2 < ‖y‖ := by linarith
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hyhalf
  refine ⟨hi, ?_⟩
  rw [← integral_indicator measurableSet_ball.compl, hrepr,
    integral_fun_norm_addHaar (lebesgue N) f]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, hradial]
  rw [← mul_assoc, ← sphereCoefficient_eq_dimension_ballVolume hN]
  have hden : (N : ℝ)+e ≠ 0 := (by linarith : (N : ℝ)+e < 0).ne
  have hden' : -(N : ℝ)-e ≠ 0 := (by linarith : 0 < -(N : ℝ)-e).ne'
  field_simp [hden, hden'] <;> ring

private theorem decay_integrableOn_ball {N : ℕ} (gamma R : ℝ) :
    IntegrableOn (decay gamma) (Metric.ball (0 : Space N) R) (lebesgue N) :=
  ((decay_continuous gamma).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Space N) R)).mono_set Metric.ball_subset_closedBall

/-- The below-N truncated mass has its literal positive power. -/
theorem decay_truncated_power_bound {N : ℕ} (hN : 1 ≤ N) {gamma : ℝ}
    (hgamma : 0 < gamma) (hgammaN : gamma < (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (decay gamma) (Metric.ball (0 : Space N) R) (lebesgue N) ∧
      (∫ y in Metric.ball (0 : Space N) R, decay gamma y ∂lebesgue N) ≤
        C * R ^ ((N : ℝ)-gamma) := by
  let c : ℝ := rieszConstant N ((N : ℝ)-gamma)
  let m : ℝ := kernelMassOne N ((N : ℝ)-gamma)
  have hg : 0 < (N : ℝ)-gamma := sub_pos.mpr hgammaN
  have hgN : (N : ℝ)-gamma < (N : ℝ) := by linarith
  have hc : 0 < c := rieszConstant_pos hg hgN
  have hm : 0 ≤ m := kernelMassOne_nonneg hg hgN
  refine ⟨unitVolume N + m/c, add_nonneg (unitVolume_pos N).le (div_nonneg hm hc.le), ?_⟩
  intro R hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hi := decay_integrableOn_ball (N := N) gamma R
  have hn : IntegrableOn (fun y : Space N => ‖y‖ ^ (-gamma))
      (Metric.ball 0 R) (lebesgue N) := by
    have hdim : 1 ≤ Module.finrank ℝ (Space N) := by
      simpa only [finrank_euclideanSpace_fin] using hN
    have hsing : gamma < (Module.finrank ℝ (Space N) : ℝ) := by
      simpa only [finrank_euclideanSpace_fin] using hgammaN
    exact integrableOn_ball_of_norm_le_rpow hdim hsing
      (Eventually.of_forall fun y => by
        rw [one_mul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) (-gamma))])
      (measurable_norm.pow_const (-gamma)).aestronglyMeasurable
  have hnint : (∫ y in Metric.ball (0 : Space N) R, ‖y‖ ^ (-gamma) ∂lebesgue N) =
      m/c * R ^ ((N : ℝ)-gamma) := by
    have h := kernel_ball_integral_scale (N := N) (alpha := (N : ℝ)-gamma) hR0
    rw [rieszKernel_eq_norm_rpow hgN, integral_const_mul,
      show (N : ℝ)-gamma-(N : ℝ) = -gamma by ring] at h
    change c * _ = _ * m at h
    apply mul_left_cancel₀ hc.ne'
    calc
      c * (∫ y in Metric.ball (0 : Space N) R, ‖y‖ ^ (-gamma) ∂lebesgue N) =
          R ^ ((N : ℝ)-gamma) * m := h
      _ = c * (m/c * R ^ ((N : ℝ)-gamma)) := by field_simp [hc.ne'] <;> ring
  have h1I : Integrable ((Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)))
      (lebesgue N) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hnI := hn.integrable_indicator measurableSet_ball
  have hmajor : ∀ y : Space N,
      (Metric.ball 0 R).indicator (decay gamma) y ≤
        (Metric.ball 0 1).indicator (fun _ => (1 : ℝ)) y +
          (Metric.ball 0 R).indicator (fun y => ‖y‖ ^ (-gamma)) y := by
    intro y
    by_cases hyR : y ∈ Metric.ball (0 : Space N) R
    · simp only [indicator_of_mem hyR]
      by_cases hy1 : y ∈ Metric.ball (0 : Space N) 1
      · rw [indicator_of_mem hy1]
        exact (decay_le_one hgamma.le y).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) _))
      · rw [indicator_of_notMem hy1, zero_add]
        have hypos : 0 < ‖y‖ := by
          have hyge : 1 ≤ ‖y‖ := by
            simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hy1
          exact zero_lt_one.trans_le hyge
        exact Real.rpow_le_rpow_of_nonpos hypos (by linarith)
          (neg_nonpos.mpr hgamma.le)
    · simp only [indicator_of_notMem hyR, add_zero]
      by_cases hy1 : y ∈ Metric.ball (0 : Space N) 1
      · simpa only [indicator_of_mem hy1] using (zero_le_one : (0 : ℝ) ≤ 1)
      · simp only [indicator_of_notMem hy1, le_refl]
  have hbound := integral_mono (hi.integrable_indicator measurableSet_ball) (h1I.add hnI) hmajor
  have hsum : (∫ y, ((Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) +
      (Metric.ball (0 : Space N) R).indicator (fun y => ‖y‖ ^ (-gamma))) y ∂lebesgue N) =
      unitVolume N + m/c * R ^ ((N : ℝ)-gamma) := by
    rw [integral_add' h1I hnI, integral_indicator_const 1 measurableSet_ball,
      integral_indicator measurableSet_ball, hnint]
    simp only [smul_eq_mul, mul_one, unitVolume]
  change (∫ y, (Metric.ball (0 : Space N) R).indicator (decay gamma) y ∂lebesgue N) ≤
    (∫ y, ((Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) +
      (Metric.ball (0 : Space N) R).indicator (fun y => ‖y‖ ^ (-gamma))) y ∂lebesgue N) at hbound
  rw [hsum, integral_indicator measurableSet_ball] at hbound
  refine ⟨hi, hbound.trans ?_⟩
  have hpow : 1 ≤ R ^ ((N : ℝ)-gamma) := Real.one_le_rpow hR hg.le
  have hu := mul_le_mul_of_nonneg_left hpow (unitVolume_pos N).le
  nlinarith

/-- The logarithmic truncated mass at exactly gamma=N is not discarded. -/
theorem decay_truncated_log_bound {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (decay (N : ℝ)) (Metric.ball (0 : Space N) R) (lebesgue N) ∧
      (∫ y in Metric.ball (0 : Space N) R, decay (N : ℝ) y ∂lebesgue N) ≤
        C * Real.log (2+R) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨unitVolume N / Real.log 2 + sphereCoefficient N,
    by exact add_nonneg (div_nonneg (unitVolume_pos N).le hlog2.le) (sphereCoefficient_pos hN).le, ?_⟩
  intro R hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let f : ℝ → ℝ := (Ico 1 R).indicator (fun r => r ^ (-(N : ℝ)))
  have hInvCont : ContinuousOn (fun r : ℝ => r⁻¹) (Icc 1 R) :=
    continuousOn_inv₀.mono (fun r hr =>
      show r ∈ ({(0 : ℝ)}ᶜ : Set ℝ) from ne_of_gt (zero_lt_one.trans_le hr.1))
  have hInv : IntegrableOn (fun r : ℝ => r⁻¹) (Ico 1 R) volume :=
    (hInvCont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have heq (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (N-1) * f r = (Ico 1 R).indicator (fun r : ℝ => r⁻¹) r := by
    by_cases hrR : r ∈ Ico (1 : ℝ) R
    · simp only [f, indicator_of_mem hrR]
      rw [← Real.rpow_natCast r (N-1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_add (mem_Ioi.mp hr),
        show (N : ℝ)-1 + (-(N : ℝ)) = -1 by ring, Real.rpow_neg_one]
    · simp only [f, indicator_of_notMem hrR, mul_zero]
  have hweighted : IntegrableOn (fun r : ℝ => r ^ (N-1) * f r) (Ioi 0) volume :=
    (hInv.integrable_indicator measurableSet_Ico).integrableOn.congr_fun
      (fun r hr => (heq r hr).symm) measurableSet_Ioi
  have hann : Integrable (fun y : Space N => f ‖y‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).mpr
      (by simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using hweighted)
  have hscalar : (∫ r in Ioi (0 : ℝ), r ^ (N-1) * f r) = Real.log R := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), (Ico 1 R).indicator (fun r : ℝ => r⁻¹) r :=
        setIntegral_congr_fun measurableSet_Ioi heq
      _ = ∫ r in Ico (1 : ℝ) R, r⁻¹ := by
        have hsub : Ico (1 : ℝ) R ⊆ Ioi (0 : ℝ) := fun r hr => zero_lt_one.trans_le hr.1
        have hinter : Ioi (0 : ℝ) ∩ Ico 1 R = Ico 1 R := inter_eq_right.mpr hsub
        rw [setIntegral_indicator measurableSet_Ico, hinter]
      _ = ∫ r in (1 : ℝ)..R, r⁻¹ := by
        rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hR]
      _ = Real.log R := by rw [integral_inv_of_pos zero_lt_one hR0, div_one]
  have hannInt : (∫ y : Space N, f ‖y‖ ∂lebesgue N) =
      sphereCoefficient N * Real.log R := by
    rw [integral_fun_norm_addHaar (lebesgue N) f]
    simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, hscalar]
    rw [← mul_assoc, ← sphereCoefficient_eq_dimension_ballVolume hN]
  have h1I : Integrable ((Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)))
      (lebesgue N) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hi := decay_integrableOn_ball (N := N) (N : ℝ) R
  have hmajor : ∀ y : Space N,
      (Metric.ball 0 R).indicator (decay (N : ℝ)) y ≤
        (Metric.ball 0 1).indicator (fun _ => (1 : ℝ)) y + f ‖y‖ := by
    intro y
    by_cases hyR : y ∈ Metric.ball (0 : Space N) R
    · rw [indicator_of_mem hyR]
      by_cases hy1 : y ∈ Metric.ball (0 : Space N) 1
      · have hyf : ‖y‖ ∉ Ico (1 : ℝ) R := by
          intro h; exact (show ‖y‖ < 1 by simpa only [Metric.mem_ball, dist_zero_right] using hy1).not_ge h.1
        simpa only [indicator_of_mem hy1, f, indicator_of_notMem hyf, add_zero] using
          decay_le_one hNr.le y
      · have hyn : 1 ≤ ‖y‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hy1
        have hyf : ‖y‖ ∈ Ico (1 : ℝ) R :=
          ⟨hyn, by simpa only [Metric.mem_ball, dist_zero_right] using hyR⟩
        simp only [indicator_of_notMem hy1, f, indicator_of_mem hyf, zero_add]
        exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hyn)
          (by linarith) (neg_nonpos.mpr hNr.le)
    · rw [indicator_of_notMem hyR]
      have hleft : 0 ≤ (Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) y := by
        by_cases hy1 : y ∈ Metric.ball (0 : Space N) 1 <;> simp [hy1]
      have hright : 0 ≤ f ‖y‖ := by
        by_cases hyf : ‖y‖ ∈ Ico (1 : ℝ) R
        · simpa only [f, indicator_of_mem hyf] using Real.rpow_nonneg (norm_nonneg y) (-(N : ℝ))
        · simp only [f, indicator_of_notMem hyf, le_refl]
      exact add_nonneg hleft hright
  have hbound := integral_mono (hi.integrable_indicator measurableSet_ball) (h1I.add hann) hmajor
  have hsum : (∫ y, ((Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) +
      (fun y : Space N => f ‖y‖)) y ∂lebesgue N) = unitVolume N + sphereCoefficient N * Real.log R := by
    rw [integral_add' h1I hann, integral_indicator_const 1 measurableSet_ball, hannInt]
    simp only [smul_eq_mul, mul_one, unitVolume]
  change (∫ y, (Metric.ball (0 : Space N) R).indicator (decay (N : ℝ)) y ∂lebesgue N) ≤
    (∫ y, ((Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) +
      (fun y : Space N => f ‖y‖)) y ∂lebesgue N) at hbound
  rw [hsum, integral_indicator measurableSet_ball] at hbound
  have hlogs : Real.log R ≤ Real.log (2+R) :=
    Real.log_le_log hR0 (by linarith)
  have hlog2R : Real.log 2 ≤ Real.log (2+R) :=
    Real.log_le_log two_pos (by linarith)
  have hconst : unitVolume N ≤ unitVolume N / Real.log 2 * Real.log (2+R) := by
    have h := mul_le_mul_of_nonneg_left hlog2R (div_nonneg (unitVolume_pos N).le hlog2.le)
    simpa only [div_mul_cancel₀ _ hlog2.ne'] using h
  have hlast := mul_le_mul_of_nonneg_left hlogs (sphereCoefficient_pos hN).le
  refine ⟨hi, hbound.trans ?_⟩
  nlinarith

private theorem kernel_half_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {x y : Space N}
    (hy : 0 < ‖y‖) (hxy : 2*‖x‖ ≤ ‖y‖) :
    ‖rieszKernel N alpha (x-y)‖ ≤
      rieszConstant N alpha * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (alpha-(N : ℝ)) := by
  have htri : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
    calc
      ‖y‖ = ‖x-(x-y)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hhalf : ‖y‖/2 ≤ ‖x-y‖ := by linarith
  have hc : 0 ≤ rieszConstant N alpha := (rieszConstant_pos ha haN).le
  have hpow : (‖y‖/2) ^ (alpha-(N : ℝ)) =
      (2 : ℝ) ^ ((N : ℝ)-alpha) * ‖y‖ ^ (alpha-(N : ℝ)) := by
    rw [Real.div_rpow hy.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show -(alpha-(N : ℝ))=(N : ℝ)-alpha by ring]
    ring
  rw [norm_rieszKernel ha haN]
  calc
    _ ≤ rieszConstant N alpha * (‖y‖/2) ^ (alpha-(N : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hy) hhalf (sub_nonpos.mpr haN.le)) hc
    _ = rieszConstant N alpha * ((2 : ℝ) ^ ((N : ℝ)-alpha) *
        ‖y‖ ^ (alpha-(N : ℝ))) := by rw [hpow]
    _ ≤ _ := by
      have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (N : ℝ)-alpha ≤ N by linarith)
      have h : rieszConstant N alpha*((2 : ℝ) ^ ((N : ℝ)-alpha)*‖y‖ ^ (alpha-(N : ℝ))) ≤
          rieszConstant N alpha*((2 : ℝ) ^ (N : ℝ)*‖y‖ ^ (alpha-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hy.le (alpha-(N : ℝ)))) hc
      simpa only [mul_assoc] using h

/-- Four actual integrable majorants implement the literal source split. -/
private theorem large_row_bound {N : ℕ} (hN : 1 ≤ N) {alpha gamma M R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hag : alpha < gamma)
    (hM : 0 ≤ M) (hR : 1 ≤ R) {rho : Profile N}
    (hrho : AEStronglyMeasurable rho (lebesgue N))
    (hb : ∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ M*decay gamma y)
    (x : Space N) (hx : ‖x‖=2*R) :
    Integrable (fun y => rieszKernel N alpha (x-y)*rho y) (lebesgue N) ∧
      ‖densityPotential N alpha rho x‖ ≤ M *
        (rieszConstant N alpha * R ^ (alpha-(N : ℝ)) *
            (∫ y in Metric.ball (0 : Space N) R, decay gamma y ∂lebesgue N) +
          R ^ (alpha-gamma) * kernelMassOne N alpha +
          rieszConstant N alpha * R ^ (alpha-(N : ℝ)-gamma) *
            (4*R) ^ N * unitVolume N +
          rieszConstant N alpha * (2 : ℝ) ^ (N : ℝ) *
            (sphereCoefficient N/(gamma-alpha)) * (4*R) ^ (alpha-gamma)) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hg : 0 < gamma := ha.trans hag
  have hc : 0 ≤ rieszConstant N alpha := (rieszConstant_pos ha haN).le
  let A : Profile N := fun y =>
    (rieszConstant N alpha * R ^ (alpha-(N : ℝ)) * M) *
      (Metric.ball (0 : Space N) R).indicator (decay gamma) y
  let B : Profile N := fun y => M * R ^ (-gamma) * kernelCutoff N alpha R (x-y)
  let C : Profile N := fun y => (M * rieszConstant N alpha *
      R ^ (alpha-(N : ℝ)-gamma)) *
      (Metric.ball (0 : Space N) (4*R)).indicator (fun _ => (1 : ℝ)) y
  let D : Profile N := fun y => (M * rieszConstant N alpha * (2 : ℝ) ^ (N : ℝ)) *
    ((Metric.ball (0 : Space N) (4*R))ᶜ).indicator
      (fun y => ‖y‖ ^ (alpha-(N : ℝ)-gamma)) y
  have hAI : Integrable A (lebesgue N) :=
    ((decay_integrableOn_ball gamma R).integrable_indicator measurableSet_ball).const_mul _
  have hBI : Integrable B (lebesgue N) :=
    ((kernelCutoff_integrable hN ha haN R).comp_sub_left x).const_mul _
  have hCI : Integrable C (lebesgue N) :=
    ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball).const_mul _
  have htail := norm_power_tail_integral hN
    (show alpha-(N : ℝ)-gamma < -(N : ℝ) by linarith) (show 0 < 4*R by positivity)
  have hDI : Integrable D (lebesgue N) :=
    (htail.1.integrable_indicator measurableSet_ball.compl).const_mul _
  have hnonneg (y : Space N) : 0 ≤ A y ∧ 0 ≤ B y ∧ 0 ≤ C y ∧ 0 ≤ D y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_nonneg (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hR0.le _)) hM)
        (indicator_nonneg (fun z _ => (decay_pos gamma z).le) y)
    · exact mul_nonneg (mul_nonneg hM (Real.rpow_nonneg hR0.le _))
        (kernelCutoff_nonneg ha haN (x-y))
    · exact mul_nonneg (mul_nonneg (mul_nonneg hM hc) (Real.rpow_nonneg hR0.le _))
        (indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) y)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hM hc) (Real.rpow_nonneg (by norm_num) _))
        (indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) y)
  have hmajor : ∀ᵐ y ∂lebesgue N,
      ‖rieszKernel N alpha (x-y)*rho y‖ ≤ A y+B y+C y+D y := by
    filter_upwards [hb] with y hby
    rw [norm_mul]
    have hn := hnonneg y
    have htri : ‖x‖ ≤ ‖x-y‖+‖y‖ := by
      calc
        ‖x‖ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    by_cases hyA : y ∈ Metric.ball (0 : Space N) R
    · have hyr : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hyA
      have hz : R ≤ ‖x-y‖ := by rw [hx] at htri; linarith
      have hK : ‖rieszKernel N alpha (x-y)‖ ≤ rieszConstant N alpha*R ^ (alpha-(N : ℝ)) := by
        rw [norm_rieszKernel ha haN]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hR0 hz (sub_nonpos.mpr haN.le)) hc
      have hh := mul_le_mul hK hby (norm_nonneg _) (mul_nonneg hc (Real.rpow_nonneg hR0.le _))
      have hA : ‖rieszKernel N alpha (x-y)‖*‖rho y‖ ≤ A y := by
        simpa only [A, indicator_of_mem hyA, mul_assoc] using hh
      exact hA.trans (by linarith [hn.2.1, hn.2.2.1, hn.2.2.2])
    · have hyR : R ≤ ‖y‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hyA
      have hRho : ‖rho y‖ ≤ M*R ^ (-gamma) := hby.trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hR0 (by linarith : R ≤ 1+‖y‖) (neg_nonpos.mpr hg.le)) hM)
      by_cases hyB : x-y ∈ Metric.ball (0 : Space N) R
      · have hkn : ‖rieszKernel N alpha (x-y)‖=rieszKernel N alpha (x-y) :=
          Real.norm_of_nonneg (rieszKernel_nonneg ha haN _)
        have hB : ‖rieszKernel N alpha (x-y)‖*‖rho y‖ ≤ B y := by
          simpa only [B, kernelCutoff, indicator_of_mem hyB, hkn, mul_comm] using
            mul_le_mul_of_nonneg_left hRho (rieszKernel_nonneg ha haN (x-y))
        exact hB.trans (by linarith [hn.1, hn.2.2.1, hn.2.2.2])
      · have hz : R ≤ ‖x-y‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hyB
        by_cases hyC : y ∈ Metric.ball (0 : Space N) (4*R)
        · have hK : ‖rieszKernel N alpha (x-y)‖ ≤ rieszConstant N alpha*R ^ (alpha-(N : ℝ)) := by
            rw [norm_rieszKernel ha haN]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hR0 hz (sub_nonpos.mpr haN.le)) hc
          have hh := mul_le_mul hK hRho (norm_nonneg _) (mul_nonneg hc (Real.rpow_nonneg hR0.le _))
          have he : (rieszConstant N alpha*R ^ (alpha-(N : ℝ))) * (M*R ^ (-gamma)) =
              M*rieszConstant N alpha*R ^ (alpha-(N : ℝ)-gamma) := by
            calc
              _ = M*rieszConstant N alpha*(R ^ (alpha-(N : ℝ))*R ^ (-gamma)) := by ring
              _ = _ := by rw [← Real.rpow_add hR0] <;> ring
          rw [he] at hh
          have hC : ‖rieszKernel N alpha (x-y)‖*‖rho y‖ ≤ C y := by
            simpa only [C, indicator_of_mem hyC, mul_one] using hh
          exact hC.trans (by linarith [hn.1, hn.2.1, hn.2.2.2])
        · have hy4 : 4*R ≤ ‖y‖ := by
            simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hyC
          have hypos : 0 < ‖y‖ := (by positivity : 0 < 4*R).trans_le hy4
          have hK := kernel_half_norm_bound ha haN hypos (by rw [hx]; linarith)
          have hRho' : ‖rho y‖ ≤ M*‖y‖ ^ (-gamma) := hby.trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hypos (by linarith) (neg_nonpos.mpr hg.le)) hM)
          have hh := mul_le_mul hK hRho' (norm_nonneg _)
            (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (by norm_num) _))
              (Real.rpow_nonneg hypos.le _))
          have he : (rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*‖y‖ ^ (alpha-(N : ℝ))) *
              (M*‖y‖ ^ (-gamma)) =
              M*rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*‖y‖ ^ (alpha-(N : ℝ)-gamma) := by
            calc
              _ = (M*rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)) *
                  (‖y‖ ^ (alpha-(N : ℝ))*‖y‖ ^ (-gamma)) := by ring
              _ = _ := by rw [← Real.rpow_add hypos] <;> ring
          rw [he] at hh
          have hyD : y ∈ (Metric.ball (0 : Space N) (4*R))ᶜ := hyC
          have hD : ‖rieszKernel N alpha (x-y)‖*‖rho y‖ ≤ D y := by
            simpa only [D, indicator_of_mem hyD] using hh
          exact hD.trans (by linarith [hn.1, hn.2.1, hn.2.2.1])
  have hmeas : AEStronglyMeasurable (fun y => rieszKernel N alpha (x-y)*rho y) (lebesgue N) :=
    ((rieszKernel_measurable N alpha).comp
      ((measurable_const : Measurable (fun _ : Space N => x)).sub measurable_id)).aestronglyMeasurable.mul hrho
  have hmajorI := ((hAI.add hBI).add hCI).add hDI
  have hi : Integrable (fun y => rieszKernel N alpha (x-y)*rho y) (lebesgue N) :=
    hmajorI.mono' hmeas hmajor
  have hbound := norm_integral_le_of_norm_le hmajorI hmajor
  have hAint : (∫ y, A y ∂lebesgue N) = rieszConstant N alpha*R ^ (alpha-(N : ℝ))*M *
      (∫ y in Metric.ball (0 : Space N) R, decay gamma y ∂lebesgue N) := by
    rw [show A = fun y => (rieszConstant N alpha*R ^ (alpha-(N : ℝ))*M) *
        (Metric.ball (0 : Space N) R).indicator (decay gamma) y from rfl,
      integral_const_mul, integral_indicator measurableSet_ball]
  have hBint : (∫ y, B y ∂lebesgue N) = M*R ^ (alpha-gamma)*kernelMassOne N alpha := by
    rw [show B = fun y => (M*R ^ (-gamma))*kernelCutoff N alpha R (x-y) from rfl,
      integral_const_mul, integral_sub_left_eq_self (kernelCutoff N alpha R) (lebesgue N) x,
      kernelCutoff, integral_indicator measurableSet_ball, kernel_ball_integral_scale hR0]
    rw [← mul_assoc, mul_assoc M, ← Real.rpow_add hR0]
    congr 2
    ring
  have hCint : (∫ y, C y ∂lebesgue N) = M*rieszConstant N alpha*R ^ (alpha-(N : ℝ)-gamma)*
      ((4*R) ^ N*unitVolume N) := by
    rw [show C = fun y => (M*rieszConstant N alpha*R ^ (alpha-(N : ℝ)-gamma)) *
        (Metric.ball (0 : Space N) (4*R)).indicator (fun _ => (1 : ℝ)) y from rfl,
      integral_const_mul, integral_indicator_const 1 measurableSet_ball,
      CriticalProfile.ball_real_eq (show 0 < 4*R by positivity)]
    simp only [smul_eq_mul, mul_one]
  have hDint : (∫ y, D y ∂lebesgue N) =
      (M*rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)) *
        (sphereCoefficient N/(gamma-alpha)*(4*R) ^ (alpha-gamma)) := by
    rw [show D = fun y => (M*rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)) *
        ((Metric.ball (0 : Space N) (4*R))ᶜ).indicator
          (fun y => ‖y‖ ^ (alpha-(N : ℝ)-gamma)) y from rfl,
      integral_const_mul, integral_indicator measurableSet_ball.compl, htail.2]
    rw [show -(N : ℝ)-(alpha-(N : ℝ)-gamma)=gamma-alpha by ring,
      show (N : ℝ)+(alpha-(N : ℝ)-gamma)=alpha-gamma by ring]
  change ‖densityPotential N alpha rho x‖ ≤
    ∫ y, (((A+B)+C)+D) y ∂lebesgue N at hbound
  rw [integral_add' ((hAI.add hBI).add hCI) hDI,
    integral_add' (hAI.add hBI) hCI, integral_add' hAI hBI,
    hAint, hBint, hCint, hDint] at hbound
  refine ⟨hi, hbound.trans_eq ?_⟩
  ring

private theorem small_row_bound {N : ℕ} (hN : 1 ≤ N) {alpha gamma M : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hag : alpha < gamma)
    (hM : 0 ≤ M) {rho : Profile N}
    (hrho : AEStronglyMeasurable rho (lebesgue N))
    (hb : ∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ M*decay gamma y)
    (x : Space N) (hx : ‖x‖ ≤ 2) :
    Integrable (fun y => rieszKernel N alpha (x-y)*rho y) (lebesgue N) ∧
      ‖densityPotential N alpha rho x‖ ≤ M *
        (kernelMassOne N alpha + rieszConstant N alpha*(4 : ℝ) ^ N*unitVolume N +
          rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-alpha))) := by
  have hg : 0 < gamma := ha.trans hag
  have hc : 0 ≤ rieszConstant N alpha := (rieszConstant_pos ha haN).le
  let A : Profile N := fun y => M*kernelCutoff N alpha 1 (x-y)
  let B : Profile N := fun y => (M*rieszConstant N alpha) *
    (Metric.ball (0 : Space N) 4).indicator (fun _ => (1 : ℝ)) y
  let D : Profile N := fun y => (M*rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)) *
    ((Metric.ball (0 : Space N) 4)ᶜ).indicator
      (fun y => ‖y‖ ^ (alpha-(N : ℝ)-gamma)) y
  have hAI : Integrable A (lebesgue N) :=
    ((kernelCutoff_integrable hN ha haN 1).comp_sub_left x).const_mul M
  have hBI : Integrable B (lebesgue N) :=
    ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball).const_mul _
  have htail := norm_power_tail_integral hN
    (show alpha-(N : ℝ)-gamma < -(N : ℝ) by linarith) (by norm_num : (0 : ℝ) < 4)
  have hDI : Integrable D (lebesgue N) :=
    (htail.1.integrable_indicator measurableSet_ball.compl).const_mul _
  have hnonneg (y : Space N) : 0 ≤ A y ∧ 0 ≤ B y ∧ 0 ≤ D y := by
    refine ⟨?_, ?_, ?_⟩
    · exact mul_nonneg hM (kernelCutoff_nonneg ha haN _)
    · exact mul_nonneg (mul_nonneg hM hc)
        (indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) y)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hM hc) (Real.rpow_nonneg (by norm_num) _))
        (indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) y)
  have hmajor : ∀ᵐ y ∂lebesgue N, ‖rieszKernel N alpha (x-y)*rho y‖ ≤ A y+B y+D y := by
    filter_upwards [hb] with y hby
    rw [norm_mul]
    have hn := hnonneg y
    have hRho : ‖rho y‖ ≤ M := hby.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (decay_le_one hg.le y) hM)
    by_cases hyA : x-y ∈ Metric.ball (0 : Space N) 1
    · have hkn : ‖rieszKernel N alpha (x-y)‖=rieszKernel N alpha (x-y) :=
        Real.norm_of_nonneg (rieszKernel_nonneg ha haN _)
      have hA : ‖rieszKernel N alpha (x-y)‖*‖rho y‖ ≤ A y := by
        simpa only [A, kernelCutoff, indicator_of_mem hyA, hkn, mul_comm] using
          mul_le_mul_of_nonneg_left hRho (rieszKernel_nonneg ha haN (x-y))
      exact hA.trans (by linarith [hn.2.1, hn.2.2])
    · have hz : 1 ≤ ‖x-y‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hyA
      by_cases hyB : y ∈ Metric.ball (0 : Space N) 4
      · have hK : ‖rieszKernel N alpha (x-y)‖ ≤ rieszConstant N alpha := by
          rw [norm_rieszKernel ha haN]
          exact (mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hz (sub_nonpos.mpr haN.le)) hc).trans_eq (mul_one _)
        have hh := mul_le_mul hK hRho (norm_nonneg _) hc
        have hB : ‖rieszKernel N alpha (x-y)‖*‖rho y‖ ≤ B y := by
          simpa only [B, indicator_of_mem hyB, mul_one, one_mul, mul_comm] using hh
        exact hB.trans (by linarith [hn.1, hn.2.2])
      · have hy4 : 4 ≤ ‖y‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hyB
        have hypos : 0 < ‖y‖ := (by norm_num : (0 : ℝ) < 4).trans_le hy4
        have hK := kernel_half_norm_bound (x := x) (y := y) ha haN hypos (by linarith)
        have hRho' : ‖rho y‖ ≤ M*‖y‖ ^ (-gamma) := hby.trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hypos (by linarith) (neg_nonpos.mpr hg.le)) hM)
        have hh := mul_le_mul hK hRho' (norm_nonneg _)
          (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg hypos.le _))
        have he : (rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*‖y‖ ^ (alpha-(N : ℝ))) *
            (M*‖y‖ ^ (-gamma)) =
            M*rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*‖y‖ ^ (alpha-(N : ℝ)-gamma) := by
          calc
            _ = (M*rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)) *
                (‖y‖ ^ (alpha-(N : ℝ))*‖y‖ ^ (-gamma)) := by ring
            _ = _ := by rw [← Real.rpow_add hypos] <;> ring
        rw [he] at hh
        have hyD : y ∈ (Metric.ball (0 : Space N) 4)ᶜ := hyB
        have hD : ‖rieszKernel N alpha (x-y)‖*‖rho y‖ ≤ D y := by
          simpa only [D, indicator_of_mem hyD] using hh
        exact hD.trans (by linarith [hn.1, hn.2.1])
  have hmeas : AEStronglyMeasurable (fun y => rieszKernel N alpha (x-y)*rho y) (lebesgue N) :=
    ((rieszKernel_measurable N alpha).comp
      ((measurable_const : Measurable (fun _ : Space N => x)).sub measurable_id)).aestronglyMeasurable.mul hrho
  have hmajorI := (hAI.add hBI).add hDI
  have hi : Integrable (fun y => rieszKernel N alpha (x-y)*rho y) (lebesgue N) :=
    hmajorI.mono' hmeas hmajor
  have hbound := norm_integral_le_of_norm_le hmajorI hmajor
  have hAint : (∫ y, A y ∂lebesgue N) = M*kernelMassOne N alpha := by
    rw [show A = fun y => M*kernelCutoff N alpha 1 (x-y) from rfl,
      integral_const_mul, integral_sub_left_eq_self (kernelCutoff N alpha 1) (lebesgue N) x,
      kernelCutoff, integral_indicator measurableSet_ball]
    rfl
  have hBint : (∫ y, B y ∂lebesgue N) =
      M*rieszConstant N alpha*((4 : ℝ) ^ N*unitVolume N) := by
    rw [show B = fun y => (M*rieszConstant N alpha) *
        (Metric.ball (0 : Space N) 4).indicator (fun _ => (1 : ℝ)) y from rfl,
      integral_const_mul, integral_indicator_const 1 measurableSet_ball,
      CriticalProfile.ball_real_eq (by norm_num : (0 : ℝ) < 4)]
    simp only [smul_eq_mul, mul_one]
  have hDint : (∫ y, D y ∂lebesgue N) =
      (M*rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)) *
        (sphereCoefficient N/(gamma-alpha)*(4 : ℝ) ^ (alpha-gamma)) := by
    rw [show D = fun y => (M*rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)) *
        ((Metric.ball (0 : Space N) 4)ᶜ).indicator
          (fun y => ‖y‖ ^ (alpha-(N : ℝ)-gamma)) y from rfl,
      integral_const_mul, integral_indicator measurableSet_ball.compl, htail.2]
    rw [show -(N : ℝ)-(alpha-(N : ℝ)-gamma)=gamma-alpha by ring,
      show (N : ℝ)+(alpha-(N : ℝ)-gamma)=alpha-gamma by ring]
  change ‖densityPotential N alpha rho x‖ ≤ ∫ y, ((A+B)+D) y ∂lebesgue N at hbound
  rw [integral_add' (hAI.add hBI) hDI, integral_add' hAI hBI, hAint, hBint, hDint] at hbound
  have hpow : (4 : ℝ) ^ (alpha-gamma) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.mpr hag.le)
  have hcoef : 0 ≤ M*rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-alpha)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hM hc) (Real.rpow_nonneg (by norm_num) _))
      (div_nonneg (sphereCoefficient_pos hN).le (sub_pos.mpr hag).le)
  have hlast := mul_le_mul_of_nonneg_left hpow hcoef
  refine ⟨hi, hbound.trans ?_⟩
  nlinarith [hlast]

private theorem scaled_power_bound {N : ℕ} {e : ℝ} (he0 : e ≤ 0)
    (heN : -(N : ℝ) ≤ e) {x : Space N} (hx : 2 ≤ ‖x‖) :
    (‖x‖/2) ^ e ≤ (3 : ℝ) ^ (N : ℝ)*(1+‖x‖) ^ e := by
  have hs : 0 < (1+‖x‖)/3 := by positivity
  have hsR : (1+‖x‖)/3 ≤ ‖x‖/2 := by linarith
  calc
    _ ≤ ((1+‖x‖)/3) ^ e := Real.rpow_le_rpow_of_nonpos hs hsR he0
    _ = (1+‖x‖) ^ e*(3 : ℝ) ^ (-e) := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    _ ≤ _ := by
      have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (show -e ≤ N by linarith)
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1+‖x‖) e)

private theorem small_power_lower_bound {N : ℕ} {e : ℝ} (he0 : e ≤ 0)
    (heN : -(N : ℝ) ≤ e) {x : Space N} (hx : ‖x‖ ≤ 2) :
    1 ≤ (3 : ℝ) ^ (N : ℝ)*(1+‖x‖) ^ e := by
  have hb : 0 < 1+‖x‖ := by positivity
  have hmono : (3 : ℝ) ^ e ≤ (1+‖x‖) ^ e :=
    Real.rpow_le_rpow_of_nonpos hb (by linarith) he0
  have hexp : 1 ≤ (3 : ℝ) ^ ((N : ℝ)+e) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hcomb : (3 : ℝ) ^ (N : ℝ)*(3 : ℝ) ^ e = (3 : ℝ) ^ ((N : ℝ)+e) :=
    (Real.rpow_add (by norm_num : (0 : ℝ) < 3) _ _).symm
  rw [← hcomb] at hexp
  exact hexp.trans (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by norm_num) _))

private theorem coefficient_and_mass_bounds {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 0 < a) (hbN : b < (N : ℝ)) :
    ∃ G K : ℝ, 0 ≤ G ∧ 0 ≤ K ∧ ∀ alpha ∈ Icc a b,
      rieszConstant N alpha ≤ G ∧ kernelMassOne N alpha ≤ K := by
  have hcont : ContinuousOn (rieszConstant N) (Icc a b) := by
    intro alpha halpha
    exact (rieszConstant_differentiableAt (ha.trans_le halpha.1)
      (halpha.2.trans_lt hbN)).continuousAt.continuousWithinAt
  obtain ⟨G0, hG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let G : ℝ := max G0 0
  have hG : 0 ≤ G := le_max_right _ _
  let K : ℝ := G*sphereCoefficient N/a
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hG (sphereCoefficient_pos hN).le) ha.le
  refine ⟨G, K, hG, hK, ?_⟩
  intro alpha halpha
  have halpha0 : 0 < alpha := ha.trans_le halpha.1
  have halphaN : alpha < (N : ℝ) := halpha.2.trans_lt hbN
  have hc : rieszConstant N alpha ≤ G :=
    (le_abs_self _).trans ((show |rieszConstant N alpha| ≤ G0 from
      (by simpa only [Real.norm_eq_abs] using hG0 alpha halpha)).trans (le_max_left _ _))
  have heq : kernelMassOne N alpha = rieszConstant N alpha*sphereCoefficient N/alpha := by
    calc
      _ = ∫ z, rieszNearKernel N alpha z ∂lebesgue N := by
        rw [rieszNearKernel, integral_indicator measurableSet_ball]
        rfl
      _ = kernelMassFactor N alpha := rieszNear_integral hN halpha0 halphaN
      _ = _ := kernelMassFactor_eq_rieszConstant hN halpha0
  refine ⟨hc, ?_⟩
  rw [heq]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sphereCoefficient_pos hN).le) halpha0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hG (sphereCoefficient_pos hN).le) ha halpha.1)

/-- The driver uses only the actual mass of the fixed envelope. Both public
cases below supply that mass estimate from the proved spatial integrals. -/
private theorem uniform_row_driver {N : ℕ} (hN : 1 ≤ N)
    {a b gamma J : ℝ} (ha : 0 < a) (hbN : b < (N : ℝ))
    (hbgamma : b < gamma) (hJ : 0 ≤ J) (growth : ℝ → ℝ)
    (hgrowth : ∀ R : ℝ, 1 ≤ R → 1 ≤ growth R)
    (hmass : ∀ R : ℝ, 1 ≤ R →
      (∫ y in Metric.ball (0 : Space N) R, decay gamma y ∂lebesgue N) ≤
        J*R ^ ((N : ℝ)-gamma)*growth R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ alpha ∈ Icc a b, ∀ M : ℝ, 0 ≤ M →
      ∀ rho : Profile N, AEStronglyMeasurable rho (lebesgue N) →
        (∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ M*decay gamma y) → ∀ x : Space N,
          Integrable (fun y => rieszKernel N alpha (x-y)*rho y) (lebesgue N) ∧
          (2 ≤ ‖x‖ → ‖densityPotential N alpha rho x‖ ≤
            M*L*(‖x‖/2) ^ (alpha-gamma)*growth (‖x‖/2)) ∧
          (‖x‖ ≤ 2 → ‖densityPotential N alpha rho x‖ ≤ M*L) := by
  obtain ⟨G, K, hG, hK, hcoef⟩ := coefficient_and_mass_bounds hN ha hbN
  have hden : 0 < gamma-b := sub_pos.mpr hbgamma
  let S : ℝ := K + G*(4 : ℝ) ^ N*unitVolume N +
    G*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-b))
  have hvol : 0 ≤ unitVolume N := (unitVolume_pos N).le
  have hsphere : 0 ≤ sphereCoefficient N := (sphereCoefficient_pos hN).le
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  let L : ℝ := G*J+S
  have hL : 0 ≤ L := add_nonneg (mul_nonneg hG hJ) hS
  have hSL : S ≤ L := le_add_of_nonneg_left (mul_nonneg hG hJ)
  refine ⟨L, hL, ?_⟩
  intro alpha halpha M hM rho hrho hb x
  have halpha0 : 0 < alpha := ha.trans_le halpha.1
  have halphaN : alpha < (N : ℝ) := halpha.2.trans_lt hbN
  have hag : alpha < gamma := halpha.2.trans_lt hbgamma
  have hc0 : 0 ≤ rieszConstant N alpha := (rieszConstant_pos halpha0 halphaN).le
  have hc : rieszConstant N alpha ≤ G := (hcoef alpha halpha).1
  have hk : kernelMassOne N alpha ≤ K := (hcoef alpha halpha).2
  have hdiv : sphereCoefficient N/(gamma-alpha) ≤ sphereCoefficient N/(gamma-b) :=
    div_le_div_of_nonneg_left (sphereCoefficient_pos hN).le hden
      (sub_le_sub_left halpha.2 _)
  have hsmall : ‖x‖ ≤ 2 →
      Integrable (fun y => rieszKernel N alpha (x-y)*rho y) (lebesgue N) ∧
        ‖densityPotential N alpha rho x‖ ≤ M*L := by
    intro hx
    obtain ⟨hi, hbound⟩ := small_row_bound hN halpha0 halphaN hag hM hrho hb x hx
    have hbulk : rieszConstant N alpha*(4 : ℝ) ^ N*unitVolume N ≤
        G*(4 : ℝ) ^ N*unitVolume N := by gcongr
    have htail : rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-alpha)) ≤
        G*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-b)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by norm_num) _)) hdiv
        (div_nonneg (sphereCoefficient_pos hN).le (sub_pos.mpr hag).le)
        (mul_nonneg hG (Real.rpow_nonneg (by norm_num) _))
    refine ⟨hi, hbound.trans (mul_le_mul_of_nonneg_left ?_ hM)⟩
    exact (show kernelMassOne N alpha + rieszConstant N alpha*(4 : ℝ) ^ N*unitVolume N +
        rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-alpha)) ≤ S by
      exact add_le_add (add_le_add hk hbulk) htail).trans hSL
  have hlarge : 2 ≤ ‖x‖ →
      Integrable (fun y => rieszKernel N alpha (x-y)*rho y) (lebesgue N) ∧
        ‖densityPotential N alpha rho x‖ ≤
          M*L*(‖x‖/2) ^ (alpha-gamma)*growth (‖x‖/2) := by
    intro hx
    let R : ℝ := ‖x‖/2
    have hR : 1 ≤ R := by dsimp only [R]; linarith
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hxR : ‖x‖=2*R := by dsimp only [R]; ring
    obtain ⟨hi, hbound⟩ := large_row_bound hN halpha0 halphaN hag hM hR hrho hb x hxR
    have hg0 : 0 ≤ growth R := zero_le_one.trans (hgrowth R hR)
    have hpow0 : 0 ≤ R ^ (alpha-gamma) := Real.rpow_nonneg hR0.le _
    have h1 : rieszConstant N alpha*R ^ (alpha-(N : ℝ)) *
        (∫ y in Metric.ball (0 : Space N) R, decay gamma y ∂lebesgue N) ≤
          G*J*R ^ (alpha-gamma)*growth R := by
      calc
        _ ≤ rieszConstant N alpha*R ^ (alpha-(N : ℝ)) *
            (J*R ^ ((N : ℝ)-gamma)*growth R) :=
          mul_le_mul_of_nonneg_left (hmass R hR) (mul_nonneg hc0 (Real.rpow_nonneg hR0.le _))
        _ = rieszConstant N alpha*J*R ^ (alpha-gamma)*growth R := by
          have hp : R ^ (alpha-(N : ℝ))*R ^ ((N : ℝ)-gamma)=R ^ (alpha-gamma) := by
            rw [← Real.rpow_add hR0]; congr 1; ring
          calc
            _ = rieszConstant N alpha*J*(R ^ (alpha-(N : ℝ))*R ^ ((N : ℝ)-gamma))*growth R := by ring
            _ = _ := by rw [hp]
        _ ≤ _ := by gcongr
    have h2 : R ^ (alpha-gamma)*kernelMassOne N alpha ≤ K*R ^ (alpha-gamma) := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hk hpow0
    have h3 : rieszConstant N alpha*R ^ (alpha-(N : ℝ)-gamma)*(4*R) ^ N*unitVolume N ≤
        (G*(4 : ℝ) ^ N*unitVolume N)*R ^ (alpha-gamma) := by
      have hp : R ^ (alpha-(N : ℝ)-gamma)*R ^ N=R ^ (alpha-gamma) := by
        rw [← Real.rpow_natCast R N, ← Real.rpow_add hR0]; congr 1; ring
      calc
        _ = rieszConstant N alpha*(4 : ℝ) ^ N*unitVolume N *
            (R ^ (alpha-(N : ℝ)-gamma)*R ^ N) := by rw [mul_pow]; ring
        _ = (rieszConstant N alpha*(4 : ℝ) ^ N*unitVolume N)*R ^ (alpha-gamma) := by rw [hp]
        _ ≤ _ := by gcongr
    have h4 : rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-alpha))*
        (4*R) ^ (alpha-gamma) ≤
        (G*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-b)))*R ^ (alpha-gamma) := by
      have hcp : rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-alpha)) ≤
          G*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-b)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (N : ℝ))) hdiv
          (div_nonneg (sphereCoefficient_pos hN).le (sub_pos.mpr hag).le)
          (mul_nonneg hG (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (N : ℝ)))
      exact mul_le_mul hcp
        (Real.rpow_le_rpow_of_nonpos hR0 (by linarith) (sub_nonpos.mpr hag.le))
        (Real.rpow_nonneg (show 0 ≤ 4*R by positivity) (alpha-gamma))
        (mul_nonneg (mul_nonneg hG (Real.rpow_nonneg (by norm_num) _))
          (div_nonneg (sphereCoefficient_pos hN).le hden.le))
    have hrest := add_le_add (add_le_add h2 h3) h4
    have hrest' : R ^ (alpha-gamma)*kernelMassOne N alpha +
        rieszConstant N alpha*R ^ (alpha-(N : ℝ)-gamma)*(4*R) ^ N*unitVolume N +
        rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-alpha))*
          (4*R) ^ (alpha-gamma) ≤ S*R ^ (alpha-gamma)*growth R := by
      calc
        _ ≤ S*R ^ (alpha-gamma) := hrest.trans_eq (by dsimp only [S]; ring)
        _ ≤ _ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hgrowth R hR) (mul_nonneg hS hpow0)
    have htotal : rieszConstant N alpha*R ^ (alpha-(N : ℝ)) *
        (∫ y in Metric.ball (0 : Space N) R, decay gamma y ∂lebesgue N) +
        R ^ (alpha-gamma)*kernelMassOne N alpha +
        rieszConstant N alpha*R ^ (alpha-(N : ℝ)-gamma)*(4*R) ^ N*unitVolume N +
        rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-alpha))*
          (4*R) ^ (alpha-gamma) ≤ L*R ^ (alpha-gamma)*growth R := by
      calc
        _ = rieszConstant N alpha*R ^ (alpha-(N : ℝ)) *
            (∫ y in Metric.ball (0 : Space N) R, decay gamma y ∂lebesgue N) +
            (R ^ (alpha-gamma)*kernelMassOne N alpha +
              rieszConstant N alpha*R ^ (alpha-(N : ℝ)-gamma)*(4*R) ^ N*unitVolume N +
              rieszConstant N alpha*(2 : ℝ) ^ (N : ℝ)*(sphereCoefficient N/(gamma-alpha))*
                (4*R) ^ (alpha-gamma)) := by ring
        _ ≤ G*J*R ^ (alpha-gamma)*growth R + S*R ^ (alpha-gamma)*growth R := add_le_add h1 hrest'
        _ = _ := by dsimp only [L]; ring
    refine ⟨hi, ?_⟩
    exact (hbound.trans (mul_le_mul_of_nonneg_left htotal hM)).trans_eq (by ring)
  by_cases hx : 2 ≤ ‖x‖
  · exact ⟨(hlarge hx).1, fun _ => (hlarge hx).2, fun hxs => (hsmall hxs).2⟩
  · have hxs : ‖x‖ ≤ 2 := (lt_of_not_ge hx).le
    exact ⟨(hsmall hxs).1, fun hxl => False.elim (hx hxl), fun _ => (hsmall hxs).2⟩

/-- Exact below-N rate for signed measurable densities and an AE envelope. -/
theorem densityPotential_uniform_subcritical_decay {N : ℕ} (hN : 1 ≤ N)
    {a b gamma : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbgamma : b < gamma) (hgammaN : gamma < (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha ∈ Icc a b,
      ∀ M : ℝ, 0 ≤ M → ∀ rho : Profile N,
        AEStronglyMeasurable rho (lebesgue N) →
        (∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ M * decay gamma y) →
        ∀ x : Space N,
          Integrable (fun y => rieszKernel N alpha (x-y) * rho y) (lebesgue N) ∧
          ‖densityPotential N alpha rho x‖ ≤
            M * C * (1+‖x‖) ^ (alpha-gamma) := by
  have hg : 0 < gamma := (ha.trans_le hab).trans hbgamma
  obtain ⟨J, hJ, hmass⟩ := decay_truncated_power_bound hN hg hgammaN
  obtain ⟨L, hL, hrow⟩ := uniform_row_driver hN ha (hbgamma.trans hgammaN) hbgamma hJ
    (fun _ => (1 : ℝ)) (fun _ _ => le_rfl)
    (fun R hR => by simpa only [mul_one] using (hmass R hR).2)
  refine ⟨(3 : ℝ) ^ (N : ℝ)*L, mul_nonneg (Real.rpow_nonneg (by norm_num) _) hL, ?_⟩
  intro alpha halpha M hM rho hrho hb x
  obtain ⟨hi, hlarge, hsmall⟩ := hrow alpha halpha M hM rho hrho hb x
  have he0 : alpha-gamma ≤ 0 := sub_nonpos.mpr (halpha.2.trans hbgamma.le)
  have heN : -(N : ℝ) ≤ alpha-gamma := by linarith [ha.trans_le halpha.1]
  refine ⟨hi, ?_⟩
  by_cases hx : 2 ≤ ‖x‖
  · have hs := scaled_power_bound he0 heN hx
    have h := mul_le_mul_of_nonneg_left hs (mul_nonneg hM hL)
    exact (show ‖densityPotential N alpha rho x‖ ≤ M*L*(‖x‖/2) ^ (alpha-gamma) by
      simpa only [mul_one] using hlarge hx).trans (h.trans_eq (by ring))
  · have hxs : ‖x‖ ≤ 2 := (lt_of_not_ge hx).le
    have hs := small_power_lower_bound he0 heN hxs
    have h := mul_le_mul_of_nonneg_left hs (mul_nonneg hM hL)
    calc
      ‖densityPotential N alpha rho x‖ ≤ M*L := hsmall hxs
      _ ≤ M*L*((3 : ℝ) ^ (N : ℝ)*(1+‖x‖) ^ (alpha-gamma)) := by
        simpa only [mul_one] using h
      _ = M*((3 : ℝ) ^ (N : ℝ)*L)*(1+‖x‖) ^ (alpha-gamma) := by ring

/-- Exactly gamma=N retains the literal source logarithm. -/
theorem densityPotential_uniform_log_decay {N : ℕ} (hN : 1 ≤ N)
    {a b : ℝ} (ha : 0 < a) (hbN : b < (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha ∈ Icc a b,
      ∀ M : ℝ, 0 ≤ M → ∀ rho : Profile N,
        AEStronglyMeasurable rho (lebesgue N) →
        (∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ M * decay (N : ℝ) y) →
        ∀ x : Space N,
          Integrable (fun y => rieszKernel N alpha (x-y) * rho y) (lebesgue N) ∧
          ‖densityPotential N alpha rho x‖ ≤
            M * C * (1+‖x‖) ^ (alpha-(N : ℝ)) * Real.log (2+‖x‖) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨J0, hJ0, hmass⟩ := decay_truncated_log_bound hN
  let growth : ℝ → ℝ := fun R => Real.log (2+R)/Real.log 2
  have hgrowth : ∀ R : ℝ, 1 ≤ R → 1 ≤ growth R := by
    intro R hR
    exact (le_div_iff₀ hlog2).2
      (by simpa only [one_mul] using Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2+R))
  obtain ⟨L, hL, hrow⟩ := uniform_row_driver hN ha hbN hbN
    (mul_nonneg hJ0 hlog2.le) growth hgrowth (fun R hR => by
      have h := (hmass R hR).2
      have hright : (J0*Real.log 2)*R ^ ((N : ℝ)-(N : ℝ))*growth R = J0*Real.log (2+R) := by
        simp only [sub_self, Real.rpow_zero, mul_one, growth]
        field_simp [hlog2.ne'] <;> ring
      simpa only [hright] using h)
  refine ⟨(3 : ℝ) ^ (N : ℝ)*L/Real.log 2,
    div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hL) hlog2.le, ?_⟩
  intro alpha halpha M hM rho hrho hb x
  obtain ⟨hi, hlarge, hsmall⟩ := hrow alpha halpha M hM rho hrho hb x
  have he0 : alpha-(N : ℝ) ≤ 0 := sub_nonpos.mpr (halpha.2.trans hbN.le)
  have heN : -(N : ℝ) ≤ alpha-(N : ℝ) := by linarith [ha.trans_le halpha.1]
  have hlogx : 0 < Real.log (2+‖x‖) := Real.log_pos (by linarith [norm_nonneg x])
  have hlog2x : Real.log 2 ≤ Real.log (2+‖x‖) := Real.log_le_log two_pos (by linarith [norm_nonneg x])
  have hgx : 1 ≤ growth ‖x‖ := (le_div_iff₀ hlog2).2 (by simpa only [one_mul] using hlog2x)
  refine ⟨hi, ?_⟩
  by_cases hx : 2 ≤ ‖x‖
  · have hscale := scaled_power_bound he0 heN hx
    have hgscale : growth (‖x‖/2) ≤ growth ‖x‖ :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by linarith [norm_nonneg x])) hlog2.le
    have h := mul_le_mul hscale hgscale
      (zero_le_one.trans (hgrowth (‖x‖/2) (by linarith)))
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
    have hbound := mul_le_mul_of_nonneg_left h (mul_nonneg hM hL)
    calc
      ‖densityPotential N alpha rho x‖ ≤
          M*L*(‖x‖/2) ^ (alpha-(N : ℝ))*growth (‖x‖/2) := hlarge hx
      _ = M*L*((‖x‖/2) ^ (alpha-(N : ℝ))*growth (‖x‖/2)) := by ring
      _ ≤ M*L*((3 : ℝ) ^ (N : ℝ)*(1+‖x‖) ^ (alpha-(N : ℝ))*growth ‖x‖) := hbound
      _ = M*((3 : ℝ) ^ (N : ℝ)*L/Real.log 2)*(1+‖x‖) ^ (alpha-(N : ℝ))*
          Real.log (2+‖x‖) := by dsimp only [growth]; ring
  · have hxs : ‖x‖ ≤ 2 := (lt_of_not_ge hx).le
    have hscale := small_power_lower_bound he0 heN hxs
    have h := mul_le_mul hscale hgx zero_le_one
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
    have hbound := mul_le_mul_of_nonneg_left h (mul_nonneg hM hL)
    calc
      ‖densityPotential N alpha rho x‖ ≤ M*L := hsmall hxs
      _ ≤ M*L*((3 : ℝ) ^ (N : ℝ)*(1+‖x‖) ^ (alpha-(N : ℝ))*growth ‖x‖) := by
        simpa only [mul_one] using hbound
      _ = M*((3 : ℝ) ^ (N : ℝ)*L/Real.log 2)*(1+‖x‖) ^ (alpha-(N : ℝ))*
          Real.log (2+‖x‖) := by dsimp only [growth]; ring

/-- Above N is unchanged frozen decay, with only representative transport. -/
theorem densityPotential_uniform_supercritical_decay_ae {N : ℕ} (hN : 1 ≤ N)
    {a b gamma : ℝ} (ha : 0 < a) (hbN : b < (N : ℝ))
    (hNgamma : (N : ℝ) < gamma) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha ∈ Icc a b,
      ∀ M : ℝ, 0 ≤ M → ∀ rho : Profile N,
        AEStronglyMeasurable rho (lebesgue N) →
        (∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ M * decay gamma y) →
        ∀ x : Space N,
          Integrable (fun y => rieszKernel N alpha (x-y) * rho y) (lebesgue N) ∧
          ‖densityPotential N alpha rho x‖ ≤
            M * C * (1+‖x‖) ^ (alpha-(N : ℝ)) := by
  classical
  obtain ⟨C, hC, hrow⟩ := densityPotential_uniform_decay hN ha hbN hNgamma
  refine ⟨C, hC, ?_⟩
  intro alpha halpha M hM rho hrho hb x
  let rhoc : Profile N := fun y => if ‖rho y‖ ≤ M*decay gamma y then rho y else 0
  have hae : rhoc =ᵐ[lebesgue N] rho := by
    filter_upwards [hb] with y hy
    simp only [rhoc, if_pos hy]
  have hmc : AEStronglyMeasurable rhoc (lebesgue N) := hrho.congr hae.symm
  have hbc : ∀ y : Space N, ‖rhoc y‖ ≤ M*decay gamma y := by
    intro y
    by_cases hy : ‖rho y‖ ≤ M*decay gamma y
    · simpa only [rhoc, if_pos hy] using hy
    · simpa only [rhoc, if_neg hy, norm_zero] using mul_nonneg hM (decay_pos gamma y).le
  obtain ⟨hi, hbound⟩ := hrow alpha halpha M hM rhoc hmc hbc x
  have heq : (fun y => rieszKernel N alpha (x-y)*rhoc y) =ᵐ[lebesgue N]
      (fun y => rieszKernel N alpha (x-y)*rho y) := by
    filter_upwards [hae] with y hy
    rw [hy]
  have hpoteq : densityPotential N alpha rhoc x=densityPotential N alpha rho x :=
    integral_congr_ae heq
  rw [hpoteq] at hbound
  exact ⟨hi.congr heq, hbound⟩

end TfcTf000.NearNewtonPowerConvolution
