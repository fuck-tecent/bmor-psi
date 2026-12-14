import Conjectures.Tfc.Tf006.P2FractionalEnergyLocal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual spatial far tail of the original weighted extension energy

F044 / TF006. A compact source gives an actual uniform positive-height
gradient tail. The exact norm-power tail is integrable by the proved Haar
polar formula, including N=1. The original hypotheses imply
2*alpha < N+2; hence the squared tail integrates in space and its boundary
weight integrates over (0,1]. This completes only the near-height part.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def energySpatialTailCoefficient (N : ℕ) (alpha : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) *
    (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1)

/-- Genuine spatial tail integrability for the exact arbitrary real power. -/
theorem norm_rpow_spatial_tail_integrable {N : ℕ} (hN : 1 ≤ N) {e R : ℝ}
    (hR : 0 < R) (he : (N : ℝ) + e < 0) :
    IntegrableOn (fun x : Space N => ‖x‖ ^ e)
      (Metric.closedBall (0 : Space N) R)ᶜ (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : ℝ → ℝ := (Ioi R).indicator (fun r : ℝ => r ^ e)
  have hexp : (N : ℝ) - 1 + e < -1 := by linarith
  have htail : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1 + e)) (Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt hexp hR
  have hscalar : Integrable ((Ioi R).indicator
      (fun r : ℝ => r ^ ((N : ℝ) - 1 + e))) volume :=
    htail.integrable_indicator measurableSet_Ioi
  have hweighted : IntegrableOn (fun r : ℝ => r ^ (N - 1) * f r) (Ioi 0) volume := by
    apply hscalar.integrableOn.congr_fun _ measurableSet_Ioi
    intro r hr
    by_cases hrR : r ∈ Ioi R
    · simp only [f, indicator_of_mem hrR]
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_add (mem_Ioi.mp hr)]
    · simp only [f, indicator_of_notMem hrR, mul_zero]
  have hradial : Integrable (fun x : Space N => f ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).2
      (by simpa [Space, smul_eq_mul] using hweighted)
  apply (integrable_indicator_iff measurableSet_closedBall.compl).1
  apply hradial.congr
  filter_upwards [] with x
  by_cases hx : x ∈ (Metric.closedBall (0 : Space N) R)ᶜ
  · have hxR : ‖x‖ ∈ Ioi R := by
      simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_Ioi] using hx
    simp only [f, indicator_of_mem hxR, indicator_of_mem hx]
  · have hxR : ‖x‖ ∉ Ioi R := by
      simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_Ioi] using hx
    simp only [f, indicator_of_notMem hxR, indicator_of_notMem hx]

private theorem rieszGradientEnvelope_source_tail {N : ℕ} {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hR : 0 < R)
    (x z : Space N) (hx : 2 * R ≤ ‖x‖) (hz : ‖z‖ < R) {y : ℝ} (hy : 0 < y) :
    rieszGradientEnvelope N alpha (x - z) y ≤
      energySpatialTailCoefficient N alpha * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hhpos : 0 < ‖x‖ / 2 := half_pos hxpos
  have hdist : ‖x‖ / 2 ≤ ‖x - z‖ := by
    have h := norm_sub_norm_le x z
    linarith
  have hbase : (‖x‖ / 2) ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 :=
    (pow_le_pow_left₀ hhpos.le hdist 2).trans (le_add_of_nonneg_right (sq_nonneg y))
  have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hhpos) hbase
    (by linarith : (alpha - (N : ℝ) - 1) / 2 ≤ 0)
  have heq : ((‖x‖ / 2) ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2) =
      (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1) * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
    rw [← Real.rpow_natCast (‖x‖ / 2) 2, ← Real.rpow_mul hhpos.le]
    have he : (2 : ℝ) * ((alpha - (N : ℝ) - 1) / 2) = alpha - (N : ℝ) - 1 := by ring
    norm_num only [Nat.cast_ofNat]
    rw [he]
    have hh : ‖x‖ / 2 = (1 / 2 : ℝ) * ‖x‖ := by ring
    rw [hh, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg x)]
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  unfold rieszGradientEnvelope energySpatialTailCoefficient
  exact (mul_le_mul_of_nonneg_left (hpow.trans_eq heq) hc).trans_eq (by ring)

/-- Both literal derivatives have the same compact-source spatial decay for every y>0. -/
theorem rieszExtension_gradient_spatial_tail_bound {N : ℕ} {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hR : 0 < R)
    (hsupp : ∀ z : Space N, R ≤ ‖z‖ → rho z = 0)
    (x : Space N) (hx : 2 * R ≤ ‖x‖) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun z : Space N => rieszExtension alpha rho z y) x‖ ≤
        energySpatialTailCoefficient N alpha * (∫ z, ‖rho z‖ ∂lebesgue N) *
          ‖x‖ ^ (alpha - (N : ℝ) - 1) ∧
    ‖deriv (fun t : ℝ => rieszExtension alpha rho x t) y‖ ≤
        energySpatialTailCoefficient N alpha * (∫ z, ‖rho z‖ ∂lebesgue N) *
          ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  let C : ℝ := energySpatialTailCoefficient N alpha * ‖x‖ ^ (alpha - (N : ℝ) - 1)
  have hmajor : Integrable (fun z : Space N => C * ‖rho z‖) (lebesgue N) :=
    hrho.norm.const_mul C
  have hG := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hD := (rieszExtension_hasDerivAt_height ha haN hrho x hy).1
  have henv (z : Space N) (hz : rho z ≠ 0) :
      rieszGradientEnvelope N alpha (x - z) y ≤ C := by
    have hzR : ‖z‖ < R := lt_of_not_ge fun hzR => hz (hsupp z hzR)
    exact rieszGradientEnvelope_source_tail ha haN hR x z hx hzR hy
  constructor
  · rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * ‖rho z‖ ∂lebesgue N := by
        apply integral_mono_ae hG.norm hmajor
        apply Eventually.of_forall
        intro z
        change ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ≤ C * ‖rho z‖
        by_cases hz : rho z = 0
        · simp only [hz, zero_smul, norm_zero, mul_zero, le_refl]
        · rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy).trans (henv z hz))
            (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; dsimp only [C]; ring
  · rw [rieszExtension_deriv_height ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * ‖rho z‖ ∂lebesgue N := by
        apply integral_mono_ae hD.norm hmajor
        apply Eventually.of_forall
        intro z
        change ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ≤ C * ‖rho z‖
        by_cases hz : rho z = 0
        · simp only [hz, mul_zero, norm_zero, le_refl]
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            ((extendedRieszHeightDerivative_energy_bound ha haN (x - z) hy).trans (henv z hz))
            (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; dsimp only [C]; ring

/-- The true original compact source discharges the far-space assumptions. -/
theorem ground_weightedGradientEnergy_near_compl_closedBall_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ L : ℝ, 0 < L ∧
      Integrable
        (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
        (((lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) L)ᶜ).prod
          (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let R : ℝ := |w.supportRadius| + 1
  let L : ℝ := 2 * R
  let e : ℝ := params.alpha - (params.N : ℝ) - 1
  let C : ℝ := energySpatialTailCoefficient params.N params.alpha *
    (∫ z, ‖plasmaDensity (params := params) w z‖ ∂lebesgue params.N)
  let mu : Measure (Space params.N) :=
    (lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) L)ᶜ
  have hR : 0 < R := by dsimp only [R]; linarith [abs_nonneg w.supportRadius]
  have hL : 0 < L := by dsimp only [L]; positivity
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have ha2 : params.alpha < 2 := hp.2.2.1
  have he : (params.N : ℝ) + 2 * e < 0 := by dsimp only [e]; linarith
  have hX := (norm_rpow_spatial_tail_integrable hp.1 hL he).const_mul (2 * C ^ 2)
  have hY : IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith : -1 < 1 - params.alpha)).1
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu mu
    (T := Ioc (0 : ℝ) 1) measurableSet_Ioc (fun y hy => (mem_Ioc.mp hy).1)
  have hAE_X : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.1 ∈ (Metric.closedBall (0 : Space params.N) L)ᶜ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_closedBall.compl.preimage measurable_fst)).2 (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
      exact Eventually.of_forall fun _ => hx)
  have hAE_Y : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
  refine ⟨L, hL, ?_⟩
  apply (hX.mul_prod hY).mono' hM
  filter_upwards [hAE_X, hAE_Y] with p hx hy
  have hypos : 0 < p.2 := (mem_Ioc.mp hy).1
  have hxnorm : L < ‖p.1‖ := by
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have hsupp : ∀ z : Space params.N, R ≤ ‖z‖ → plasmaDensity (params := params) w z = 0 := by
    intro z hz
    apply plasmaDensity_zero_exterior w
    have hw := le_abs_self w.supportRadius
    dsimp only [R] at hz
    linarith
  have h := rieszExtension_gradient_spatial_tail_bound ha haN
    (plasmaDensity_integrable w hu hp.p_eq_two) hR hsupp p.1 hxnorm.le hypos
  have hG := pow_le_pow_left₀ (norm_nonneg _) h.1 2
  have hD := pow_le_pow_left₀ (norm_nonneg _) h.2 2
  have hpow : (C * ‖p.1‖ ^ e) ^ 2 = C ^ 2 * ‖p.1‖ ^ (2 * e) := by
    rw [mul_pow, ← Real.rpow_natCast (‖p.1‖ ^ e) 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha (plasmaDensity (params := params) w) p.1 hypos)]
  change p.2 ^ (1 - params.alpha) *
    (‖fderiv ℝ (fun z : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) z p.2) p.1‖ ^ 2 +
      ‖deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) p.1 t) p.2‖ ^ 2) ≤
    (2 * C ^ 2 * ‖p.1‖ ^ (2 * e)) * p.2 ^ (1 - params.alpha)
  have hs := mul_le_mul_of_nonneg_left (add_le_add hG hD)
    (Real.rpow_nonneg hypos.le (1 - params.alpha))
  change _ ≤ p.2 ^ (1 - params.alpha) * ((C * ‖p.1‖ ^ e) ^ 2 + (C * ‖p.1‖ ^ e) ^ 2) at hs
  rw [hpow] at hs
  exact hs.trans_eq (by ring)

/-- Full space, but still only 0<y<=1: no large-height energy is inferred. -/
theorem ground_weightedGradientEnergy_near_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      ((lebesgue params.N).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  obtain ⟨L, hL, hfar⟩ := ground_weightedGradientEnergy_near_compl_closedBall_integrable hp w hu
  have hnear := ground_weightedGradientEnergy_near_closedBall_integrable hp w hu L
  have hsum := hnear.add_measure hfar
  rw [← Measure.add_prod, Measure.restrict_add_restrict_compl measurableSet_closedBall] at hsum
  exact hsum

end TfcTf000.P2Fractional
