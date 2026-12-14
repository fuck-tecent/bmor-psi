import Conjectures.Tfc.Tf006.P2FractionalComparisonHamiltonian
import Conjectures.Tfc.Tf006.P2FractionalComparisonRayEnergy
import Conjectures.Tfc.Tf006.P2FractionalGroundPotential
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual original comparison radial energy and Hamiltonian integrability

F044 / TF006, source Section6. The original full weighted gradient energy
and the true fixed-unit-ray comparison control give whole-space radial
Hamiltonian L1. The local term has derived compact support because both
original potentials are below their actual exterior threshold. Haar
radial integrability is then used with the original N>=1 hypothesis.
No H1, radial infinity limit, endpoint value, or new ground premise is used.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

/-- Both original exterior thresholds give actual local-product compact support on each unit ray. -/
theorem ground_plasmaComparisonLocalTerm_eq_zero_outside {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : ℝ, L ≤ r →
      plasmaComparisonLocalTerm params u v (r • theta) = 0 := by
  let mu := centerMatchingDilation params u v
  let L := max (max (w.supportRadius / mu) z.supportRadius) 0 + 1
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hlambda : 0 < centerMatchingAmplitude params u v :=
    centerMatchingAmplitude_pos hp w z hu hv
  have hLpos : 0 < L := by
    dsimp only [L]
    linarith [le_max_right (max (w.supportRadius / mu) z.supportRadius) (0 : ℝ)]
  refine ⟨L, hLpos, ?_⟩
  intro r hr
  have hrpos : 0 < r := lt_of_lt_of_le hLpos hr
  have hwR : w.supportRadius / mu < r := by
    have hle := le_trans (le_max_left (w.supportRadius / mu) z.supportRadius)
      (le_max_left (max (w.supportRadius / mu) z.supportRadius) (0 : ℝ))
    dsimp only [L] at hr
    linarith
  have hzR : z.supportRadius < r := by
    have hle := le_trans (le_max_right (w.supportRadius / mu) z.supportRadius)
      (le_max_left (max (w.supportRadius / mu) z.supportRadius) (0 : ℝ))
    dsimp only [L] at hr
    linarith
  have hwNorm : w.supportRadius < ‖mu • (r • theta)‖ := by
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hmu.le hrpos.le),
      htheta, mul_one]
    simpa only [mul_comm] using (div_lt_iff₀ hmu).mp hwR
  have hzNorm : z.supportRadius < ‖r • theta‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg hrpos.le, htheta, mul_one] using hzR
  have hU := ground_potential_lt_one_outside w hu hp.p_eq_two hwNorm
  have hV := ground_potential_lt_one_outside z hv hp.p_eq_two hzNorm
  have hzero := plasmaDividedDifference_eq_zero_of_nonpos hp.exponent_gt_one
    (mul_nonpos_of_nonneg_of_nonpos hlambda.le (sub_nonpos.mpr hU.le))
    (sub_nonpos.mpr hV.le)
  unfold plasmaComparisonLocalTerm plasmaComparisonCoefficient
  change plasmaDividedDifference (plasmaExponent params.q)
    (centerMatchingAmplitude params u v * (potential params u (mu • (r • theta)) - 1))
    (potential params v (r • theta) - 1) * (plasmaComparisonTrace params u v (r • theta)) ^ 2 / 2 = 0
  rw [hzero, zero_mul, zero_div]

/-- The true continuous radial local product is L1 on the actual original space. -/
theorem ground_plasmaComparisonLocalTerm_at_norm_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    Integrable (fun x : Space params.N =>
      plasmaComparisonLocalTerm params u v (‖x‖ • theta)) (lebesgue params.N) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue params.N) := by unfold lebesgue; infer_instance
  let Lfun : Space params.N → ℝ := fun x => plasmaComparisonLocalTerm params u v (‖x‖ • theta)
  have hc : Continuous Lfun :=
    (ground_plasmaComparisonLocalTerm_contDiff_one hp w z hu hv).continuous.comp
      (continuous_norm.smul continuous_const)
  obtain ⟨L, hL, hout⟩ := ground_plasmaComparisonLocalTerm_eq_zero_outside hp w z hu hv htheta
  have hsupport : HasCompactSupport Lfun := by
    apply HasCompactSupport.intro (K := Metric.closedBall (0 : Space params.N) L)
      (isCompact_closedBall (0 : Space params.N) L)
    intro x hx
    have hxL : L < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    exact hout ‖x‖ hxL.le
  exact hc.integrable_of_hasCompactSupport hsupport

/-- The signed true kinetic Hamiltonian is controlled by an already finite square-energy height row. -/
theorem ground_comparisonRayKineticHamiltonian_norm_le_total_energy {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    ‖comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r‖ ≤
      (extensionConstant (fractionalOrder params.alpha) / 2) *
        ∫ y : ℝ in Ioi 0, comparisonRayTotalEnergyHeightIntegrand params.alpha
          (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
          (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r y := by
  let E : ℝ → ℝ := comparisonRayEnergyHeightIntegrand params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
    (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r
  let T : ℝ → ℝ := comparisonRayTotalEnergyHeightIntegrand params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
    (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r
  have hE : IntegrableOn E (Ioi 0) :=
    (ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta r).2.2
  have hT : IntegrableOn T (Ioi 0) :=
    ground_comparisonRayTotalEnergy_height_integrable hp w z hu hv htheta r
  have hbound : ∀ y : ℝ, 0 < y → ‖E y‖ ≤ T y := by
    intro y hy
    let R := comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y
    let Y := comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y
    have hdiff : ‖R ^ 2 - Y ^ 2‖ ≤ R ^ 2 + Y ^ 2 := by
      calc
        _ ≤ ‖R ^ 2‖ + ‖Y ^ 2‖ := norm_sub_le _ _
        _ = _ := by rw [Real.norm_of_nonneg (sq_nonneg R), Real.norm_of_nonneg (sq_nonneg Y)]
    change ‖y ^ (1 - params.alpha) * (R ^ 2 - Y ^ 2)‖ ≤
      y ^ (1 - params.alpha) * (R ^ 2 + Y ^ 2)
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    exact mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hy.le _)
  have hI : ‖∫ y : ℝ in Ioi 0, E y‖ ≤ ∫ y : ℝ in Ioi 0, T y := by
    calc
      _ ≤ ∫ y : ℝ in Ioi 0, ‖E y‖ := norm_integral_le_integral_norm E
      _ ≤ _ := integral_mono_ae hE.norm hT (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact hbound y (mem_Ioi.mp hy))
  have hc : 0 ≤ extensionConstant (fractionalOrder params.alpha) / 2 :=
    div_nonneg (extensionConstant_pos hp.order_pos_lt_one.1 hp.order_pos_lt_one.2).le (by norm_num)
  unfold comparisonRayKineticHamiltonian comparisonRayHeightEnergyIntegral
  rw [norm_mul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hI hc

/-- True joint extension energy and every-ray control give whole-space Phi(norm x) L1. -/
theorem ground_comparisonRayHamiltonian_at_norm_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    Integrable (fun x : Space params.N => comparisonRayHamiltonian params u v w z theta ‖x‖)
      (lebesgue params.N) := by
  let F : Space params.N × ℝ → ℝ := weightedComparisonGradientEnergy params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
    (centerMatchingAmplitude params u v) (centerMatchingDilation params u v)
  let G : Space params.N → ℝ := fun x => ∫ y : ℝ in Ioi 0, F (x, y)
  let L : Space params.N → ℝ := fun x => plasmaComparisonLocalTerm params u v (‖x‖ • theta)
  let c := extensionConstant (fractionalOrder params.alpha) / 2
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hF : Integrable F ((lebesgue params.N).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ground_centerMatchingComparison_gradientEnergy_integrable hp w z hu hv
  have hG : Integrable G (lebesgue params.N) := hF.integral_prod_left
  have hL : Integrable L (lebesgue params.N) :=
    ground_plasmaComparisonLocalTerm_at_norm_integrable hp w z hu hv htheta
  have hmajorant : Integrable (fun x => c * G x + ‖L x‖) (lebesgue params.N) := by
    convert (hG.const_mul c).add hL.norm using 1 <;> rfl
  have hc : 0 ≤ c :=
    div_nonneg (extensionConstant_pos hp.order_pos_lt_one.1 hp.order_pos_lt_one.2).le (by norm_num)
  have hcont : Continuous (fun x : Space params.N =>
      comparisonRayHamiltonian params u v w z theta ‖x‖) :=
    (ground_comparisonRayHamiltonian_continuous hp w z hu hv htheta).comp continuous_norm
  apply hmajorant.mono' hcont.aestronglyMeasurable
  filter_upwards [hF.prod_right_ae] with x hx
  have hT := ground_comparisonRayTotalEnergy_height_integrable hp w z hu hv htheta ‖x‖
  have hTG : (∫ y : ℝ in Ioi 0, comparisonRayTotalEnergyHeightIntegrand params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta ‖x‖ y) ≤ G x := by
    apply integral_mono_ae hT hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact ground_comparisonRayTotalEnergy_at_norm_le_physical hp w z hu hv htheta x (mem_Ioi.mp hy)
  have hK := ground_comparisonRayKineticHamiltonian_norm_le_total_energy hp w z hu hv htheta ‖x‖
  unfold comparisonRayHamiltonian
  calc
    _ ≤ ‖comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta ‖x‖‖ + ‖L x‖ := norm_add_le _ _
    _ ≤ c * (∫ y : ℝ in Ioi 0, comparisonRayTotalEnergyHeightIntegrand params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta ‖x‖ y) + ‖L x‖ :=
        (add_le_add hK (le_refl _))
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hTG hc) (le_refl _)

/-- Actual Haar radial integrability, with its natural dimension power, for every original N>=1. -/
theorem ground_comparisonRayHamiltonian_radial_weight_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    IntegrableOn (fun r : ℝ => r ^ (params.N - 1) *
      comparisonRayHamiltonian params u v w z theta r) (Ioi 0) volume := by
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin params.N) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  have hwhole := ground_comparisonRayHamiltonian_at_norm_integrable hp w z hu hv htheta
  have hradial := (integrable_fun_norm_addHaar (lebesgue params.N)).1 hwhole
  simpa [Space, smul_eq_mul] using hradial

/-- On radii above one the genuine natural radial weight is at least one, including N=1. -/
theorem ground_comparisonRayHamiltonian_tail_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    IntegrableOn (comparisonRayHamiltonian params u v w z theta) (Ioi 1) volume := by
  have hw := (ground_comparisonRayHamiltonian_radial_weight_integrable hp w z hu hv htheta).mono_set
    (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hc := ground_comparisonRayHamiltonian_continuous hp w z hu hv htheta
  apply MeasureTheory.Integrable.mono hw hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hpow : 1 ≤ r ^ (params.N - 1) := one_le_pow₀ (mem_Ioi.mp hr).le
  have hpos : 0 ≤ r ^ (params.N - 1) := le_trans zero_le_one hpow
  rw [norm_mul, Real.norm_of_nonneg hpos]
  calc
    _ = 1 * ‖comparisonRayHamiltonian params u v w z theta r‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

end TfcTf000.P2Fractional
