import Conjectures.Tfc.Tf028.AlphaZeroBall
import Conjectures.Tfc.Tf028.CriticalLogRawPotential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual original uniform height and first-order cost for every ground

F045 / TF028, original Section 2. A real exp tangent inequality controls
the actual volume-one-ball far integral, paying the original uniform
lower trial cost without assuming an expansion. The actual full-class
comparison, paid near pair/row bounds, genuine finite-alpha source law
and explicitly refined positive epsilon window then pay uniform height,
raw energy at least one half and far cost for EVERY original ground.
All beta>1 and all N>=1 remain; no support, L2-density, finite log
moment, selected family, height or uniform-estimate premise is added.
See uniform-height-reuse-interfaces-v1.md for the exact source adaptation.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by unfold lebesgue; infer_instance

def ballFirstOrderConstant (N : ℕ) : ℝ := Real.log (2 + 2 * AlphaZero.unitRadius N)

def uniformHeight (N : ℕ) (beta d : ℝ) : ℝ :=
  (1 + (4 * (N : ℝ) / dualExponent beta) *
    (kernelRowConstant beta (fixedNearMajorant N d) + ballFirstOrderConstant N)) ^
      (1 / (beta-1))

theorem ballFirstOrderConstant_nonneg (N : ℕ) : 0 ≤ ballFirstOrderConstant N := by
  apply Real.log_nonneg
  linarith [AlphaZero.unitRadius_pos N]

/-- The actual prelimit far quotient has the source logarithmic upper bound. -/
theorem farDifferenceKernel_le_log_bound {N : ℕ} {epsilon B : ℝ}
    (he : 0 < epsilon) (hB : 1 ≤ B) {z : Space N} (hzB : ‖z‖ ≤ B) :
    farDifferenceKernel N epsilon z ≤ Real.log B := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hz1 : 1 ≤ ‖z‖ := by
      have hn : ¬ ‖z‖ < 1 := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right] using hz
      exact le_of_not_gt hn
    have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le hz1
    have hexp := Real.add_one_le_exp (Real.log ‖z‖ * (-epsilon))
    have hscalar : 1 - ‖z‖ ^ (-epsilon) ≤ epsilon * Real.log ‖z‖ := by
      rw [Real.rpow_def_of_pos hz0]
      nlinarith only [hexp]
    have hquot : (1 - ‖z‖ ^ (-epsilon)) / epsilon ≤ Real.log ‖z‖ :=
      (div_le_iff₀ he).mpr (by simpa only [mul_comm] using hscalar)
    simp only [farDifferenceKernel, indicator_of_mem hz]
    exact hquot.trans (Real.log_le_log hz0 hzB)
  · simp only [farDifferenceKernel, indicator_of_notMem hz]
    exact Real.log_nonneg hB

/-- The genuine near pair is nonnegative on both actual product-AE coordinates. -/
theorem DensityClass.nearDifferenceEnergy_nonneg {N : ℕ} {beta epsilon : ℝ}
    (he : 0 < epsilon) {rho : Profile N} (hrho : DensityClass N beta rho) :
    0 ≤ nearDifferenceEnergy epsilon rho := by
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  apply integral_nonneg_of_ae
  filter_upwards [hfst, hsnd] with z hz1 hz2
  have hx : 0 ≤ rho z.1 := hz1
  have hy : 0 ≤ rho z.2 := hz2
  exact mul_nonneg (mul_nonneg hx (nearDifferenceKernel_nonneg N he (z.1-z.2))) hy

/-- The fixed legal ball pays an actual uniform lower first-order cost. -/
theorem ball_firstOrderEnergy_lower_bound {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    -ballFirstOrderConstant N ≤ firstOrderEnergy epsilon (AlphaZero.ballTrial N) := by
  have hball : DensityClass N beta (AlphaZero.ballTrial N) :=
    ball_density_class hN (zero_lt_one.trans hb)
  have hm := AlphaZero.ballTrial_integrable N
  have hprod : Integrable (fun z : Space N × Space N =>
      AlphaZero.ballTrial N z.1 * AlphaZero.ballTrial N z.2)
      ((lebesgue N).prod (lebesgue N)) := hm.mul_prod hm
  have hmajor : Integrable (fun z : Space N × Space N => ballFirstOrderConstant N *
      (AlphaZero.ballTrial N z.1 * AlphaZero.ballTrial N z.2))
      ((lebesgue N).prod (lebesgue N)) := hprod.const_mul (ballFirstOrderConstant N)
  have hpoint (z : Space N × Space N) :
      AlphaZero.pairIntegrand (farDifferenceKernel N epsilon)
          (AlphaZero.ballTrial N) (AlphaZero.ballTrial N) z ≤
        ballFirstOrderConstant N * (AlphaZero.ballTrial N z.1 * AlphaZero.ballTrial N z.2) := by
    by_cases hx : z.1 ∈ AlphaZero.volumeOneBall N
    · have hxB : z.1 ∈ Metric.ball (0 : Space N) (AlphaZero.unitRadius N) := hx
      by_cases hy : z.2 ∈ AlphaZero.volumeOneBall N
      · have hyB : z.2 ∈ Metric.ball (0 : Space N) (AlphaZero.unitRadius N) := hy
        have hxnorm : ‖z.1‖ < AlphaZero.unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using hxB
        have hynorm : ‖z.2‖ < AlphaZero.unitRadius N := by
          simpa only [Metric.mem_ball, dist_zero_right] using hyB
        have hdist : ‖z.1-z.2‖ ≤ 2 + 2 * AlphaZero.unitRadius N := by
          have h := norm_sub_le z.1 z.2
          linarith only [h, hxnorm, hynorm]
        have hB : (1 : ℝ) ≤ 2 + 2 * AlphaZero.unitRadius N := by
          linarith [AlphaZero.unitRadius_pos N]
        simp only [AlphaZero.pairIntegrand, AlphaZero.ballTrial, TfcTf000.ballIndicator,
          indicator_of_mem hxB, indicator_of_mem hyB, one_mul, mul_one,
          ballFirstOrderConstant]
        exact farDifferenceKernel_le_log_bound he hB hdist
      · have hyB : z.2 ∉ Metric.ball (0 : Space N) (AlphaZero.unitRadius N) := hy
        simp only [AlphaZero.pairIntegrand, AlphaZero.ballTrial, TfcTf000.ballIndicator,
          indicator_of_notMem hyB, mul_zero, le_refl]
    · have hxB : z.1 ∉ Metric.ball (0 : Space N) (AlphaZero.unitRadius N) := hx
      simp only [AlphaZero.pairIntegrand, AlphaZero.ballTrial, TfcTf000.ballIndicator,
        indicator_of_notMem hxB, zero_mul, mul_zero, le_refl]
  have hfar : farDifferenceEnergy epsilon (AlphaZero.ballTrial N) ≤ ballFirstOrderConstant N := by
    have hle := integral_mono (hball.farDifference_pair_integrable he) hmajor hpoint
    have hmass : (∫ z : Space N × Space N,
        ballFirstOrderConstant N * (AlphaZero.ballTrial N z.1 * AlphaZero.ballTrial N z.2)
        ∂((lebesgue N).prod (lebesgue N))) = ballFirstOrderConstant N := by
      rw [integral_const_mul, integral_prod_mul, hball.mass, one_mul, mul_one]
    exact hle.trans_eq hmass
  rw [hball.firstOrderEnergy_identity hN hb he hedual]
  linarith only [hfar, hball.nearDifferenceEnergy_nonneg he]

/-- Every genuine maximizer is compared with the ACTUAL legal original ball. -/
theorem DensityClass.maximizer_firstOrderEnergy_lower_bound {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) :
    -ballFirstOrderConstant N ≤ firstOrderEnergy epsilon rho := by
  have hball := ball_density_class hN (zero_lt_one.trans hb)
  have hE : rawDensityEnergy epsilon (AlphaZero.ballTrial N) ≤ rawDensityEnergy epsilon rho := by
    rw [hmax]
    exact hball.rawDensityEnergy_le_unitDensitySupremum hN hb he hedual
  exact (ball_firstOrderEnergy_lower_bound hN hb he hedual).trans
    (div_le_div_of_nonneg_right (sub_le_sub_right hE 1) he.le)

theorem uniformHeight_ge_one {N : ℕ} (hN : 1 ≤ N) {beta d : ℝ} (hb : 1 < beta) :
    1 ≤ uniformHeight N beta d := by
  have ht : 0 < dualExponent beta := zero_lt_one.trans (dualExponent_gt_one hb)
  have hcoeff : 0 ≤ 4 * (N : ℝ) / dualExponent beta :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) ht.le
  have hsum : 0 ≤ kernelRowConstant beta (fixedNearMajorant N d) + ballFirstOrderConstant N := by
    exact add_nonneg (kernelRowConstant_nonneg beta _) (ballFirstOrderConstant_nonneg N)
  have hbase : 1 ≤ 1 + (4 * (N : ℝ) / dualExponent beta) *
      (kernelRowConstant beta (fixedNearMajorant N d) + ballFirstOrderConstant N) :=
    le_add_of_nonneg_right (mul_nonneg hcoeff hsum)
  change 1 ≤ (1 + (4 * (N : ℝ) / dualExponent beta) *
    (kernelRowConstant beta (fixedNearMajorant N d) + ballFirstOrderConstant N)) ^ (1/(beta-1))
  simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
    hbase (one_div_pos.mpr (sub_pos.mpr hb)).le

/-- Source height and far cost are conclusions of the true maximizer and small window. -/
theorem DensityClass.maximizer_uniform_data {N : ℕ} (hN : 1 ≤ N)
    {beta d epsilon : ℝ} (hb : 1 < beta) (hd : 0 < d)
    (hdt : d * dualExponent beta < (N : ℝ)) (he : 0 < epsilon) (hed : epsilon ≤ d)
    (hesmall : epsilon * ballFirstOrderConstant N ≤ 1/2) {rho : Profile N}
    (hrho : DensityClass N beta rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) :
    1/2 ≤ rawDensityEnergy epsilon rho ∧
      (-ballFirstOrderConstant N ≤ firstOrderEnergy epsilon rho ∧
        firstOrderEnergy epsilon rho ≤ uniformNearConstant N beta d) ∧
      farDifferenceEnergy epsilon rho ≤ uniformNearConstant N beta d + ballFirstOrderConstant N ∧
      (∀ᵐ x ∂lebesgue N, 0 ≤ rho x ∧ rho x ≤ uniformHeight N beta d) := by
  have ht : 0 < dualExponent beta := zero_lt_one.trans (dualExponent_gt_one hb)
  have hedual : epsilon * dualExponent beta < (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hed ht.le).trans_lt hdt
  have hJlower := hrho.maximizer_firstOrderEnergy_lower_bound hN hb he hedual hmax
  have hJupper := hrho.firstOrderEnergy_uniform_upper_bound hN hb hd hdt he hed
  have hEhalf : 1/2 ≤ rawDensityEnergy epsilon rho := by
    have hJ : -ballFirstOrderConstant N ≤ (rawDensityEnergy epsilon rho-1)/epsilon := hJlower
    have h := (le_div_iff₀ he).mp hJ
    nlinarith only [h, hesmall]
  have hEpos : 0 < rawDensityEnergy epsilon rho := lt_of_lt_of_le (by norm_num) hEhalf
  have hNupper : nearDifferenceEnergy epsilon rho ≤ uniformNearConstant N beta d :=
    (le_abs_self _).trans (hrho.nearDifferenceEnergy_uniform_abs_bound hN hb hd hdt he hed)
  have hF : farDifferenceEnergy epsilon rho ≤ uniformNearConstant N beta d + ballFirstOrderConstant N := by
    have hsplit := hrho.firstOrderEnergy_identity hN hb he hedual
    linarith only [hsplit, hJlower, hNupper]
  have hheight : ∀ᵐ x ∂lebesgue N, 0 ≤ rho x ∧ rho x ≤ uniformHeight N beta d := by
    have hsource := hrho.positive_power_source_identity hN hb he hedual hmax
    have hcoeff : 0 ≤ 2 * (N : ℝ) / dualExponent beta :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) ht.le
    have hC : 0 ≤ kernelRowConstant beta (fixedNearMajorant N d) + ballFirstOrderConstant N := by
      exact add_nonneg (kernelRowConstant_nonneg beta _) (ballFirstOrderConstant_nonneg N)
    have hMone := uniformHeight_ge_one hN hb (d := d)
    have hbm : 0 < beta-1 := sub_pos.mpr hb
    have hk : 0 < 1/(beta-1) := one_div_pos.mpr hbm
    filter_upwards [hrho.nonnegative, hsource] with x hxnn hxsource
    have hnn : 0 ≤ rho x := hxnn
    refine ⟨hnn, ?_⟩
    by_cases hxzero : rho x = 0
    · rw [hxzero]
      exact zero_le_one.trans hMone
    · have hxpos : 0 < rho x := lt_of_le_of_ne hnn (Ne.symm hxzero)
      have hP := hrho.raw_potential_uniform_upper_bound hN hb hd hdt he hed x
      have hA : (rawDensityPotential N epsilon rho x-1)/epsilon-firstOrderEnergy epsilon rho ≤
          kernelRowConstant beta (fixedNearMajorant N d) + ballFirstOrderConstant N := by
        linarith only [hP, hJlower]
      have hratio : ((rawDensityPotential N epsilon rho x-1)/epsilon-firstOrderEnergy epsilon rho) /
          rawDensityEnergy epsilon rho ≤
          2 * (kernelRowConstant beta (fixedNearMajorant N d) + ballFirstOrderConstant N) := by
        apply (div_le_iff₀ hEpos).mpr
        nlinarith only [hA, hEhalf, hC,
          mul_nonneg hC (sub_nonneg.mpr hEhalf)]
      have hpow : rho x ^ (beta-1) ≤
          1 + (4 * (N : ℝ) / dualExponent beta) *
            (kernelRowConstant beta (fixedNearMajorant N d) + ballFirstOrderConstant N) := by
        rw [hxsource hxpos]
        calc
          _ ≤ 1 + (2 * (N : ℝ) / dualExponent beta) *
              (2 * (kernelRowConstant beta (fixedNearMajorant N d) + ballFirstOrderConstant N)) := by
            exact add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_left hratio hcoeff)
          _ = _ := by ring
      have hexp : (beta-1)*(1/(beta-1))=1 := by field_simp [hbm.ne']
      calc
        rho x = (rho x ^ (beta-1)) ^ (1/(beta-1)) := by
          rw [← Real.rpow_mul hnn, hexp, Real.rpow_one]
        _ ≤ uniformHeight N beta d :=
          Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow hk.le
  exact ⟨hEhalf, ⟨hJlower,hJupper⟩, hF, hheight⟩

/-- Actual fixed constants and positive window apply to EVERY original ground choice. -/
theorem eventual_every_original_uniform_bounds {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) :
    ∃ delta M CF : ℝ, 0 < delta ∧ 1 ≤ M ∧ 0 ≤ CF ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon < delta → ∀ u : Profile N,
        IsGroundState (AlphaZero.zeroParameters N 2 (2*beta) ((N : ℝ)-epsilon)) u →
        let rho : Profile N := normalizedDensity N (2*beta) ((N : ℝ)-epsilon) u
        1/2 ≤ rawDensityEnergy epsilon rho ∧ farDifferenceEnergy epsilon rho ≤ CF ∧
          (∀ᵐ x ∂lebesgue N, 0 ≤ rho x ∧ rho x ≤ M) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have ht : 0 < dualExponent beta := zero_lt_one.trans (dualExponent_gt_one hb)
  let d : ℝ := (N : ℝ)/(2*dualExponent beta)
  have hd : 0 < d := div_pos hn (mul_pos (by norm_num) ht)
  have hdt : d*dualExponent beta < (N : ℝ) := by
    have hdeq : d*dualExponent beta=(N : ℝ)/2 := by
      dsimp only [d]
      field_simp [ht.ne'] <;> ring
    rw [hdeq]
    linarith only [hn]
  have hCb := ballFirstOrderConstant_nonneg N
  have hden : 0 < 2*(ballFirstOrderConstant N+1) := by linarith only [hCb]
  let delta : ℝ := min d (1/(2*(ballFirstOrderConstant N+1)))
  have hdelta : 0 < delta := lt_min hd (one_div_pos.mpr hden)
  refine ⟨delta, uniformHeight N beta d, uniformNearConstant N beta d+ballFirstOrderConstant N,
    hdelta, uniformHeight_ge_one hN hb,
    by exact add_nonneg (uniformNearConstant_nonneg N beta d) hCb, ?_⟩
  intro epsilon he hedelta u hu
  have hed : epsilon ≤ d := hedelta.le.trans (min_le_left _ _)
  have hesmall : epsilon*ballFirstOrderConstant N ≤ 1/2 := by
    have hlim : epsilon ≤ 1/(2*(ballFirstOrderConstant N+1)) :=
      hedelta.le.trans (min_le_right _ _)
    have hmul := (le_div_iff₀ hden).mp hlim
    nlinarith only [hmul, he.le]
  have hedual : epsilon*dualExponent beta < (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hed ht.le).trans_lt hdt
  have hbeq : (2*beta)/2=beta := by ring
  have hc : DensityClass N beta (normalizedDensity N (2*beta) ((N : ℝ)-epsilon) u) := by
    simpa only [hbeq] using every_original_normalized_density_class hu
  have hwindow : epsilon*dualExponent ((2*beta)/2) < (N : ℝ) := by
    simpa only [hbeq] using hedual
  have hmax : rawDensityEnergy epsilon (normalizedDensity N (2*beta) ((N : ℝ)-epsilon) u) =
      unitDensitySupremum N beta epsilon := by
    simpa only [hbeq] using every_original_raw_density_supremum hu hwindow
  have hdata := hc.maximizer_uniform_data hN hb hd hdt he hed hesmall hmax
  exact ⟨hdata.1, hdata.2.2.1, hdata.2.2.2⟩

end TfcTf000.CriticalLog
