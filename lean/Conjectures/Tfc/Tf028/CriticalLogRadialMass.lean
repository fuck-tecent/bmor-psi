import Conjectures.Tfc.Tf028.AlphaZeroPolar
import Conjectures.Tfc.Tf028.CriticalLogBoundaryRegularity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace TfcTf000.CriticalLog

/-- The source's actual cumulative mass, including its exact sphere factor. -/
def radialMass (N : ℕ) (U : ℝ → ℝ) (r : ℝ) : ℝ :=
  AlphaZero.sphereCoefficient N *
    (∫ s : ℝ in (0 : ℝ)..r, U s * s ^ (N - 1))

theorem radialMass_zero (N : ℕ) (U : ℝ → ℝ) : radialMass N U 0 = 0 := by
  simp only [radialMass, intervalIntegral.integral_same, mul_zero]

theorem radialMass_continuousOn {N : ℕ} {U : ℝ → ℝ} {R : ℝ}
    (hU : ContinuousOn U (Icc (0 : ℝ) R)) :
    ContinuousOn (radialMass N U) (Icc (0 : ℝ) R) := by
  have hg : ContinuousOn (fun s : ℝ => U s * s ^ (N - 1)) (Icc (0 : ℝ) R) :=
    hU.mul (continuousOn_id.pow (N - 1))
  have hi : IntegrableOn (fun s : ℝ => U s * s ^ (N - 1)) (Icc (0 : ℝ) R) volume :=
    hg.integrableOn_Icc
  have hp : ContinuousOn (fun r : ℝ => ∫ s : ℝ in (0 : ℝ)..r,
      U s * s ^ (N - 1)) (Icc (0 : ℝ) R) :=
    (intervalIntegral.continuousOn_primitive hi).congr
      (fun r hr => intervalIntegral.integral_of_le hr.1)
  exact continuousOn_const.mul hp

theorem radialMass_hasDerivAt {N : ℕ} {U : ℝ → ℝ} {R r : ℝ}
    (hU : ContinuousOn U (Icc (0 : ℝ) R)) (hr : r ∈ Ioo (0 : ℝ) R) :
    HasDerivAt (radialMass N U)
      (AlphaZero.sphereCoefficient N * U r * r ^ (N - 1)) r := by
  have hg : ContinuousOn (fun s : ℝ => U s * s ^ (N - 1)) (Icc (0 : ℝ) R) :=
    hU.mul (continuousOn_id.pow (N - 1))
  have hi : IntervalIntegrable (fun s : ℝ => U s * s ^ (N - 1)) volume 0 r :=
    (hg.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le
  have hm : StronglyMeasurableAtFilter (fun s : ℝ => U s * s ^ (N - 1)) (𝓝 r) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hg.mono Ioo_subset_Icc_self) r hr
  have hc : ContinuousAt (fun s : ℝ => U s * s ^ (N - 1)) r :=
    (hg r ⟨hr.1.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hd : HasDerivAt (fun u : ℝ => ∫ s : ℝ in (0 : ℝ)..u,
      U s * s ^ (N - 1)) (U r * r ^ (N - 1)) r :=
    intervalIntegral.integral_hasDerivAt_right hi hm hc
  have hscaled := hd.const_mul (AlphaZero.sphereCoefficient N)
  change HasFDerivAt (radialMass N U)
    (ContinuousLinearMap.toSpanSingleton ℝ
      (AlphaZero.sphereCoefficient N * U r * r ^ (N - 1))) r
  apply HasFDerivAt.of_isLittleOTVS
  simpa only [radialMass, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mul_assoc] using hscaled.hasFDerivAt.isLittleOTVS

theorem radialMass_strictMonoOn {N : ℕ} (hN : 1 ≤ N)
    {U : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hU : ContinuousOn U (Icc (0 : ℝ) R))
    (hpositive : ∀ r ∈ Ico (0 : ℝ) R, 0 < U r) :
    StrictMonoOn (radialMass N U) (Icc (0 : ℝ) R) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) R) (radialMass_continuousOn hU)
  intro r hr
  have hr' : r ∈ Ioo (0 : ℝ) R := by simpa only [interior_Icc] using hr
  rw [(radialMass_hasDerivAt hU hr').deriv]
  exact mul_pos (mul_pos (AlphaZero.sphereCoefficient_pos hN)
    (hpositive r ⟨hr'.1.le, hr'.2⟩)) (pow_pos hr'.1 (N - 1))

/-- Every original centered GLOBAL maximizer supplies its own true radius,
full normalized cumulative mass and a genuine compact-interval bijection. -/
theorem IsGlobalMaximizer.logRadialMass_data
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (hrad : CenteredRadial rho) :
    let eta := logContinuousRepresentative N beta rho
    ∃ e : Space N, ‖e‖ = 1 ∧ ∃ R : ℝ, 0 < R ∧
      let U : ℝ → ℝ := fun r => eta (r • e)
      (∀ x : Space N, eta x = U ‖x‖) ∧
      ContinuousOn U (Icc (0 : ℝ) R) ∧
      (∀ r ∈ Ico (0 : ℝ) R, 0 < U r) ∧
      (∀ r : ℝ, R ≤ r → U r = 0) ∧
      radialMass N U 0 = 0 ∧ radialMass N U R = 1 ∧
      ContinuousOn (radialMass N U) (Icc (0 : ℝ) R) ∧
      StrictMonoOn (radialMass N U) (Icc (0 : ℝ) R) ∧
      BijOn (radialMass N U) (Icc (0 : ℝ) R) (Icc (0 : ℝ) 1) := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  have hdata := hmax.logContinuousRepresentative_data hN hb
  have heta : IsGlobalMaximizer N beta eta := hdata.2.1
  have hcont : Continuous eta := hdata.2.2.1
  have hradeta : CenteredRadial eta :=
    CenteredRadial.logContinuousRepresentative hN hb hrad hmax
  have hregular : RegularRadialData N beta eta :=
    hmax.logContinuousRepresentative_regular hN hb hrad
  obtain ⟨R, hR, hinside, houtside, _hstrict, _hderiv, _hpower⟩ :=
    hregular.support_boundary
  let i : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  let e : Space N := ReflectionCenter.axis i
  have he : ‖e‖ = 1 := ReflectionCenter.axis_norm i
  let U : ℝ → ℝ := fun r => eta (r • e)
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • e‖ = r := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]
  have hrepr (x : Space N) : eta x = U ‖x‖ := by
    change eta x = eta (‖x‖ • e)
    have hn : ‖‖x‖ • e‖ = ‖x‖ := hnorm ‖x‖ (norm_nonneg x)
    exact le_antisymm
      (CenteredRadial.norm_order_of_continuous hN hradeta hcont hn.le)
      (CenteredRadial.norm_order_of_continuous hN hradeta hcont hn.symm.le)
  have hU : ContinuousOn U (Icc (0 : ℝ) R) :=
    (hcont.comp (continuous_id.smul continuous_const)).continuousOn
  have hpositive : ∀ r ∈ Ico (0 : ℝ) R, 0 < U r := by
    intro r hr
    apply hinside
    rw [hnorm r hr.1]
    exact hr.2
  have hzero : ∀ r : ℝ, R ≤ r → U r = 0 := by
    intro r hr
    apply houtside
    rw [hnorm r (hR.le.trans hr)]
    exact hr
  letI : Nonempty (Fin N) := ⟨i⟩
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hscalar : (∫ r : ℝ in Ioi (0 : ℝ), r ^ (N - 1) * U r) =
      ∫ r : ℝ in (0 : ℝ)..R, U r * r ^ (N - 1) := by
    calc
      _ = ∫ r : ℝ in Ioi (0 : ℝ),
          (Iio R).indicator (fun r : ℝ => U r * r ^ (N - 1)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r _hr
        by_cases hrR : r ∈ Iio R
        · rw [indicator_of_mem hrR]
          ring
        · rw [indicator_of_notMem hrR]
          change r ^ (N - 1) * U r = 0
          rw [hzero r (le_of_not_gt hrR), mul_zero]
      _ = ∫ r : ℝ in Ioo (0 : ℝ) R, U r * r ^ (N - 1) := by
        rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
      _ = ∫ r : ℝ in (0 : ℝ)..R, U r * r ^ (N - 1) := by
        rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  have hpolar : (∫ x, eta x ∂lebesgue N) =
      AlphaZero.sphereCoefficient N * (∫ r : ℝ in (0 : ℝ)..R, U r * r ^ (N - 1)) := by
    calc
      _ = ∫ x, U ‖x‖ ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall hrepr)
      _ = (N : ℝ) * (lebesgue N).real (Metric.ball (0 : Space N) 1) *
          (∫ r : ℝ in Ioi (0 : ℝ), r ^ (N - 1) * U r) := by
        simpa only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, mul_assoc]
          using integral_fun_norm_addHaar (lebesgue N) U
      _ = _ := by
        rw [hscalar, ← AlphaZero.sphereCoefficient_eq_dimension_ballVolume hN]
  have hmass : radialMass N U R = 1 := by
    exact hpolar.symm.trans heta.1.mass
  have hmass0 : radialMass N U 0 = 0 := radialMass_zero N U
  have hmc : ContinuousOn (radialMass N U) (Icc (0 : ℝ) R) := radialMass_continuousOn hU
  have hmono : StrictMonoOn (radialMass N U) (Icc (0 : ℝ) R) :=
    radialMass_strictMonoOn hN hR hU hpositive
  have himage : radialMass N U '' Icc (0 : ℝ) R = Icc (0 : ℝ) 1 := by
    simpa only [hmass0, hmass] using hmc.image_Icc_of_monotoneOn hR.le hmono.monotoneOn
  have hmaps : MapsTo (radialMass N U) (Icc (0 : ℝ) R) (Icc (0 : ℝ) 1) := by
    intro r hr
    rw [← himage]
    exact mem_image_of_mem _ hr
  have hsurj : SurjOn (radialMass N U) (Icc (0 : ℝ) R) (Icc (0 : ℝ) 1) := by
    change Icc (0 : ℝ) 1 ⊆ radialMass N U '' Icc (0 : ℝ) R
    rw [himage]
  exact ⟨e, he, R, hR, hrepr, hU, hpositive, hzero, hmass0, hmass, hmc, hmono,
    ⟨hmaps, hmono.injOn, hsurj⟩⟩

end TfcTf000.CriticalLog
