import Conjectures.Tfc.Tf028.CriticalProfileBoundedDCT

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual ball-and-height truncations on the entire critical density class

F042 / TF029, original Section 1 classical approximation passage. No
regularity or finite support of the original density is assumed. Genuine
truncations converge AE and are dominated by the nonnegative source; its
already-paid finite positive-power and original Riesz product integrals
pay simultaneous moment and interaction convergence. All m=2/p in (0,2),
including every m<1, are preserved. No centered sequence or optimizer is
supplied by a hypothesis.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- Literal height and ball truncation; max handles arbitrary null-set
representative values without imposing pointwise positivity on the source. -/
def densityTruncation {N : ℕ} (rho : Profile N) (j : ℕ) : Profile N :=
  (Metric.closedBall (0 : Space N) ((j : ℝ) + 1)).indicator
    (fun x => min (max 0 (rho x)) ((j : ℝ) + 1))

theorem densityTruncation_measurable {N : ℕ} {rho : Profile N}
    (hm : AEStronglyMeasurable rho (lebesgue N)) (j : ℕ) :
    AEStronglyMeasurable (densityTruncation rho j) (lebesgue N) := by
  have h : AEMeasurable (fun x : Space N => min (max 0 (rho x)) ((j : ℝ) + 1))
      (lebesgue N) := (aemeasurable_const.max hm.aemeasurable).min aemeasurable_const
  exact (h.indicator measurableSet_closedBall).aestronglyMeasurable

theorem densityTruncation_bounds {N : ℕ} (rho : Profile N) (j : ℕ) (x : Space N) :
    0 ≤ densityTruncation rho j x ∧ densityTruncation rho j x ≤ (j : ℝ) + 1 := by
  classical
  by_cases hx : x ∈ Metric.closedBall (0 : Space N) ((j : ℝ) + 1)
  · simp only [densityTruncation, indicator_of_mem hx]
    exact ⟨le_min (le_max_left _ _) (by positivity), min_le_right _ _⟩
  · simp only [densityTruncation, indicator_of_notMem hx]
    exact ⟨le_refl _, by positivity⟩

theorem densityTruncation_zero_exterior {N : ℕ} (rho : Profile N) (j : ℕ)
    (x : Space N) (hx : (j : ℝ) + 1 < ‖x‖) : densityTruncation rho j x = 0 := by
  classical
  have hxnot : x ∉ Metric.closedBall (0 : Space N) ((j : ℝ) + 1) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact indicator_of_notMem hxnot _

theorem densityTruncation_le {N : ℕ} {rho : Profile N} {x : Space N}
    (hnn : 0 ≤ rho x) (j : ℕ) : densityTruncation rho j x ≤ rho x := by
  classical
  by_cases hx : x ∈ Metric.closedBall (0 : Space N) ((j : ℝ) + 1)
  · simp only [densityTruncation, indicator_of_mem hx, max_eq_right hnn]
    exact min_le_left _ _
  · simp only [densityTruncation, indicator_of_notMem hx]
    exact hnn

/-- Actual eventual equality at each nonnegative source point, with both
height and spatial thresholds chosen by the Archimedean property. -/
theorem densityTruncation_point_tendsto {N : ℕ} {rho : Profile N} {x : Space N}
    (hnn : 0 ≤ rho x) :
    Tendsto (fun j => densityTruncation rho j x) atTop (𝓝 (rho x)) := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ (rho x))
  have heq : (fun j => densityTruncation rho j x) =ᶠ[atTop] (fun _ => rho x) := by
    apply eventually_atTop.mpr
    refine ⟨k, ?_⟩
    intro j hj
    have hcast : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hxN : ‖x‖ ≤ (j : ℝ) + 1 := by
      have hmax := le_max_left ‖x‖ (rho x)
      linarith
    have hrhoN : rho x ≤ (j : ℝ) + 1 := by
      have hmax := le_max_right ‖x‖ (rho x)
      linarith
    have hxBall : x ∈ Metric.closedBall (0 : Space N) ((j : ℝ) + 1) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxN
    simp only [densityTruncation, indicator_of_mem hxBall, max_eq_right hnn, min_eq_left hrhoN]
  exact tendsto_const_nhds.congr' heq.symm

/-- Original finite positive power supplies the true common integrable
majorant; there is no Banach-exponent restriction. -/
theorem densityTruncation_power_tendsto {N : ℕ} {rho : Profile N} {r : ℝ}
    (hr : 0 < r) (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal r) (lebesgue N)) :
    Tendsto (fun j => localLq r (densityTruncation rho j)) atTop (𝓝 (localLq r rho)) := by
  have hI := finite_power_integrable hr hm
  have hjI (j : ℕ) : Integrable (absPow r (densityTruncation rho j)) (lebesgue N) :=
    finite_power_integrable hr (bounded_compact_memLp (densityTruncation_measurable hm.aestronglyMeasurable j)
      (densityTruncation_bounds rho j) (densityTruncation_zero_exterior rho j) (ENNReal.ofReal r))
  have hbound (j : ℕ) : ∀ᵐ x ∂lebesgue N,
      ‖absPow r (densityTruncation rho j) x‖ ≤ absPow r rho x := by
    filter_upwards [hnn] with x hx
    change |(|densityTruncation rho j x| ^ r)| ≤ |rho x| ^ r
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (densityTruncation_bounds rho j x).1, abs_of_nonneg hx]
    exact Real.rpow_le_rpow (densityTruncation_bounds rho j x).1 (densityTruncation_le hx j) hr.le
  have hpoint : ∀ᵐ x ∂lebesgue N, Tendsto
      (fun j => absPow r (densityTruncation rho j) x) atTop (𝓝 (absPow r rho x)) := by
    filter_upwards [hnn] with x hx
    exact (densityTruncation_point_tendsto hx).abs.rpow_const (Or.inr hr.le)
  exact tendsto_integral_of_dominated_convergence (absPow r rho)
    (fun j => (hjI j).aestronglyMeasurable) hI hbound hpoint

/-- Original full-domain pair finiteness pays the singular product DCT
majorant, not an assumed uniform kernel estimate. -/
theorem densityTruncation_rieszDensityEnergy_tendsto {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    Tendsto (fun j => rieszDensityEnergy N alpha (densityTruncation rho j)) atTop
      (𝓝 (rieszDensityEnergy N alpha rho)) := by
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hI : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)) := hrho.riesz_pair_integrable hparams
  have hjI (j : ℕ) : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha)
      (densityTruncation rho j) (densityTruncation rho j)) ((lebesgue N).prod (lebesgue N)) :=
    riesz_pair_integrable_of_memLp_one_two hN ha haN
      (Eventually.of_forall fun x => (densityTruncation_bounds rho j x).1)
      (bounded_compact_memLp (densityTruncation_measurable hrho.memLp_two.aestronglyMeasurable j)
        (densityTruncation_bounds rho j) (densityTruncation_zero_exterior rho j) 1)
      (bounded_compact_memLp (densityTruncation_measurable hrho.memLp_two.aestronglyMeasurable j)
        (densityTruncation_bounds rho j) (densityTruncation_zero_exterior rho j) 2)
  have hfst := (MeasureTheory.Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hsnd := (MeasureTheory.Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hbound (j : ℕ) : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      ‖AlphaZero.pairIntegrand (rieszKernel N alpha)
        (densityTruncation rho j) (densityTruncation rho j) z‖ ≤
      AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho z := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    have hk : 0 ≤ rieszKernel N alpha (z.1 - z.2) := rieszKernel_nonneg ha haN _
    have htrN1 := (densityTruncation_bounds rho j z.1).1
    have htrN2 := (densityTruncation_bounds rho j z.2).1
    have hpair : 0 ≤ AlphaZero.pairIntegrand (rieszKernel N alpha)
        (densityTruncation rho j) (densityTruncation rho j) z :=
      mul_nonneg (mul_nonneg htrN1 hk) htrN2
    rw [Real.norm_eq_abs, abs_of_nonneg hpair]
    change densityTruncation rho j z.1 * rieszKernel N alpha (z.1 - z.2) *
      densityTruncation rho j z.2 ≤ rho z.1 * rieszKernel N alpha (z.1 - z.2) * rho z.2
    exact mul_le_mul (mul_le_mul_of_nonneg_right (densityTruncation_le hz1 j) hk)
      (densityTruncation_le hz2 j) htrN2 (mul_nonneg hz1 hk)
  have hpoint : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)), Tendsto
      (fun j => AlphaZero.pairIntegrand (rieszKernel N alpha)
        (densityTruncation rho j) (densityTruncation rho j) z) atTop
      (𝓝 (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho z)) := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    exact ((densityTruncation_point_tendsto hz1).mul_const
      (rieszKernel N alpha (z.1 - z.2))).mul (densityTruncation_point_tendsto hz2)
  exact tendsto_integral_of_dominated_convergence
    (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho)
    (fun j => (hjI j).aestronglyMeasurable) hI hbound hpoint

/-- Both actual unit moments and the original energy are approached by
literal bounded truncations of EVERY original full density member. -/
theorem DensityClass.densityTruncation_moments_energy {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    Tendsto (fun j => localLq (2 / p) (densityTruncation rho j)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun j => massL2 (densityTruncation rho j)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun j => rieszDensityEnergy N alpha (densityTruncation rho j)) atTop
        (𝓝 (rieszDensityEnergy N alpha rho)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA := densityTruncation_power_tendsto (div_pos two_pos hp0) hrho.nonnegative hrho.memLp_m
  rw [hrho.moment_m] at hA
  have htwo : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hrho.memLp_two
  have hB := densityTruncation_power_tendsto (by norm_num : (0 : ℝ) < 2) hrho.nonnegative htwo
  have hBunit : localLq 2 rho = 1 := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hrho.moment_two
  rw [hBunit] at hB
  refine ⟨hA, ?_, densityTruncation_rieszDensityEnergy_tendsto hN hp ha haN hac hrho⟩
  simpa only [localLq, absPow, Real.rpow_two, massL2] using hB

end TfcTf000.CriticalProfile
