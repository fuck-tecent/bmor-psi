import Conjectures.Tfc.Tf001
import Conjectures.Tfc.Tf004.EndpointEquation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# K1: actual finite continuous positive original kernel averages

The kernel retains the literal Gamma coefficient: profileKernel is A_alpha
times the source's bare K. The normalized ratios therefore agree exactly.
Bounds are individual compact-profile bounds, never uniform over all grounds.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.LargeQ
open Endpoint SmallSetInteraction

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

def closedUnitBall (N : ℕ) : Set (Space N) := Metric.closedBall 0 1

def profileDensity {N : ℕ} (p : ℝ) (v : Profile N) : Profile N :=
  (unitBall N).indicator (absPow p v)

def profileKernel (N : ℕ) (alpha p : ℝ) (v : Profile N) (x : Space N) : ℝ :=
  densityPotential N alpha (profileDensity p v) x

theorem profileDensity_integrable {N : ℕ} {p : ℝ} (hp : 0 ≤ p) {v : Profile N}
    (hv : ContinuousOn v (closedUnitBall N)) :
    Integrable (profileDensity p v) (lebesgue N) := by
  have hc : ContinuousOn (absPow p v) (closedUnitBall N) :=
    hv.abs.rpow_const (fun _ _ => Or.inr hp)
  have hi := hc.integrableOn_compact (μ := lebesgue N) (isCompact_closedBall (0 : Space N) 1)
  have hiB : IntegrableOn (absPow p v) (unitBall N) (lebesgue N) :=
    hi.mono_set Metric.ball_subset_closedBall
  exact hiB.integrable_indicator measurableSet_ball

/-- Compactness pays an individual bound of the actual density. -/
theorem profileDensity_bound {N : ℕ} {p : ℝ} (hp : 0 ≤ p) {v : Profile N}
    (hv : ContinuousOn v (closedUnitBall N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖profileDensity p v y‖ ≤ C := by
  have hc : ContinuousOn (fun y => ‖absPow p v y‖) (closedUnitBall N) :=
    (hv.abs.rpow_const (fun _ _ => Or.inr hp)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space N) 1).bddAbove_image hc
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ unitBall N
  · rw [profileDensity, indicator_of_mem hy]
    exact (hC ⟨y, Metric.ball_subset_closedBall hy, rfl⟩).trans (le_max_left _ _)
  · rw [profileDensity, indicator_of_notMem hy, norm_zero]
    exact le_max_right _ _

/-- K1 finiteness and genuine continuity of the literal singular potential.
The earlier clipped-kernel proof pays the near/far continuity argument. -/
theorem profileKernel_row_and_continuous {N : ℕ} (hN : 1 ≤ N) {alpha p : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 ≤ p) {v : Profile N}
    (hv : ContinuousOn v (closedUnitBall N)) :
    (∀ x, Integrable (fun y => rieszKernel N alpha (x - y) * profileDensity p v y) (lebesgue N)) ∧
      Continuous (profileKernel N alpha p v) := by
  have hi := profileDensity_integrable hp hv
  obtain ⟨C, hC, hb⟩ := profileDensity_bound hp hv
  have hlocal (x : Space N) : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x R → ‖profileDensity p v y‖ ≤ K :=
    ⟨1, zero_lt_one, C, hC, Eventually.of_forall (fun y _ => hb y)⟩
  exact ⟨fun x => PotentialRegularity.densityPotential_row_integrable hN ha haN hi (hlocal x),
    continuous_iff_continuousAt.mpr (fun x =>
      PotentialRegularity.densityPotential_continuousAt hN ha haN hi (hlocal x))⟩

theorem profileDensity_one_le {N : ℕ} {p : ℝ} (hp : 0 ≤ p) {v : Profile N}
    (hv : ∀ y ∈ closedUnitBall N, 1 ≤ v y) {y : Space N} (hy : y ∈ unitBall N) :
    1 ≤ profileDensity p v y := by
  have hvy := hv y (Metric.ball_subset_closedBall hy)
  rw [profileDensity, indicator_of_mem hy]
  change 1 ≤ |v y| ^ p
  rw [abs_of_nonneg (zero_le_one.trans hvy)]
  simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hvy hp

/-- K1.1 with the literal coefficient still present. The diagonal is the
actual null singleton; it is not replaced by a positive point value. -/
theorem profileKernel_lower {N : ℕ} (hN : 1 ≤ N) {alpha p : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 ≤ p) {v : Profile N}
    (hvC : ContinuousOn v (closedUnitBall N)) (hv : ∀ y ∈ closedUnitBall N, 1 ≤ v y)
    {x : Space N} (hx : x ∈ closedUnitBall N) :
    rieszConstant N alpha * (2 : ℝ) ^ (alpha - (N : ℝ)) * ballVolume N ≤
      profileKernel N alpha p v x := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne x
  have hrow := (profileKernel_row_and_continuous hN ha haN hp hvC).1 x
  let c : ℝ := rieszConstant N alpha * (2 : ℝ) ^ (alpha - (N : ℝ))
  have hleft : Integrable (fun y => c * Endpoint.ballIndicator N y) (lebesgue N) :=
    (ballIndicator_integrable N).const_mul c
  have hle : ∀ᵐ y ∂lebesgue N,
      c * Endpoint.ballIndicator N y ≤ rieszKernel N alpha (x - y) * profileDensity p v y := by
    filter_upwards [hne] with y hyx
    by_cases hy : y ∈ unitBall N
    · have hxy : x - y ≠ 0 := fun h => hyx (sub_eq_zero.mp h).symm
      have hnorm : ‖x - y‖ ≤ 2 := by
        have hx' : ‖x‖ ≤ 1 := by simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
        have hy' : ‖y‖ ≤ 1 := by
          simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using
            (show y ∈ closedUnitBall N from Metric.ball_subset_closedBall hy)
        linarith [norm_sub_le x y]
      have hk : c ≤ rieszKernel N alpha (x - y) := by
        rw [rieszKernel_eq_of_ne_zero N alpha hxy]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hxy) hnorm (sub_nonpos.mpr haN.le))
          (rieszConstant_pos ha haN).le
      rw [Endpoint.ballIndicator, indicator_of_mem hy, mul_one]
      exact hk.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (profileDensity_one_le hp hv hy) (rieszKernel_nonneg ha haN (x - y)))
    · simp only [Endpoint.ballIndicator, profileDensity, indicator_of_notMem hy, mul_zero, le_refl]
  have h := integral_mono_ae hleft hrow hle
  rw [integral_const_mul, ballIndicator_integral] at h
  exact h

theorem profileKernel_pos {N : ℕ} (hN : 1 ≤ N) {alpha p : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 ≤ p) {v : Profile N}
    (hvC : ContinuousOn v (closedUnitBall N)) (hv : ∀ y ∈ closedUnitBall N, 1 ≤ v y)
    {x : Space N} (hx : x ∈ closedUnitBall N) : 0 < profileKernel N alpha p v x :=
  (mul_pos (mul_pos (rieszConstant_pos ha haN) (Real.rpow_pos_of_pos two_pos _))
    (ballVolume_pos N)).trans_le (profileKernel_lower hN ha haN hp hvC hv hx)

theorem profileKernel_eq_potential {params : Parameters} (hp : 0 < params.p)
    (v : Profile params.N) (x : Space params.N) :
    profileKernel params.N params.alpha params.p v x = potential params ((unitBall params.N).indicator v) x := by
  unfold profileKernel densityPotential potential
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ unitBall params.N
  · simp only [profileDensity, absPow, indicator_of_mem hy]
  · simp only [profileDensity, indicator_of_notMem hy, absPow, abs_zero,
      Real.zero_rpow hp.ne', mul_zero]

end TfcTf000.LargeQ
