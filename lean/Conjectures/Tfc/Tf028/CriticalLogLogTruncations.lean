import Conjectures.Tfc.Tf028.CriticalLogFarLimit
import Conjectures.Tfc.Tf028.CriticalLogPartialGauge
import Conjectures.Tfc.Tf028.CriticalLogTruncations
import Conjectures.Tfc.Tf028.CriticalLogUniformBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section



noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

private theorem compact_pair_measurable {N : ℕ} {f K : Profile N}
    (hm : AEStronglyMeasurable f (lebesgue N)) (hK : Measurable K) :
    AEStronglyMeasurable (AlphaZero.pairIntegrand K f f)
      ((lebesgue N).prod (lebesgue N)) := by
  have hfst : AEStronglyMeasurable (fun z : Space N × Space N => f z.1)
      ((lebesgue N).prod (lebesgue N)) :=
    hm.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := lebesgue N) (ν := lebesgue N))
  have hsnd : AEStronglyMeasurable (fun z : Space N × Space N => f z.2)
      ((lebesgue N).prod (lebesgue N)) :=
    hm.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := lebesgue N) (ν := lebesgue N))
  have hKm : Measurable (fun z : Space N × Space N => K (z.1 - z.2)) :=
    hK.comp (measurable_fst.sub measurable_snd)
  exact (hfst.mul hKm.aestronglyMeasurable).mul hsnd

private theorem compact_pair_norm_le {N : ℕ} {f K : Profile N} {R L C : ℝ}
    (hfn : ∀ x, 0 ≤ f x) (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hRL : 2 * R ≤ L) (hKnn : ∀ z, 0 ≤ K z)
    (hKbound : ∀ z, ‖z‖ ≤ L → K z ≤ C) (z : Space N × Space N) :
    ‖AlphaZero.pairIntegrand K f f z‖ ≤ C * (f z.1 * f z.2) := by
  by_cases hx : R < ‖z.1‖
  · simp only [AlphaZero.pairIntegrand, hs z.1 hx, zero_mul, mul_zero, norm_zero, le_refl]
  by_cases hy : R < ‖z.2‖
  · simp only [AlphaZero.pairIntegrand, hs z.2 hy, mul_zero, norm_zero, le_refl]
  have hzL : ‖z.1 - z.2‖ ≤ L := by
    calc
      _ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith only [le_of_not_gt hx, le_of_not_gt hy]
      _ ≤ L := hRL
  have hp : 0 ≤ AlphaZero.pairIntegrand K f f z :=
    mul_nonneg (mul_nonneg (hfn z.1) (hKnn (z.1 - z.2))) (hfn z.2)
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  calc
    _ ≤ f z.1 * C * f z.2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hKbound _ hzL) (hfn z.1)) (hfn z.2)
    _ = _ := by ring

/-- Compact support pays actual far integrability without a log-moment premise. -/
theorem bounded_compact_far_pair_integrable {N : ℕ} {f : Profile N} {B R : ℝ}
    (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (AlphaZero.pairIntegrand (farLogKernel N) f f)
      ((lebesgue N).prod (lebesgue N)) := by
  let L : ℝ := 2 + 2 * |R|
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [abs_nonneg R]
  have hRL : 2 * R ≤ L := by dsimp only [L]; linarith only [le_abs_self R]
  have hKbound (z : Space N) (hz : ‖z‖ ≤ L) : farLogKernel N z ≤ Real.log L := by
    apply le_of_tendsto (farDifferenceKernel_tendsto N z)
    filter_upwards [show ∀ᶠ epsilon : ℝ in 𝓝[>] 0, 0 < epsilon from self_mem_nhdsWithin]
      with epsilon he
    exact farDifferenceKernel_le_log_bound he hL hz
  have h1 : Integrable f (lebesgue N) :=
    memLp_one_iff_integrable.mp (CriticalProfile.bounded_compact_memLp hm hB hs 1)
  have hmajor : Integrable (fun z : Space N × Space N => Real.log L * (f z.1 * f z.2))
      ((lebesgue N).prod (lebesgue N)) := (h1.mul_prod h1).const_mul (Real.log L)
  exact hmajor.mono' (compact_pair_measurable hm (farLogKernel_measurable N))
    (Eventually.of_forall (compact_pair_norm_le (fun x => (hB x).1) hs hRL
      (farLogKernel_nonneg N) hKbound))


theorem bounded_compact_finite_far {N : ℕ} {f : Profile N} {B R : ℝ}
    (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    FiniteFarEnergy f := by
  have hi := bounded_compact_far_pair_integrable hm hB hs
  have hnn : 0 ≤ᵐ[(lebesgue N).prod (lebesgue N)]
      AlphaZero.pairIntegrand (farLogKernel N) f f :=
    Eventually.of_forall fun z =>
      mul_nonneg (mul_nonneg (hB z.1).1 (farLogKernel_nonneg N _)) (hB z.2).1
  exact ne_of_lt ((hasFiniteIntegral_iff_ofReal hnn).1 hi.2)


theorem bounded_compact_far_difference_tendsto {N : ℕ} {f : Profile N} {B R : ℝ}
    (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    Tendsto (fun epsilon : ℝ => farDifferenceEnergy epsilon f) (𝓝[>] 0)
      (𝓝 (extendedFarEnergy f).toReal) := by
  let L : ℝ := 2 + 2 * |R|
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [abs_nonneg R]
  have hRL : 2 * R ≤ L := by dsimp only [L]; linarith only [le_abs_self R]
  have h1 : Integrable f (lebesgue N) :=
    memLp_one_iff_integrable.mp (CriticalProfile.bounded_compact_memLp hm hB hs 1)
  have hmajor : Integrable (fun z : Space N × Space N => Real.log L * (f z.1 * f z.2))
      ((lebesgue N).prod (lebesgue N)) := (h1.mul_prod h1).const_mul (Real.log L)
  have hmeas : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) f f)
      ((lebesgue N).prod (lebesgue N)) :=
    Eventually.of_forall fun epsilon =>
      compact_pair_measurable hm (farDifferenceKernel_measurable N epsilon)
  have hbound : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, ∀ᵐ z ∂(lebesgue N).prod (lebesgue N),
      ‖AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) f f z‖ ≤
        Real.log L * (f z.1 * f z.2) := by
    filter_upwards [show ∀ᶠ epsilon : ℝ in 𝓝[>] 0, 0 < epsilon from self_mem_nhdsWithin]
      with epsilon he
    exact Eventually.of_forall (compact_pair_norm_le (fun x => (hB x).1) hs hRL
      (farDifferenceKernel_nonneg N he)
      (fun z hz => farDifferenceKernel_le_log_bound he hL hz))
  have hpoint : ∀ᵐ z ∂(lebesgue N).prod (lebesgue N), Tendsto
      (fun epsilon : ℝ => AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) f f z)
      (𝓝[>] 0) (𝓝 (AlphaZero.pairIntegrand (farLogKernel N) f f z)) := by
    apply Eventually.of_forall
    intro z
    exact ((farDifferenceKernel_tendsto N (z.1 - z.2)).const_mul (f z.1)).mul_const (f z.2)
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun z : Space N × Space N => Real.log L * (f z.1 * f z.2)) hmeas hbound hmajor hpoint
  have hfar := extendedFarEnergy_toReal_eq_pairEnergy
    (Eventually.of_forall fun x => (hB x).1) (bounded_compact_far_pair_integrable hm hB hs)
  simpa only [farDifferenceEnergy, AlphaZero.pairEnergy, hfar] using h

/-- The singular near quotient has a genuine fixed integrable product majorant. -/
theorem bounded_compact_near_difference_tendsto {N : ℕ} (hN : 1 ≤ N)
    {f : Profile N} {B R : ℝ} (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    Tendsto (fun epsilon : ℝ => nearDifferenceEnergy epsilon f) (𝓝[>] 0)
      (𝓝 (nearEnergy f)) := by
  have hdim : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  let d : ℝ := (N : ℝ) / 4
  have hd : 0 < d := div_pos hdim (by norm_num)
  have hd2 : d * 2 < (N : ℝ) := by dsimp only [d]; linarith only [hdim]
  let U : Profile N := fixedNearMajorant N d
  have h1 : MemLp f 1 (lebesgue N) := CriticalProfile.bounded_compact_memLp hm hB hs 1
  have h2 : MemLp f (ENNReal.ofReal (2 : ℝ)) (lebesgue N) :=
    CriticalProfile.bounded_compact_memLp hm hB hs _
  have hU : MemLp U (ENNReal.ofReal (dualExponent 2)) (lebesgue N) := by
    simpa only [dualExponent, show (2 : ℝ) / (2 - 1) = 2 from by norm_num] using
      fixedNearMajorant_memLp hN (by norm_num : (0 : ℝ) < 2) hd2
  have hmajor : Integrable (AlphaZero.pairIntegrand U f f)
      ((lebesgue N).prod (lebesgue N)) :=
    pair_integrable_of_one_beta (by norm_num : (1 : ℝ) < 2) h1 h2 h1 h2 hU
  have hmeas : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) f f)
      ((lebesgue N).prod (lebesgue N)) :=
    Eventually.of_forall fun epsilon =>
      compact_pair_measurable hm (nearDifferenceKernel_measurable N epsilon)
  have hbound : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, ∀ᵐ z ∂(lebesgue N).prod (lebesgue N),
      ‖AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) f f z‖ ≤
        AlphaZero.pairIntegrand U f f z := by
    have hpos : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, 0 < epsilon := self_mem_nhdsWithin
    have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, epsilon < d :=
      (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos, hsmall] with epsilon he hed
    apply Eventually.of_forall
    intro z
    change |f z.1 * nearDifferenceKernel N epsilon (z.1 - z.2) * f z.2| ≤
      f z.1 * U (z.1 - z.2) * f z.2
    rw [abs_mul, abs_mul, abs_of_nonneg (hB z.1).1, abs_of_nonneg (hB z.2).1]
    have hk : |nearDifferenceKernel N epsilon (z.1 - z.2)| ≤ U (z.1 - z.2) := by
      have hraw := nearDifferenceKernel_norm_le N he hd hed.le (z.1 - z.2)
      rw [Real.norm_eq_abs] at hraw
      dsimp only [U, fixedNearMajorant]
      convert hraw using 1 <;> rfl
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (hB z.1).1) (hB z.2).1
  have hpoint : ∀ᵐ z ∂(lebesgue N).prod (lebesgue N), Tendsto
      (fun epsilon : ℝ => AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) f f z)
      (𝓝[>] 0) (𝓝 (AlphaZero.pairIntegrand (nearLogKernel N) f f z)) := by
    apply Eventually.of_forall
    intro z
    exact ((nearDifferenceKernel_tendsto N (z.1 - z.2)).const_mul (f z.1)).mul_const (f z.2)
  exact tendsto_integral_filter_of_dominated_convergence
    (AlphaZero.pairIntegrand U f f) hmeas hbound hmajor hpoint


theorem partial_raw_density_split {N : ℕ} (hN : 1 ≤ N) {epsilon : ℝ}
    (he : 0 < epsilon) {f : Profile N} (hnn : NonnegativeAE f)
    (h1 : MemLp f 1 (lebesgue N))
    (hn : Integrable (AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) f f)
      ((lebesgue N).prod (lebesgue N)))
    (hf : Integrable (AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) f f)
      ((lebesgue N).prod (lebesgue N))) :
    rawDensityEnergy epsilon f = (localLq 1 f) ^ 2 +
      epsilon * (nearDifferenceEnergy epsilon f - farDifferenceEnergy epsilon f) := by
  have hi := memLp_one_iff_integrable.mp h1
  have hconst : Integrable (fun z : Space N × Space N => f z.1 * f z.2)
      ((lebesgue N).prod (lebesgue N)) := hi.mul_prod hi
  have heq : AlphaZero.pairIntegrand (rawRieszKernel N epsilon) f f =ᵐ[
      (lebesgue N).prod (lebesgue N)]
      (fun z => f z.1 * f z.2 + epsilon *
        (AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) f f z -
          AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) f f z)) := by
    filter_upwards [pair_difference_ne_zero_ae hN] with z hz
    simp only [AlphaZero.pairIntegrand, rawRieszKernel_difference_identity N he hz]
    ring
  have hsub : Integrable (fun z : Space N × Space N =>
      AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) f f z -
        AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) f f z)
      ((lebesgue N).prod (lebesgue N)) := hn.sub hf
  have hscaled : Integrable (fun z : Space N × Space N => epsilon *
      (AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) f f z -
        AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) f f z))
      ((lebesgue N).prod (lebesgue N)) := hsub.const_mul epsilon
  have hsubint : (∫ z, AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) f f z -
      AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) f f z
      ∂((lebesgue N).prod (lebesgue N))) =
      nearDifferenceEnergy epsilon f - farDifferenceEnergy epsilon f := by
    simpa only [Pi.sub_apply, nearDifferenceEnergy, farDifferenceEnergy,
      AlphaZero.pairEnergy] using integral_sub hn hf
  have hmass : (∫ x, f x ∂lebesgue N) = localLq 1 f := by
    apply integral_congr_ae
    filter_upwards [hnn] with x hx
    change f x = |f x| ^ (1 : ℝ)
    rw [Real.rpow_one, abs_of_nonneg hx]
  calc
    _ = ∫ z, f z.1 * f z.2 + epsilon *
        (AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) f f z -
          AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) f f z)
        ∂((lebesgue N).prod (lebesgue N)) := integral_congr_ae heq
    _ = (∫ z, f z.1 * f z.2 ∂((lebesgue N).prod (lebesgue N))) + epsilon *
        (nearDifferenceEnergy epsilon f - farDifferenceEnergy epsilon f) := by
      rw [integral_add hconst hscaled, integral_const_mul, hsubint]
    _ = _ := by rw [integral_prod_mul, hmass]; ring


theorem bounded_compact_partial_first_order_tendsto {N : ℕ} (hN : 1 ≤ N)
    {f : Profile N} {B R : ℝ} (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    FiniteFarEnergy f ∧ Tendsto
      (fun epsilon : ℝ => (rawDensityEnergy epsilon f - (localLq 1 f) ^ 2) / epsilon)
      (𝓝[>] 0) (𝓝 (nearEnergy f - (extendedFarEnergy f).toReal)) := by
  have h1 : MemLp f 1 (lebesgue N) := CriticalProfile.bounded_compact_memLp hm hB hs 1
  have h2 : MemLp f (ENNReal.ofReal (2 : ℝ)) (lebesgue N) :=
    CriticalProfile.bounded_compact_memLp hm hB hs _
  have hdim : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  let d : ℝ := (N : ℝ) / 4
  have hd : 0 < d := div_pos hdim (by norm_num)
  have hd2 : d * 2 < (N : ℝ) := by dsimp only [d]; linarith only [hdim]
  have hpos : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, 0 < epsilon := self_mem_nhdsWithin
  have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, epsilon < d :=
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
  have hactual : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      nearDifferenceEnergy epsilon f - farDifferenceEnergy epsilon f =
        (rawDensityEnergy epsilon f - (localLq 1 f) ^ 2) / epsilon := by
    filter_upwards [hpos, hsmall] with epsilon he hed
    have hK : MemLp (nearDifferenceKernel N epsilon)
        (ENNReal.ofReal (dualExponent 2)) (lebesgue N) := by
      simpa only [dualExponent, show (2 : ℝ) / (2 - 1) = 2 from by norm_num] using
        nearDifferenceKernel_memLp hN he hd hed.le (by norm_num : (0 : ℝ) < 2) hd2
    have hn := pair_integrable_of_one_beta (by norm_num : (1 : ℝ) < 2) h1 h2 h1 h2 hK
    have hf : Integrable (AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) f f)
        ((lebesgue N).prod (lebesgue N)) :=
      AlphaZero.pairIntegrable_L1_bounded (memLp_one_iff_integrable.mp h1)
        (farDifferenceKernel_measurable N epsilon) (inv_nonneg.mpr he.le)
        (fun z => by simpa only [Real.norm_eq_abs] using farDifferenceKernel_norm_le N he z)
    rw [partial_raw_density_split hN he (Eventually.of_forall fun x => (hB x).1) h1 hn hf]
    field_simp [he.ne'] <;> ring
  exact ⟨bounded_compact_finite_far hm hB hs,
    ((bounded_compact_near_difference_tendsto hN hm hB hs).sub
      (bounded_compact_far_difference_tendsto hm hB hs)).congr' hactual⟩

end TfcTf000.CriticalLog
end
end


section



noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

def restoredLogValue {N : ℕ} (beta : ℝ) (f : Profile N) : ℝ :=
  (nearEnergy f - (extendedFarEnergy f).toReal) / (localLq 1 f) ^ 2 +
    (beta * Real.log (localLq 1 f) - Real.log (localLq beta f)) /
      ((N : ℝ) * (beta - 1))

theorem densityTrialDenominator_zero (N : ℕ) (beta A B : ℝ) :
    densityTrialDenominator N beta 0 A B = A ^ 2 := by
  simp only [densityTrialDenominator, densityMassExponent, densityLocalExponent,
    mul_zero, zero_div, sub_zero, Real.rpow_zero, Real.rpow_two, mul_one]

/-- The actual derivative of the literal original changed-beta denominator. -/
theorem densityTrialDenominator_hasDerivAt_zero (N : ℕ) (beta : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (fun epsilon : ℝ => densityTrialDenominator N beta epsilon A B)
      (A ^ 2 * (-(dualExponent beta * Real.log A) / (N : ℝ) +
        Real.log B / ((N : ℝ) * (beta - 1)))) 0 := by
  have hEA : HasDerivAt (fun epsilon : ℝ => densityMassExponent N beta epsilon)
      (-(dualExponent beta / (N : ℝ))) 0 := by
    have hmul : HasDerivAt (fun epsilon : ℝ => dualExponent beta * epsilon)
        (dualExponent beta) 0 := hasDerivAt_const_mul (dualExponent beta)
    exact (hmul.div_const (N : ℝ)).const_sub 2
  have hEB : HasDerivAt (fun epsilon : ℝ => densityLocalExponent N beta epsilon)
      (1 / ((N : ℝ) * (beta - 1))) 0 :=
    (hasDerivAt_id (0 : ℝ)).div_const ((N : ℝ) * (beta - 1))
  have h := (hEA.const_rpow hA).mul (hEB.const_rpow hB)
  change HasDerivAt (fun epsilon : ℝ => densityTrialDenominator N beta epsilon A B) _ 0 at h
  apply h.congr_deriv
  simp only [densityMassExponent, densityLocalExponent, mul_zero, zero_div,
    sub_zero, Real.rpow_zero, Real.rpow_two, one_mul, mul_one]
  ring


theorem density_quotient_first_order_tendsto {N : ℕ} (hN : 1 ≤ N)
    {beta A B J : ℝ} (hb : 1 < beta) (hA : 0 < A) (hB : 0 < B)
    {E : ℝ → ℝ} (hE : Tendsto (fun epsilon : ℝ => (E epsilon - A ^ 2) / epsilon)
      (𝓝[>] 0) (𝓝 J)) :
    Tendsto (fun epsilon : ℝ =>
      (E epsilon / densityTrialDenominator N beta epsilon A B - 1) / epsilon)
      (𝓝[>] 0) (𝓝 (J / A ^ 2 +
        (beta * Real.log A - Real.log B) / ((N : ℝ) * (beta - 1)))) := by
  let D : ℝ → ℝ := fun epsilon => densityTrialDenominator N beta epsilon A B
  let L : ℝ := A ^ 2 * (-(dualExponent beta * Real.log A) / (N : ℝ) +
    Real.log B / ((N : ℝ) * (beta - 1)))
  have hD : HasDerivAt D L 0 := densityTrialDenominator_hasDerivAt_zero N beta hA hB
  have hD0 : D 0 = A ^ 2 := densityTrialDenominator_zero N beta A B
  have hDs : Tendsto (fun epsilon : ℝ => (D epsilon - A ^ 2) / epsilon)
      (𝓝[>] 0) (𝓝 L) := by
    simpa only [zero_add, hD0, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hD.tendsto_slope_zero_right
  have hDc : Tendsto D (𝓝[>] 0) (𝓝 (A ^ 2)) := by
    simpa only [hD0] using hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA.ne'
  have hlim := (hE.sub hDs).div hDc hA2
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hvalue : (J - L) / A ^ 2 = J / A ^ 2 +
      (beta * Real.log A - Real.log B) / ((N : ℝ) * (beta - 1)) := by
    dsimp only [L, dualExponent]
    field_simp [hA.ne', hNr.ne', (sub_pos.mpr hb).ne'] <;> ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [show ∀ᶠ epsilon : ℝ in 𝓝[>] 0, 0 < epsilon from self_mem_nhdsWithin]
    with epsilon he
  have hDp : 0 < D epsilon := densityTrialDenominator_pos hA hB
  change ((E epsilon - A ^ 2) / epsilon - (D epsilon - A ^ 2) / epsilon) / D epsilon =
    (E epsilon / D epsilon - 1) / epsilon
  field_simp [he.ne', hDp.ne'] <;> ring

/-- The actual raw compact-trial energy tends to its true positive mass square. -/
theorem bounded_compact_raw_density_tendsto {N : ℕ} (hN : 1 ≤ N)
    {f : Profile N} {B R : ℝ} (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    Tendsto (fun epsilon : ℝ => rawDensityEnergy epsilon f) (𝓝[>] 0)
      (𝓝 ((localLq 1 f) ^ 2)) := by
  have hJ := (bounded_compact_partial_first_order_tendsto hN hm hB hs).2
  have hid : Tendsto (fun epsilon : ℝ => epsilon) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun epsilon : ℝ =>
      epsilon * ((rawDensityEnergy epsilon f - (localLq 1 f) ^ 2) / epsilon) +
        (localLq 1 f) ^ 2) (𝓝[>] 0) (𝓝 ((localLq 1 f) ^ 2)) := by
    simpa only [zero_mul, zero_add] using (hid.mul hJ).add_const ((localLq 1 f) ^ 2)
  apply hlim.congr'
  filter_upwards [show ∀ᶠ epsilon : ℝ in 𝓝[>] 0, 0 < epsilon from self_mem_nhdsWithin]
    with epsilon he
  field_simp [he.ne'] <;> ring

/-- The SAME named original gauge is actually legal eventually, and its
true first-order energy converges to exactly the source logarithmic gain. -/
theorem bounded_compact_restored_trial_tendsto {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {f : Profile N} {B R : ℝ}
    (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hA : 0 < localLq 1 f) (hBeta : 0 < localLq beta f) :
    FiniteFarEnergy f ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] 0, DensityClass N beta (densityGauge beta epsilon f)) ∧
      Tendsto (fun epsilon : ℝ => firstOrderEnergy epsilon (densityGauge beta epsilon f))
        (𝓝[>] 0) (𝓝 (restoredLogValue beta f)) := by
  have hpartial := bounded_compact_partial_first_order_tendsto hN hm hB hs
  have hq := density_quotient_first_order_tendsto hN hb hA hBeta hpartial.2
  have h1 : MemLp f 1 (lebesgue N) := CriticalProfile.bounded_compact_memLp hm hB hs 1
  have hbeta : MemLp f (ENNReal.ofReal beta) (lebesgue N) :=
    CriticalProfile.bounded_compact_memLp hm hB hs _
  have hpositive : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, 0 < rawDensityEnergy epsilon f :=
    (bounded_compact_raw_density_tendsto hN hm hB hs).eventually (lt_mem_nhds (sq_pos_of_pos hA))
  have hdim : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have ht : 0 < dualExponent beta := zero_lt_one.trans (dualExponent_gt_one hb)
  let d : ℝ := (N : ℝ) / (2 * dualExponent beta)
  have hd : 0 < d := div_pos hdim (mul_pos (by norm_num) ht)
  have hdt : d * dualExponent beta < (N : ℝ) := by
    have heq : d * dualExponent beta = (N : ℝ) / 2 := by
      dsimp only [d]
      field_simp [ht.ne'] <;> ring
    rw [heq]
    linarith only [hdim]
  have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, epsilon < d :=
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
  have hdata : ∀ᶠ epsilon : ℝ in 𝓝[>] 0,
      DensityClass N beta (densityGauge beta epsilon f) ∧
        rawDensityEnergy epsilon (densityGauge beta epsilon f) =
          rawDensityEnergy epsilon f /
            densityTrialDenominator N beta epsilon (localLq 1 f) (localLq beta f) := by
    filter_upwards [self_mem_nhdsWithin, hsmall, hpositive] with epsilon he heSmall hePositive
    have he0 : 0 < epsilon := he
    have hedual : epsilon * dualExponent beta < (N : ℝ) :=
      (mul_le_mul_of_nonneg_right heSmall.le ht.le).trans_lt hdt
    have hactual := densityGauge_data hN hb he0 hedual
      (Eventually.of_forall fun x => (hB x).1) h1 hbeta hePositive
    exact hactual.2.2
  refine ⟨hpartial.1, hdata.mono (fun _ h => h.1), ?_⟩
  change Tendsto _ _ (𝓝 (restoredLogValue beta f)) at hq
  apply hq.congr'
  filter_upwards [hdata] with epsilon hactual
  simp only [firstOrderEnergy, hactual.2]

end TfcTf000.CriticalLog
end
end


section

/-!
# Actual logarithmic recovery of every full nonradial competitor

F045 / TF028, original Section 3. The already paid literal ball-and-height
truncations, point convergence, support and two moment limits are reused.
The genuine full-class near integral and the actual finite extended far
branch supply the common product majorants. No boundedness, support,
radiality, convergence or logarithmic moment is added to the competing
L1/Lbeta class. The infinite-far branch remains literal bottom and is
handled by the subsequent original-ground global comparison consumer.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- Finite extended far energy pays actual real product integrability. -/
theorem DensityClass.far_log_pair_integrable {N : ℕ} {beta : ℝ} {rho : Profile N}
    (hrho : DensityClass N beta rho) (hfinite : FiniteFarEnergy rho) :
    Integrable (AlphaZero.pairIntegrand (farLogKernel N) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hfst : AEStronglyMeasurable (fun z : Space N × Space N => rho z.1)
      ((lebesgue N).prod (lebesgue N)) :=
    hrho.memLp_one.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := lebesgue N) (ν := lebesgue N))
  have hsnd : AEStronglyMeasurable (fun z : Space N × Space N => rho z.2)
      ((lebesgue N).prod (lebesgue N)) :=
    hrho.memLp_one.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := lebesgue N) (ν := lebesgue N))
  have hK : Measurable (fun z : Space N × Space N => farLogKernel N (z.1 - z.2)) :=
    (farLogKernel_measurable N).comp (measurable_fst.sub measurable_snd)
  have hmeas : AEStronglyMeasurable (AlphaZero.pairIntegrand (farLogKernel N) rho rho)
      ((lebesgue N).prod (lebesgue N)) := (hfst.mul hK.aestronglyMeasurable).mul hsnd
  have hnnfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hnnsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hnn : 0 ≤ᵐ[(lebesgue N).prod (lebesgue N)]
      AlphaZero.pairIntegrand (farLogKernel N) rho rho := by
    filter_upwards [hnnfst, hnnsnd] with z hx hy
    have hx0 : 0 ≤ rho z.1 := hx
    have hy0 : 0 ≤ rho z.2 := hy
    exact mul_nonneg (mul_nonneg hx0 (farLogKernel_nonneg N _)) hy0
  exact ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 (lt_top_iff_ne_top.mpr hfinite)⟩

private theorem truncation_pair_dominated {N : ℕ} {K rho : Profile N}
    (hK : ∀ z, 0 ≤ K z) (hnn : NonnegativeAE rho) (j : ℕ) :
    ∀ᵐ z ∂(lebesgue N).prod (lebesgue N),
      ‖AlphaZero.pairIntegrand K (CriticalProfile.densityTruncation rho j)
          (CriticalProfile.densityTruncation rho j) z‖ ≤ AlphaZero.pairIntegrand K rho rho z := by
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hnn
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hnn
  filter_upwards [hfst, hsnd] with z hx hy
  have hx0 : 0 ≤ rho z.1 := hx
  have hy0 : 0 ≤ rho z.2 := hy
  have htx := (CriticalProfile.densityTruncation_bounds rho j z.1).1
  have hty := (CriticalProfile.densityTruncation_bounds rho j z.2).1
  have hk : 0 ≤ K (z.1 - z.2) := hK _
  have hp : 0 ≤ AlphaZero.pairIntegrand K (CriticalProfile.densityTruncation rho j)
      (CriticalProfile.densityTruncation rho j) z := mul_nonneg (mul_nonneg htx hk) hty
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  change CriticalProfile.densityTruncation rho j z.1 * K (z.1 - z.2) *
      CriticalProfile.densityTruncation rho j z.2 ≤ rho z.1 * K (z.1 - z.2) * rho z.2
  exact mul_le_mul (mul_le_mul_of_nonneg_right (CriticalProfile.densityTruncation_le hx0 j) hk)
    (CriticalProfile.densityTruncation_le hy0 j) hty (mul_nonneg hx0 hk)

private theorem truncation_pair_point_tendsto {N : ℕ} (K : Profile N) {rho : Profile N}
    (hnn : NonnegativeAE rho) : ∀ᵐ z ∂(lebesgue N).prod (lebesgue N), Tendsto
      (fun j => AlphaZero.pairIntegrand K (CriticalProfile.densityTruncation rho j)
        (CriticalProfile.densityTruncation rho j) z) atTop
      (𝓝 (AlphaZero.pairIntegrand K rho rho z)) := by
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hnn
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hnn
  filter_upwards [hfst, hsnd] with z hx hy
  have hx0 : 0 ≤ rho z.1 := hx
  have hy0 : 0 ≤ rho z.2 := hy
  exact ((CriticalProfile.densityTruncation_point_tendsto hx0).mul_const
    (K (z.1 - z.2))).mul (CriticalProfile.densityTruncation_point_tendsto hy0)

/-- Genuine logarithmic pair DCT in the true finite branch of EVERY competitor. -/
theorem DensityClass.densityTruncation_log_energy_tendsto {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hrho : DensityClass N beta rho)
    (hfinite : FiniteFarEnergy rho) :
    (∀ j : ℕ, FiniteFarEnergy (CriticalProfile.densityTruncation rho j)) ∧
      Tendsto (fun j => nearEnergy (CriticalProfile.densityTruncation rho j) -
        (extendedFarEnergy (CriticalProfile.densityTruncation rho j)).toReal) atTop
        (𝓝 (nearEnergy rho - (extendedFarEnergy rho).toReal)) := by
  let f : ℕ → Profile N := fun j => CriticalProfile.densityTruncation rho j
  have hm (j : ℕ) : AEStronglyMeasurable (f j) (lebesgue N) :=
    CriticalProfile.densityTruncation_measurable hrho.memLp_one.aestronglyMeasurable j
  have h1 (j : ℕ) : MemLp (f j) 1 (lebesgue N) :=
    CriticalProfile.bounded_compact_memLp (hm j)
      (CriticalProfile.densityTruncation_bounds rho j)
      (CriticalProfile.densityTruncation_zero_exterior rho j) 1
  have hbeta (j : ℕ) : MemLp (f j) (ENNReal.ofReal beta) (lebesgue N) :=
    CriticalProfile.bounded_compact_memLp (hm j)
      (CriticalProfile.densityTruncation_bounds rho j)
      (CriticalProfile.densityTruncation_zero_exterior rho j) _
  have hn (j : ℕ) : Integrable (AlphaZero.pairIntegrand (nearLogKernel N) (f j) (f j))
      ((lebesgue N).prod (lebesgue N)) :=
    TfcTf000.CriticalLog.near_pair_integrable hN hb (h1 j) (hbeta j) (h1 j) (hbeta j)
  have hf (j : ℕ) : Integrable (AlphaZero.pairIntegrand (farLogKernel N) (f j) (f j))
      ((lebesgue N).prod (lebesgue N)) :=
    bounded_compact_far_pair_integrable (hm j)
      (CriticalProfile.densityTruncation_bounds rho j)
      (CriticalProfile.densityTruncation_zero_exterior rho j)
  have hnear : Tendsto (fun j => nearEnergy (f j)) atTop (𝓝 (nearEnergy rho)) :=
    tendsto_integral_of_dominated_convergence
      (AlphaZero.pairIntegrand (nearLogKernel N) rho rho)
      (fun j => (hn j).aestronglyMeasurable) (hrho.near_pair_integrable hN hb)
      (truncation_pair_dominated (nearLogKernel_nonneg N) hrho.nonnegative)
      (truncation_pair_point_tendsto (nearLogKernel N) hrho.nonnegative)
  have hfar : Tendsto (fun j => AlphaZero.pairEnergy (farLogKernel N) (f j) (f j))
      atTop (𝓝 (AlphaZero.pairEnergy (farLogKernel N) rho rho)) :=
    tendsto_integral_of_dominated_convergence
      (AlphaZero.pairIntegrand (farLogKernel N) rho rho)
      (fun j => (hf j).aestronglyMeasurable) (hrho.far_log_pair_integrable hfinite)
      (truncation_pair_dominated (farLogKernel_nonneg N) hrho.nonnegative)
      (truncation_pair_point_tendsto (farLogKernel N) hrho.nonnegative)
  have hfarReal : Tendsto (fun j => (extendedFarEnergy (f j)).toReal) atTop
      (𝓝 (extendedFarEnergy rho).toReal) := by
    rw [extendedFarEnergy_toReal_eq_pairEnergy hrho.nonnegative (hrho.far_log_pair_integrable hfinite)]
    apply hfar.congr'
    apply Eventually.of_forall
    intro j
    exact (extendedFarEnergy_toReal_eq_pairEnergy
      (Eventually.of_forall fun x => (CriticalProfile.densityTruncation_bounds rho j x).1)
      (hf j)).symm
  refine ⟨?_, hnear.sub hfarReal⟩
  intro j
  exact bounded_compact_finite_far (hm j)
    (CriticalProfile.densityTruncation_bounds rho j)
    (CriticalProfile.densityTruncation_zero_exterior rho j)

/-- The actual restoring values of the same truncations recover EVERY finite
extended competitor, with both true positive moments paid eventually. -/
theorem DensityClass.densityTruncation_restoredLogValue_tendsto {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hrho : DensityClass N beta rho)
    (hfinite : FiniteFarEnergy rho) :
    (∀ j : ℕ, FiniteFarEnergy (CriticalProfile.densityTruncation rho j)) ∧
      (∀ᶠ j in atTop, 0 < localLq 1 (CriticalProfile.densityTruncation rho j) ∧
        0 < localLq beta (CriticalProfile.densityTruncation rho j)) ∧
      Tendsto (fun j => restoredLogValue beta (CriticalProfile.densityTruncation rho j))
        atTop (𝓝 (nearEnergy rho - (extendedFarEnergy rho).toReal)) := by
  have h1 : MemLp rho (ENNReal.ofReal (1 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_one] using hrho.memLp_one
  have hA : Tendsto (fun j => localLq 1 (CriticalProfile.densityTruncation rho j))
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [hrho.localLq_one_eq_one] using
      CriticalProfile.densityTruncation_power_tendsto (by norm_num : (0 : ℝ) < 1)
        hrho.nonnegative h1
  have hB : Tendsto (fun j => localLq beta (CriticalProfile.densityTruncation rho j))
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [hrho.beta_moment] using
      CriticalProfile.densityTruncation_power_tendsto (zero_lt_one.trans hb)
        hrho.nonnegative hrho.memLp_beta
  have hApow : Tendsto (fun j => (localLq 1 (CriticalProfile.densityTruncation rho j)) ^ 2)
      atTop (𝓝 (1 : ℝ)) := by simpa only [one_pow] using hA.pow 2
  have hlogA : Tendsto (fun j => Real.log (localLq 1 (CriticalProfile.densityTruncation rho j)))
      atTop (𝓝 (0 : ℝ)) := by simpa only [Real.log_one] using hA.log one_ne_zero
  have hlogB : Tendsto (fun j => Real.log (localLq beta (CriticalProfile.densityTruncation rho j)))
      atTop (𝓝 (0 : ℝ)) := by simpa only [Real.log_one] using hB.log one_ne_zero
  have hJ := hrho.densityTruncation_log_energy_tendsto hN hb hfinite
  refine ⟨hJ.1, (hA.eventually (lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))).and
    (hB.eventually (lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))), ?_⟩
  have hlim := (hJ.2.div hApow one_ne_zero).add
    (((hlogA.const_mul beta).sub hlogB).div_const ((N : ℝ) * (beta - 1)))
  simpa only [restoredLogValue, Pi.div_apply, div_one, mul_zero, sub_zero, zero_div, add_zero] using hlim

end TfcTf000.CriticalLog
end
end
