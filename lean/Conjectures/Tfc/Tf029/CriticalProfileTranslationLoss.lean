import Conjectures.Tfc.Tf029.CriticalProfileSmallCore
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed nonzero translations of a possibly concentrating error

F042 / TF029, original (4.1). The bounded L2 error is split on a literal
closed core ball and its exterior. Its core and translated core have
DISJOINT supports for 2 delta < norm(z), proved in the actual Euclidean
space. Every exterior cross term is controlled by the frozen integral
Cauchy--Schwarz. Mixed terms use the derived small-core weak pairings and
an actual Haar translation identity. No recovered limit norm, assumed
correlation limit or no-concentration premise appears.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- Actual Haar transport for the mixed integral, including signed profiles. -/
theorem crossCorrelation_swap {N : ℕ} (f g : Profile N) (z : Space N) :
    AlphaZero.crossCorrelation f g z = AlphaZero.crossCorrelation g f (-z) := by
  unfold AlphaZero.crossCorrelation
  calc
    _ = ∫ x, (fun y => g y * f (y + z)) (x - z) ∂lebesgue N := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [sub_add_cancel]
      exact mul_comm _ _
    _ = ∫ y, g y * f (y + z) ∂lebesgue N :=
      integral_sub_right_eq_self (fun y => g y * f (y + z)) z
    _ = _ := by simp only [sub_neg_eq_add]

/-- The core correlation is identically zero by the literal disjoint supports. -/
theorem correlation_core_eq_zero {N : ℕ} (f : Profile N) {delta : ℝ} {z : Space N}
    (hsep : 2 * delta < ‖z‖) :
    AlphaZero.correlation ((Metric.closedBall (0 : Space N) delta).indicator f) z = 0 := by
  classical
  unfold AlphaZero.correlation
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases hx : x ∈ Metric.closedBall (0 : Space N) delta
  · by_cases hxz : x - z ∈ Metric.closedBall (0 : Space N) delta
    · have hxnorm : ‖x‖ ≤ delta := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      have hxznorm : ‖x - z‖ ≤ delta := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hxz
      have hzle : ‖z‖ ≤ 2 * delta := by
        calc
          _ = ‖x - (x - z)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      exact False.elim (hsep.not_ge hzle)
    · simp only [indicator_of_notMem hxz, mul_zero, Pi.zero_apply]
  · simp only [indicator_of_notMem hx, zero_mul, Pi.zero_apply]

/-- Exact complement decomposition; no annulus boundary measure is required. -/
theorem sub_core_eq_exterior {N : ℕ} (f : Profile N) (delta : ℝ) :
    f - (Metric.closedBall (0 : Space N) delta).indicator f =
      (exteriorSet N delta).indicator f := by
  classical
  funext x
  by_cases hx : x ∈ Metric.closedBall (0 : Space N) delta
  · have hext : x ∉ exteriorSet N delta := by
      simpa only [Metric.mem_closedBall, dist_zero_right, exteriorSet, mem_setOf_eq, not_lt] using hx
    simp only [Pi.sub_apply, indicator_of_mem hx, indicator_of_notMem hext, sub_self]
  · have hext : x ∈ exteriorSet N delta := by
      simpa only [Metric.mem_closedBall, dist_zero_right, exteriorSet, mem_setOf_eq, not_le] using hx
    simp only [Pi.sub_apply, indicator_of_notMem hx, indicator_of_mem hext, sub_zero]

/-- Every term containing the actual exterior error has a Cauchy--Schwarz bound. -/
theorem correlation_exterior_bound {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) {delta : ℝ} {z : Space N}
    (hsep : 2 * delta < ‖z‖) :
    |AlphaZero.correlation f z| ≤ 2 * massL2 f ^ ((1 : ℝ) / 2) *
      exteriorL2Mass delta f ^ ((1 : ℝ) / 2) := by
  let fc : Profile N := (Metric.closedBall (0 : Space N) delta).indicator f
  let fe : Profile N := (exteriorSet N delta).indicator f
  have hfc : MemLp fc 2 (lebesgue N) := hf.indicator measurableSet_closedBall.nullMeasurableSet
  have hfe : MemLp fe 2 (lebesgue N) := hf.indicator (exteriorSet_measurable N delta).nullMeasurableSet
  have hz : AlphaZero.correlation fc z = 0 := correlation_core_eq_zero f hsep
  have heq : f - fc = fe := sub_core_eq_exterior f delta
  have hexp := AlphaZero.correlation_sub_cross hf hfc z
  rw [hz, sub_zero, heq] at hexp
  have hc : massL2 fc ≤ massL2 f := massL2_indicator_le hf
    (show MeasurableSet (Metric.closedBall (0 : Space N) delta) from measurableSet_closedBall)
  have hr := Real.rpow_le_rpow (massL2_nonneg fc) hc (by norm_num : (0 : ℝ) ≤ 1 / 2)
  calc
    _ = |AlphaZero.crossCorrelation fe f z + AlphaZero.crossCorrelation fc fe z| := by rw [hexp]
    _ ≤ |AlphaZero.crossCorrelation fe f z| + |AlphaZero.crossCorrelation fc fe z| := abs_add_le _ _
    _ ≤ massL2 fe ^ ((1 : ℝ) / 2) * massL2 f ^ ((1 : ℝ) / 2) +
        massL2 fc ^ ((1 : ℝ) / 2) * massL2 fe ^ ((1 : ℝ) / 2) := by
      exact add_le_add (AlphaZero.crossCorrelation_abs_le hfe hf z)
        (AlphaZero.crossCorrelation_abs_le hfc hfe z)
    _ ≤ massL2 fe ^ ((1 : ℝ) / 2) * massL2 f ^ ((1 : ℝ) / 2) +
        massL2 f ^ ((1 : ℝ) / 2) * massL2 fe ^ ((1 : ℝ) / 2) := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hr
        (Real.rpow_nonneg (massL2_nonneg fe) ((1 : ℝ) / 2)))
    _ = _ := by change _ = 2 * massL2 f ^ ((1 : ℝ) / 2) * massL2 fe ^ ((1 : ℝ) / 2); ring

/-- A fixed NONZERO displacement kills the error correlation, even before
its full L2 mass has been recovered. -/
theorem correlation_tendsto_zero_of_exterior {N : ℕ} {f : ℕ → Profile N} {B : ℝ}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hB : ∀ n, massL2 (f n) ≤ B)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Mass delta (f n)) atTop (𝓝 0))
    {z : Space N} (hz : z ≠ 0) :
    Tendsto (fun n => AlphaZero.correlation (f n) z) atTop (𝓝 0) := by
  let delta : ℝ := ‖z‖ / 4
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdelta : 0 < delta := div_pos hzpos (by norm_num)
  have hsep : 2 * delta < ‖z‖ := by dsimp [delta]; linarith
  have hmodulus : Tendsto (fun n => 2 * B ^ ((1 : ℝ) / 2) *
      exteriorL2Mass delta (f n) ^ ((1 : ℝ) / 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      ((hexterior delta hdelta).rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (2 * B ^ ((1 : ℝ) / 2))
  have hbound : ∀ᶠ n in atTop, |AlphaZero.correlation (f n) z| ≤
      2 * B ^ ((1 : ℝ) / 2) * exteriorL2Mass delta (f n) ^ ((1 : ℝ) / 2) := by
    filter_upwards with n
    have hr := Real.rpow_le_rpow (massL2_nonneg (f n)) (hB n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact (correlation_exterior_bound (hf n) hsep).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num))
        (Real.rpow_nonneg (massL2_nonneg ((exteriorSet N delta).indicator (f n)))
          ((1 : ℝ) / 2)))
  have habs := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmodulus
    (Eventually.of_forall fun _ => abs_nonneg _) hbound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs, sub_zero] using habs

/-- The literal bilinear expansion, paid by actual finite product integrals. -/
theorem correlation_error_expansion {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    AlphaZero.correlation f z - AlphaZero.correlation g z =
      AlphaZero.correlation (f - g) z + AlphaZero.crossCorrelation (f - g) g z +
        AlphaZero.crossCorrelation g (f - g) z := by
  have hd := hf.sub hg
  have hi1 := AlphaZero.correlation_integrable hd z
  have hi2 := AlphaZero.crossCorrelation_integrable hd hg z
  have hfirst : AlphaZero.crossCorrelation (f - g) f z =
      AlphaZero.correlation (f - g) z + AlphaZero.crossCorrelation (f - g) g z := by
    unfold AlphaZero.crossCorrelation AlphaZero.correlation
    rw [← integral_add hi1 hi2]
    apply integral_congr_ae
    filter_upwards with x
    change (f x - g x) * f (x - z) =
      (f x - g x) * (f (x - z) - g (x - z)) + (f x - g x) * g (x - z)
    ring
  rw [AlphaZero.correlation_sub_cross hf hg z, hfirst]

/-- Actual correlation and translation-error limits follow from the source's
unit sequence mass, Fatou limit mass AT MOST one, and every exterior error.
The desired limits are CONCLUSIONS, not hypotheses. -/
theorem unit_density_fixed_translation_limits {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0))
    {z : Space N} (hz : z ≠ 0) :
    Tendsto (fun n => AlphaZero.correlation (f n) z) atTop (𝓝 (AlphaZero.correlation rho z)) ∧
    Tendsto (fun n => AlphaZero.translationError (f n) z) atTop
      (𝓝 (2 - 2 * AlphaZero.correlation rho z)) := by
  have hd (n : ℕ) : MemLp (f n - rho) 2 (lebesgue N) := (hf n).sub hrho
  have hD (n : ℕ) : massL2 (f n - rho) ≤ 4 := by
    have h := massL2_sub_le_twice (hf n) hrho
    rw [hMf n] at h
    linarith
  have hext : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Mass delta (f n - rho)) atTop (𝓝 0) := by
    intro delta hdelta
    have heq : (fun n => exteriorL2Mass delta (f n - rho)) =
        (fun n => exteriorL2Error delta (f n) rho) := by
      funext n
      exact congrArg (fun h : Profile N => massL2 ((exteriorSet N delta).indicator h))
        (show (f n - rho : Profile N) = (fun x => f n x - rho x) from by funext x; rfl)
    rw [heq]
    exact hexterior delta hdelta
  have hcorrError := correlation_tendsto_zero_of_exterior hd hD hext hz
  have hmix1 : Tendsto (fun n => AlphaZero.crossCorrelation (f n - rho) rho z) atTop (𝓝 0) := by
    simpa only [l2Pairing, AlphaZero.crossCorrelation, translate] using
      density_error_pairing_tendsto_zero hN hf hMf hrho hMrho (memLp_translate hrho z) hexterior
  have hmix2 : Tendsto (fun n => AlphaZero.crossCorrelation rho (f n - rho) z) atTop (𝓝 0) := by
    have hweak : Tendsto (fun n => AlphaZero.crossCorrelation (f n - rho) rho (-z)) atTop (𝓝 0) := by
      simpa only [l2Pairing, AlphaZero.crossCorrelation, translate] using
        density_error_pairing_tendsto_zero hN hf hMf hrho hMrho (memLp_translate hrho (-z)) hexterior
    exact hweak.congr (fun n => (crossCorrelation_swap rho (f n - rho) z).symm)
  have hdiff : Tendsto (fun n => AlphaZero.correlation (f n) z - AlphaZero.correlation rho z)
      atTop (𝓝 0) := by
    have hsum := (hcorrError.add hmix1).add hmix2
    have hsum0 : Tendsto (fun n => AlphaZero.correlation (f n - rho) z +
        AlphaZero.crossCorrelation (f n - rho) rho z + AlphaZero.crossCorrelation rho (f n - rho) z)
        atTop (𝓝 0) := by simpa only [add_zero] using hsum
    exact hsum0.congr (fun n => (correlation_error_expansion (hf n) hrho z).symm)
  have hcorr : Tendsto (fun n => AlphaZero.correlation (f n) z) atTop
      (𝓝 (AlphaZero.correlation rho z)) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const (AlphaZero.correlation rho z)
  refine ⟨hcorr, ?_⟩
  have hlim : Tendsto (fun n => 2 - 2 * AlphaZero.correlation (f n) z) atTop
      (𝓝 (2 - 2 * AlphaZero.correlation rho z)) :=
    tendsto_const_nhds.sub (hcorr.const_mul 2)
  apply hlim.congr
  intro n
  rw [AlphaZero.translationError_eq (hf n) z, hMf n]
  norm_num

end TfcTf000.CriticalProfile
