import Conjectures.Tfc.Tf028.AlphaZeroCriticalUpperLimit
import Conjectures.Tfc.Tf028.CriticalLogFarLimit
import Conjectures.Tfc.Tf028.CriticalLogGroundExistence
import Conjectures.Tfc.Tf028.CriticalLogLogTruncations
import Conjectures.Tfc.Tf028.CriticalLogStrongCompactness
import Conjectures.Tfc.Tf028.CriticalLogUniformForm
import Conjectures.Tfc.Tf028.NearNewtonFixedInteraction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual moving logarithmic near energy

F045 / TF028, Section 3. Existing actual Lt kernel convergence and the
unrestricted quantitative Young/fixed-kernel continuity consumers are
composed at the literal beta-dual exponents. The actual endpoint errors
pay the strict intermediate power. No kernel limit or near-energy limit
is assumed, and every fixed beta>1 is retained, including beta below two.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

open TfcTf000.NearNewtonInteraction

/-- Short finite-power interpolation glue: the endpoint errors actually
pay every intermediate error without repeating any extraction theorem. -/
theorem finite_power_tendsto_between_one_beta {N : ℕ} {beta r : ℝ}
    (hr1 : 1 ≤ r) (hrb : r ≤ beta) {w : ℕ → Profile N}
    (hw1 : ∀ n, MemLp (w n) 1 (lebesgue N))
    (hwb : ∀ n, MemLp (w n) (ENNReal.ofReal beta) (lebesgue N))
    (hI1 : Tendsto (fun n => localLq 1 (w n)) atTop (𝓝 (0 : ℝ)))
    (hIb : Tendsto (fun n => localLq beta (w n)) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => localLq r (w n)) atTop (𝓝 (0 : ℝ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hb0 : 0 < beta := hr0.trans_le hrb
  have hbound (n : ℕ) : localLq r (w n) ≤ localLq 1 (w n) + localLq beta (w n) := by
    have hmemr := memLp_between_one_beta (hw1 n) (hwb n) hr1 hrb
    have hir := CriticalProfile.finite_power_integrable hr0 hmemr
    have hi1 : Integrable (absPow 1 (w n)) (lebesgue N) :=
      CriticalProfile.finite_power_integrable (by norm_num : (0 : ℝ) < 1)
        (by simpa only [ENNReal.ofReal_one] using hw1 n)
    have hib := CriticalProfile.finite_power_integrable hb0 (hwb n)
    have hp : absPow r (w n) ≤ᵐ[lebesgue N]
        (fun x => absPow 1 (w n) x + absPow beta (w n) x) := by
      apply Eventually.of_forall
      intro x
      change |w n x| ^ r ≤ |w n x| ^ (1 : ℝ) + |w n x| ^ beta
      rw [Real.rpow_one]
      by_cases hx : |w n x| ≤ 1
      · have h : |w n x| ^ r ≤ |w n x| := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx
              (show (0 : ℝ) ≤ 1 by norm_num) hr1
        linarith only [h, Real.rpow_nonneg (abs_nonneg (w n x)) beta]
      · have h : |w n x| ^ r ≤ |w n x| ^ beta :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) hrb
        linarith only [h, abs_nonneg (w n x)]
    calc
      localLq r (w n) ≤ ∫ x, absPow 1 (w n) x + absPow beta (w n) x ∂lebesgue N :=
        integral_mono_ae hir (hi1.add hib) hp
      _ = localLq 1 (w n) + localLq beta (w n) := integral_add hi1 hib
  have hsum : Tendsto (fun n => localLq 1 (w n) + localLq beta (w n))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_add] using hI1.add hIb
  exact squeeze_zero (fun n => localLq_nonneg r (w n)) hbound hsum

/-- Literal finite norm identity, using the library equality rather than
another integral/norm argument. -/
private theorem momentNorm_eq_toReal_eLpNorm {N : ℕ} {t : ℝ} (ht : 0 < t)
    {K : Profile N} (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    momentNorm t K = (eLpNorm K (ENNReal.ofReal t) (lebesgue N)).toReal := by
  have hi := hK.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  have heq : eLpNorm K (ENNReal.ofReal t) (lebesgue N) =
      ENNReal.ofReal (momentNorm t K) := by
    simpa only [ENNReal.toReal_ofReal ht.le, Real.norm_eq_abs,
      momentNorm, one_div] using hi
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (momentNorm_nonneg t K)] at hreal
  exact hreal.symm

/-- Actual varying density and varying difference kernel yield the true
source near limit. All norms, mixed integrals and kernel convergence are paid. -/
theorem moving_near_energy_tendsto {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {epsilon : ℕ → ℝ} (he : ∀ n, 0 < epsilon n) (hlim : Tendsto epsilon atTop (𝓝 0))
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N beta (f n)) (hrho : DensityClass N beta rho)
    (hL1 : Tendsto (fun n => localLq 1 (f n - rho)) atTop (𝓝 (0 : ℝ)))
    (hLb : Tendsto (fun n => localLq beta (f n - rho)) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => nearDifferenceEnergy (epsilon n) (f n)) atTop (𝓝 (nearEnergy rho)) := by
  classical
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  let r : ℝ := pairExponent beta
  let t : ℝ := dualExponent beta
  obtain ⟨hr1, hr2, hrb, hbalance⟩ := pairExponent_data hb
  have ht : 1 < t := dualExponent_gt_one hb
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hrec : 0 ≤ 1 / r := (one_div_pos.mpr hr0).le
  let d : ℝ := (N : ℝ) / (2 * t)
  have hd : 0 < d := div_pos hn (mul_pos (by norm_num) ht0)
  have hdt : d * t < (N : ℝ) := by
    have hdteq : d * t = (N : ℝ) / 2 := by
      dsimp only [d]
      field_simp [ht0.ne'] <;> ring
    rw [hdteq]
    linarith only [hn]
  have hsmall : ∀ᶠ n in atTop, epsilon n ≤ d :=
    (hlim.eventually_lt_const hd).mono fun n h => h.le
  have hwithin : Tendsto epsilon atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall he⟩
  have hfmem (n : ℕ) : MemLp (f n) (ENNReal.ofReal r) (lebesgue N) :=
    memLp_between_one_beta (hclass n).memLp_one (hclass n).memLp_beta hr1.le hrb
  have hrhomem : MemLp rho (ENNReal.ofReal r) (lebesgue N) :=
    memLp_between_one_beta hrho.memLp_one hrho.memLp_beta hr1.le hrb
  have hLr : Tendsto (fun n => localLq r (f n - rho)) atTop (𝓝 (0 : ℝ)) :=
    finite_power_tendsto_between_one_beta hr1.le hrb
      (fun n => (hclass n).memLp_one.sub hrho.memLp_one)
      (fun n => (hclass n).memLp_beta.sub hrho.memLp_beta) hL1 hLb
  have hlogK : MemLp (nearLogKernel N) (ENNReal.ofReal t) (lebesgue N) :=
    nearLogKernel_memLp hN ht0
  have hfixed := NearNewtonFixedInteraction.pairEnergy_tendsto_of_power_error
    hr1.le ht hbalance hfmem hrhomem hlogK hLr
  change Tendsto (fun n => nearEnergy (f n)) atTop (𝓝 (nearEnergy rho)) at hfixed
  let K : ℕ → Profile N := fun n => nearDifferenceKernel N (epsilon n) - nearLogKernel N
  have hKmem : ∀ᶠ n in atTop, MemLp (K n) (ENNReal.ofReal t) (lebesgue N) := by
    filter_upwards [hsmall] with n hnsmall
    exact (nearDifferenceKernel_memLp hN (he n) hd hnsmall ht0 hdt).sub hlogK
  have hKn : Tendsto (fun n => eLpNorm (K n) (ENNReal.ofReal t) (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [K, Function.comp_def] using
      (nearDifferenceKernel_eLpNorm_tendsto_zero hN hd ht0 hdt).comp hwithin
  have hKreal : Tendsto (fun n => (eLpNorm (K n) (ENNReal.ofReal t) (lebesgue N)).toReal)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hKn
  have hKnorm : Tendsto (fun n => momentNorm t (K n)) atTop (𝓝 (0 : ℝ)) := by
    apply hKreal.congr'
    filter_upwards [hKmem] with n hkn
    exact (momentNorm_eq_toReal_eLpNorm ht0 hkn).symm
  let C : ℝ := (2 : ℝ) ^ (1 / r)
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  have hfnorm (n : ℕ) : momentNorm r (f n) ≤ C := by
    change (localLq r (f n)) ^ (1 / r) ≤ (2 : ℝ) ^ (1 / r)
    exact Real.rpow_le_rpow (localLq_nonneg r (f n))
      ((hclass n).intermediate_moment_le_two hr1.le hrb) hrec
  have hbound : ∀ᶠ n in atTop,
      |nearDifferenceEnergy (epsilon n) (f n) - nearEnergy (f n)| ≤
        (C * C) * momentNorm t (K n) := by
    filter_upwards [hsmall, hKmem] with n hnsmall hkn
    have hnearK := nearDifferenceKernel_memLp hN (he n) hd hnsmall ht0 hdt
    have hipre := pair_integrable_of_one_beta hb
      (hclass n).memLp_one (hclass n).memLp_beta
      (hclass n).memLp_one (hclass n).memLp_beta hnearK
    have hilog := (hclass n).near_pair_integrable hN hb
    have hidentity : nearDifferenceEnergy (epsilon n) (f n) - nearEnergy (f n) =
        AlphaZero.pairEnergy (K n) (f n) (f n) := by
      change (∫ z, AlphaZero.pairIntegrand (nearDifferenceKernel N (epsilon n)) (f n) (f n) z
        ∂((lebesgue N).prod (lebesgue N))) -
        (∫ z, AlphaZero.pairIntegrand (nearLogKernel N) (f n) (f n) z
          ∂((lebesgue N).prod (lebesgue N))) = _
      calc
        _ = ∫ z, AlphaZero.pairIntegrand (nearDifferenceKernel N (epsilon n)) (f n) (f n) z -
            AlphaZero.pairIntegrand (nearLogKernel N) (f n) (f n) z
            ∂((lebesgue N).prod (lebesgue N)) := (integral_sub hipre hilog).symm
        _ = _ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun z => by
            simp only [K, AlphaZero.pairIntegrand, Pi.sub_apply]
            ring
    have hyoung := NearNewtonYoung.mixed_pairEnergy_abs_bound
      hr0 ht hbalance (hfmem n) (hfmem n) hkn
    change |AlphaZero.pairEnergy (K n) (f n) (f n)| ≤
      momentNorm r (f n) * momentNorm r (f n) * momentNorm t (K n) at hyoung
    rw [hidentity]
    exact hyoung.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hfnorm n) (hfnorm n) (momentNorm_nonneg r (f n)) hC)
      (momentNorm_nonneg t (K n)))
  have hmajor : Tendsto (fun n => (C * C) * momentNorm t (K n)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hKnorm.const_mul (C * C)
  have habs := squeeze_zero' (Eventually.of_forall fun n => abs_nonneg
    (nearDifferenceEnergy (epsilon n) (f n) - nearEnergy (f n))) hbound hmajor
  have herror : Tendsto (fun n => nearDifferenceEnergy (epsilon n) (f n) - nearEnergy (f n))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq, sub_zero] using habs)
  have hsum := herror.add hfixed
  simp only [zero_add] at hsum
  exact hsum.congr (fun n => sub_add_cancel _ _)

end TfcTf000.CriticalLog
end
end


section

/-!
# Every original sequence: same-subsequence finite log-energy upper capture

F045 / TF028, Section 3. The actual original height/tail and endpoint
compactness producers are consumed, then the actual moving near limit
and genuine far Fatou give finite limiting far energy and the precise
eventual upper inequality for J_e. The generic negative-Fatou scalar
consumer is reused literally with coefficient one. Every ground choice,
fixed N>=1 and beta>1 is retained. No limiting maximizer, conditional
compactness, supplied norm limit or logarithmic moment is assumed.

Full nonradial lower comparison, log-moment recovery, nonvacuous log
attainment, regularity, uniqueness and the whole-sequence limit are later
original obligations.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

theorem every_original_log_upper_subsequence {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {epsilon : ℕ → ℝ} {u : ℕ → Profile N}
    (he : ∀ n : ℕ, 0 < epsilon n) (hlim : Tendsto epsilon atTop (𝓝 0))
    (hu : ∀ n : ℕ,
      IsGroundState (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      DensityClass N beta rho ∧ CenteredRadial rho ∧ FiniteFarEnergy rho ∧
      (∃ M : ℝ, 1 ≤ M ∧ ∀ᵐ x ∂lebesgue N, rho x ≤ M) ∧
      (∀ᵐ x ∂lebesgue N,
        Tendsto (fun n => normalizedDensity N (2 * beta)
          ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) x) atTop (𝓝 (rho x))) ∧
      Tendsto (fun n => nearDifferenceEnergy (epsilon (sigma n))
        (normalizedDensity N (2 * beta) ((N : ℝ) - epsilon (sigma n)) (u (sigma n))))
        atTop (𝓝 (nearEnergy rho)) ∧
      Tendsto (fun n => eLpNorm (normalizedDensity N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - rho) 1 (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (normalizedDensity N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - rho)
        (ENNReal.ofReal beta) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (normalizedRoot N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - densityRoot rho) 2 (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (normalizedRoot N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - densityRoot rho)
        (ENNReal.ofReal (2 * beta)) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
      ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
        firstOrderEnergy (epsilon (sigma n))
          (normalizedDensity N (2 * beta) ((N : ℝ) - epsilon (sigma n)) (u (sigma n))) <
          nearEnergy rho - (extendedFarEnergy rho).toReal + eta := by
  classical
  let f : ℕ → Profile N := fun n => normalizedDensity N (2 * beta)
    ((N : ℝ) - epsilon n) (u n)
  obtain ⟨sigma, hsigma, rho, hrho, hradrho, hrhoheight, hpoint,
    hL1, hLb, hE1, hEb, hroot2, hrootq⟩ :=
    every_original_sequence_strong_subsequence hN hb he hlim hu
  let g : ℕ → Profile N := fun n => f (sigma n)
  have heS (n : ℕ) : 0 < epsilon (sigma n) := he (sigma n)
  have hlimS : Tendsto (fun n => epsilon (sigma n)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def] using hlim.comp hsigma.tendsto_atTop
  have hhalf : (2 * beta) / 2 = beta := by ring
  have hclasses (n : ℕ) : DensityClass N beta (g n) := by
    simpa only [hhalf, g, f] using every_original_normalized_density_class (hu (sigma n))
  have hnear : Tendsto (fun n => nearDifferenceEnergy (epsilon (sigma n)) (g n))
      atTop (𝓝 (nearEnergy rho)) :=
    moving_near_energy_tendsto hN hb heS hlimS hclasses hrho hL1 hLb
  obtain ⟨delta, M, CF, hd, hM, hCF, hall⟩ := eventual_every_original_uniform_bounds hN hb
  have hfarbound : ∀ᶠ n in atTop, farDifferenceEnergy (epsilon (sigma n)) (g n) ≤ CF := by
    filter_upwards [hlimS.eventually_lt_const hd] with n hn
    have hdata := hall (epsilon (sigma n)) (heS n) hn (u (sigma n)) (hu (sigma n))
    change 1 / 2 ≤ rawDensityEnergy (epsilon (sigma n)) (g n) ∧
      farDifferenceEnergy (epsilon (sigma n)) (g n) ≤ CF ∧
      (∀ᵐ x ∂lebesgue N, 0 ≤ g n x ∧ g n x ≤ M) at hdata
    exact hdata.2.1
  obtain ⟨hfinite, hfarI, hfarC⟩ := finite_far_limit_of_eventual_bound
    heS hlimS hclasses hrho hpoint hCF hfarbound
  let A : ℝ := (extendedFarEnergy rho).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hfatou : ENNReal.ofReal A ≤
      liminf (fun n => ENNReal.ofReal (farDifferenceEnergy (epsilon (sigma n)) (g n))) atTop := by
    change ENNReal.ofReal (extendedFarEnergy rho).toReal ≤ _
    rw [ENNReal.ofReal_toReal hfinite]
    exact far_log_fatou heS hlimS hclasses hpoint
  have hnegative := AlphaZero.negative_near_eventual_upper
    (c := fun _ : ℕ => (1 : ℝ))
    (v := fun n => farDifferenceEnergy (epsilon (sigma n)) (g n)) (c0 := 1) (A := A)
    (fun _ => by norm_num) (fun n => (hclasses n).farDifferenceEnergy_nonneg (heS n))
    (by norm_num) hA tendsto_const_nhds hfatou
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have ht : 0 < dualExponent beta := zero_lt_one.trans (dualExponent_gt_one hb)
  let d : ℝ := (N : ℝ) / (2 * dualExponent beta)
  have hd0 : 0 < d := div_pos hn (mul_pos (by norm_num) ht)
  have hdt : d * dualExponent beta < (N : ℝ) := by
    have heq : d * dualExponent beta = (N : ℝ) / 2 := by
      dsimp only [d]
      field_simp [ht.ne'] <;> ring
    rw [heq]
    linarith only [hn]
  have hwindow : ∀ᶠ n in atTop, epsilon (sigma n) * dualExponent beta < (N : ℝ) := by
    filter_upwards [hlimS.eventually_lt_const hd0] with n hnd
    exact (mul_le_mul_of_nonneg_right hnd.le ht.le).trans_lt hdt
  refine ⟨sigma, hsigma, rho, hrho, hradrho, hfinite, hrhoheight, hpoint,
    hnear, hE1, hEb, hroot2, hrootq, ?_⟩
  intro eta heta
  have heta2 : 0 < eta / 2 := half_pos heta
  have hnearupper : ∀ᶠ n in atTop,
      nearDifferenceEnergy (epsilon (sigma n)) (g n) < nearEnergy rho + eta / 2 :=
    hnear.eventually_lt_const (lt_add_of_pos_right _ heta2)
  filter_upwards [hnearupper, hnegative (eta / 2) heta2, hwindow] with n hnn hnf hnwindow
  have hidentity := (hclasses n).firstOrderEnergy_identity hN hb (heS n) hnwindow
  change firstOrderEnergy (epsilon (sigma n)) (g n) < nearEnergy rho - A + eta
  rw [hidentity]
  simp only [one_mul] at hnf
  linarith only [hnn, hnf]

end TfcTf000.CriticalLog
end
end


section

/-!
# Genuine full nonradial logarithmic maximum from every original ground sequence

F045 / TF028, original Section 3. The paid actual original raw supremum
compares every legal named restored compact trial. Its genuine limit and
the actual same-subsequence upper capture give the trial bound. True
truncation recovery then includes EVERY full nonradial finite competitor;
the infinite-far branch is literally bottom. Maximizing status is a
conclusion, never a supplied compactness or maximizing-limit premise.

Nonvacuity is paid by constructing actual original grounds using the
unconditional finite-alpha existence theorem. Every fixed beta>1 and
N>=1 is retained. RegularRadialData, centered radial uniqueness and
EVERY-ground WHOLE-sequence limits remain subsequent original obligations.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- Actual original comparison and the genuine restored trial limit pay
the full-real compact-trial lower comparison with an actual upper capture. -/
theorem original_sequence_compact_trial_bound {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {epsilon : ℕ → ℝ} {u : ℕ → Profile N}
    (he : ∀ n : ℕ, 0 < epsilon n) (hlim : Tendsto epsilon atTop (𝓝 0))
    (hu : ∀ n : ℕ,
      IsGroundState (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon n)) (u n))
    (C : ℝ) (hupper : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      firstOrderEnergy (epsilon n)
        (normalizedDensity N (2 * beta) ((N : ℝ) - epsilon n) (u n)) < C + eta)
    {f : Profile N} {B R : ℝ} (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hA : 0 < localLq 1 f) (hBeta : 0 < localLq beta f) :
    restoredLogValue beta f ≤ C := by
  have htrial := bounded_compact_restored_trial_tendsto hN hb hm hB hs hA hBeta
  have hwithin : Tendsto epsilon atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall he⟩
  have htrialLimit : Tendsto
      (fun n => firstOrderEnergy (epsilon n) (densityGauge beta (epsilon n) f))
      atTop (𝓝 (restoredLogValue beta f)) := by
    simpa only [Function.comp_def] using htrial.2.2.comp hwithin
  have hclasses : ∀ᶠ n in atTop, DensityClass N beta (densityGauge beta (epsilon n) f) :=
    hwithin.eventually htrial.2.1
  have hdim : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hproduct : Tendsto (fun n => epsilon n * dualExponent beta) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hlim.mul_const (dualExponent beta)
  have hwindow : ∀ᶠ n in atTop, epsilon n * dualExponent beta < (N : ℝ) :=
    hproduct.eventually_lt_const hdim
  have hcompare : ∀ᶠ n in atTop,
      firstOrderEnergy (epsilon n) (densityGauge beta (epsilon n) f) ≤
        firstOrderEnergy (epsilon n)
          (normalizedDensity N (2 * beta) ((N : ℝ) - epsilon n) (u n)) := by
    filter_upwards [hclasses, hwindow] with n hn hwindowN
    have hhalf : (2 * beta) / 2 = beta := by ring
    have hwindowOriginal : epsilon n * dualExponent ((2 * beta) / 2) < (N : ℝ) := by
      simpa only [hhalf] using hwindowN
    have hmax : rawDensityEnergy (epsilon n)
        (normalizedDensity N (2 * beta) ((N : ℝ) - epsilon n) (u n)) =
        unitDensitySupremum N beta (epsilon n) := by
      simpa only [hhalf] using every_original_raw_density_supremum (hu n) hwindowOriginal
    have hraw : rawDensityEnergy (epsilon n) (densityGauge beta (epsilon n) f) ≤
        rawDensityEnergy (epsilon n)
          (normalizedDensity N (2 * beta) ((N : ℝ) - epsilon n) (u n)) := by
      calc
        _ ≤ unitDensitySupremum N beta (epsilon n) :=
          hn.rawDensityEnergy_le_unitDensitySupremum hN hb (he n) hwindowN
        _ = _ := hmax.symm
    change (rawDensityEnergy (epsilon n) (densityGauge beta (epsilon n) f) - 1) / epsilon n ≤
      (rawDensityEnergy (epsilon n)
        (normalizedDensity N (2 * beta) ((N : ℝ) - epsilon n) (u n)) - 1) / epsilon n
    exact div_le_div_of_nonneg_right (sub_le_sub_right hraw 1) (he n).le
  apply le_of_forall_pos_le_add
  intro eta heta
  apply le_of_tendsto htrialLimit
  filter_upwards [hcompare, hupper eta heta] with n hle hlt
  exact hle.trans hlt.le

/-- EVERY original ground sequence supplies ONE full nonradial logarithmic
maximizer and all four density/root limits on the SAME strict subsequence. -/
theorem every_original_log_maximizing_subsequence {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {epsilon : ℕ → ℝ} {u : ℕ → Profile N}
    (he : ∀ n : ℕ, 0 < epsilon n) (hlim : Tendsto epsilon atTop (𝓝 0))
    (hu : ∀ n : ℕ,
      IsGroundState (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      IsGlobalMaximizer N beta rho ∧ CenteredRadial rho ∧
      (∃ M : ℝ, 1 ≤ M ∧ ∀ᵐ x ∂lebesgue N, rho x ≤ M) ∧
      (∀ᵐ x ∂lebesgue N,
        Tendsto (fun n => normalizedDensity N (2 * beta)
          ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) x) atTop (𝓝 (rho x))) ∧
      Tendsto (fun n => eLpNorm (normalizedDensity N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - rho) 1 (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (normalizedDensity N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - rho)
        (ENNReal.ofReal beta) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (normalizedRoot N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - densityRoot rho) 2 (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (normalizedRoot N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - densityRoot rho)
        (ENNReal.ofReal (2 * beta)) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, rho, hrho, hrad, hfinite, hheight, hpoint,
    _hnear, hE1, hEb, hroot2, hrootq, hupper⟩ :=
    every_original_log_upper_subsequence hN hb he hlim hu
  have heS (n : ℕ) : 0 < epsilon (sigma n) := he (sigma n)
  have hlimS : Tendsto (fun n => epsilon (sigma n)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def] using hlim.comp hsigma.tendsto_atTop
  have huS (n : ℕ) : IsGroundState
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon (sigma n))) (u (sigma n)) :=
    hu (sigma n)
  let C : ℝ := nearEnergy rho - (extendedFarEnergy rho).toReal
  have hdominates : ∀ f : Profile N, DensityClass N beta f → extendedEnergy f ≤ extendedEnergy rho := by
    intro f hf
    by_cases hfFinite : FiniteFarEnergy f
    · have htrials := hf.densityTruncation_restoredLogValue_tendsto hN hb hfFinite
      have hbound : ∀ᶠ j in atTop,
          restoredLogValue beta (CriticalProfile.densityTruncation f j) ≤ C := by
        filter_upwards [htrials.2.1] with j hj
        exact original_sequence_compact_trial_bound hN hb heS hlimS huS C hupper
          (CriticalProfile.densityTruncation_measurable hf.memLp_one.aestronglyMeasurable j)
          (CriticalProfile.densityTruncation_bounds f j)
          (CriticalProfile.densityTruncation_zero_exterior f j) hj.1 hj.2
      have hvalue : nearEnergy f - (extendedFarEnergy f).toReal ≤ C :=
        le_of_tendsto htrials.2.2 hbound
      change nearEnergy f - (extendedFarEnergy f).toReal ≤
        nearEnergy rho - (extendedFarEnergy rho).toReal at hvalue
      rw [extendedEnergy_eq_coe hfFinite, extendedEnergy_eq_coe hfinite]
      exact_mod_cast hvalue
    · rw [extendedEnergy_eq_bot hfFinite]
      exact bot_le
  have hmax : IsGlobalMaximizer N beta rho := ⟨hrho, hfinite, hdominates⟩
  exact ⟨sigma, hsigma, rho, hmax, hrad, hheight, hpoint, hE1, hEb, hroot2, hrootq⟩

/-- Nonvacuous full-class logarithmic attainment is produced from genuine
original finite-alpha grounds; a supplied ground family is not a premise. -/
theorem exists_centered_log_maximizer {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) :
    ∃ rho : Profile N, IsGlobalMaximizer N beta rho ∧ CenteredRadial rho ∧
      ∃ M : ℝ, 1 ≤ M ∧ ∀ᵐ x ∂lebesgue N, rho x ≤ M := by
  classical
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
  let epsilon : ℕ → ℝ := fun n => d / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < epsilon n := div_pos hd (by positivity)
  have he_le (n : ℕ) : epsilon n ≤ d := by
    apply (div_le_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).2
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hden hd.le
  have hwindow (n : ℕ) : epsilon n * dualExponent beta < (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (he_le n) ht.le).trans_lt hdt
  have hlim : Tendsto epsilon atTop (𝓝 (0 : ℝ)) := by
    simpa only [epsilon, mul_zero, div_eq_mul_inv, one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul d
  have hexists (n : ℕ) : ∃ u : Profile N,
      IsGroundState (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon n)) u :=
    original_ground_exists hN hb (he n) (hwindow n)
  choose u hu using hexists
  obtain ⟨sigma, _hsigma, rho, hmax, hrad, hheight, _hpoint, _hE1, _hEb, _hroot2, _hrootq⟩ :=
    every_original_log_maximizing_subsequence hN hb he hlim hu
  exact ⟨rho, hmax, hrad, hheight⟩

end TfcTf000.CriticalLog
end
end
