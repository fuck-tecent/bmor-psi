import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Conjectures.Tfc.Tf008.Pack06
import Conjectures.Tfc.Tf008.Pack07
import Conjectures.Tfc.Tf008.Pack11

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual correlation convergence from an alleged critical density ball limit

F040, original shape-proof (5.1). Cauchy--Schwarz and actual translation
isometry give a displacement-UNIFORM bound for genuine Euclidean integrals.
The original-state consumer derives both unit L2 density masses from the
actual critical normalization and derives the ball's unit mass. The density
limit is the alleged limit used conditionally in the source contradiction;
no correlation/translation-error limit is supplied as an input. This module
alone proves neither a far integral limit nor the final separation.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def crossCorrelation {N : ℕ} (f g : Profile N) (z : Space N) : ℝ :=
  ∫ x, f x * g (x - z) ∂lebesgue N

theorem crossCorrelation_integrable {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    Integrable (fun x => f x * g (x - z)) (lebesgue N) :=
  (hf.integrable_mul (memLp_translate hg z)).congr (Eventually.of_forall fun _ => rfl)

theorem crossCorrelation_abs_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    |crossCorrelation f g z| ≤ massL2 f ^ ((1 : ℝ) / 2) * massL2 g ^ ((1 : ℝ) / 2) := by
  have hholder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hH := integral_mul_norm_le_Lp_mul_Lq (E := ℝ) (f := f) (g := translate z g)
    hholder (by simpa using hf) (by simpa using memLp_translate hg z)
  have hA : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂lebesgue N) = massL2 f := by
    simp only [Real.norm_eq_abs, Real.rpow_two, massL2]
  have hG : (∫ x, ‖translate z g x‖ ^ (2 : ℝ) ∂lebesgue N) = massL2 g := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, massL2] using massL2_translate z g
  rw [hA, hG] at hH
  calc
    _ ≤ ∫ x, |f x| * |g (x - z)| ∂lebesgue N := by
      simpa only [crossCorrelation, Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun x => f x * g (x - z))
    _ ≤ _ := by simpa only [Real.norm_eq_abs, translate] using hH

theorem correlation_sub_cross {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    correlation f z - correlation g z =
      crossCorrelation (f - g) f z + crossCorrelation g (f - g) z := by
  have hD := hf.sub hg
  have hIf := correlation_integrable hf z
  have hIg := correlation_integrable hg z
  have hI1 := crossCorrelation_integrable hD hf z
  have hI2 := crossCorrelation_integrable hg hD z
  unfold correlation crossCorrelation
  rw [← integral_sub hIf hIg, ← integral_add hI1 hI2]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change f x * f (x - z) - g x * g (x - z) =
      (f x - g x) * f (x - z) + g x * (f (x - z) - g (x - z))
    ring

/-- The source estimate is derived for arbitrary real finite-L2 densities. -/
theorem correlation_difference_bound {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    |correlation f z - correlation g z| ≤ massL2 (f - g) ^ ((1 : ℝ) / 2) *
      (massL2 f ^ ((1 : ℝ) / 2) + massL2 g ^ ((1 : ℝ) / 2)) := by
  rw [correlation_sub_cross hf hg z]
  calc
    _ ≤ |crossCorrelation (f - g) f z| + |crossCorrelation g (f - g) z| := abs_add_le _ _
    _ ≤ massL2 (f - g) ^ ((1 : ℝ) / 2) * massL2 f ^ ((1 : ℝ) / 2) +
        massL2 g ^ ((1 : ℝ) / 2) * massL2 (f - g) ^ ((1 : ℝ) / 2) :=
      (add_le_add (crossCorrelation_abs_le (hf.sub hg) hf z) (crossCorrelation_abs_le hg (hf.sub hg) z))
    _ = _ := by ring

theorem unit_correlation_difference_bound {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N))
    (hMf : massL2 f = 1) (hMg : massL2 g = 1) (z : Space N) :
    |correlation f z - correlation g z| ≤ 2 * massL2 (f - g) ^ ((1 : ℝ) / 2) := by
  have h := correlation_difference_bound hf hg z
  simp only [hMf, hMg, Real.one_rpow] at h
  nlinarith

theorem unit_translationError_difference_bound {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N))
    (hMf : massL2 f = 1) (hMg : massL2 g = 1) (z : Space N) :
    |translationError f z - translationError g z| ≤ 4 * massL2 (f - g) ^ ((1 : ℝ) / 2) := by
  have h := unit_correlation_difference_bound hf hg hMf hMg z
  have heq : translationError f z - translationError g z =
      -2 * (correlation f z - correlation g z) := by
    rw [translationError_eq hf z, translationError_eq hg z, hMf, hMg]
    ring
  rw [heq, abs_mul]
  norm_num
  linarith

theorem uniform_correlation_of_unit_density_limit {ι : Type*} {l : Filter ι}
    {N : ℕ} {f : ι → Profile N} {g : Profile N}
    (hf : ∀ᶠ i in l, MemLp (f i) 2 (lebesgue N) ∧ massL2 (f i) = 1)
    (hg : MemLp g 2 (lebesgue N)) (hMg : massL2 g = 1)
    (hlimit : Tendsto (fun i => massL2 (f i - g)) l (𝓝 (0 : ℝ))) :
    ∀ epsilon > 0, ∀ᶠ i in l, ∀ z : Space N,
      |correlation (f i) z - correlation g z| < epsilon := by
  have hmodulus : Tendsto (fun i => 2 * massL2 (f i - g) ^ ((1 : ℝ) / 2)) l (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (2 : ℝ)) l (𝓝 (2 : ℝ))).mul
        (hlimit.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2))
  intro epsilon hepsilon
  filter_upwards [hf, hmodulus.eventually (gt_mem_nhds hepsilon)] with i hi hsmall
  intro z
  exact (unit_correlation_difference_bound hi.1 hg hi.2 hMg z).trans_lt hsmall

theorem translationError_tendsto_of_unit_density_limit {ι : Type*} {l : Filter ι}
    {N : ℕ} {f : ι → Profile N} {g : Profile N}
    (hf : ∀ᶠ i in l, MemLp (f i) 2 (lebesgue N) ∧ massL2 (f i) = 1)
    (hg : MemLp g 2 (lebesgue N)) (hMg : massL2 g = 1)
    (hlimit : Tendsto (fun i => massL2 (f i - g)) l (𝓝 (0 : ℝ))) (z : Space N) :
    Tendsto (fun i => translationError (f i) z) l (𝓝 (translationError g z)) := by
  have hmodulus : Tendsto (fun i => 4 * massL2 (f i - g) ^ ((1 : ℝ) / 2)) l (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (4 : ℝ)) l (𝓝 (4 : ℝ))).mul
        (hlimit.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2))
  have hbound : ∀ᶠ i in l, |translationError (f i) z - translationError g z| ≤
      4 * massL2 (f i - g) ^ ((1 : ℝ) / 2) := by
    filter_upwards [hf] with i hi
    exact unit_translationError_difference_bound hi.1 hg hi.2 hMg z
  have habs := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmodulus
    (Eventually.of_forall fun _ => abs_nonneg _) hbound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using habs

/-- The alleged critical ball limit is used ONLY conditionally here, as in
source Section 5. Actual original states pay every correlation input. -/
theorem original_ground_critical_correlation_of_ball_limit {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ} {alpha : ι → ℝ} {u : ι → Profile N}
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p (2 * p) (alpha i)) (u i))
    (hlimit : Tendsto (fun i => massL2
      (absPow (N := N) p ((normalizedProfile (zeroParameters N p (2 * p) (alpha i)) (u i) : Profile N)) - ballTrial N))
      l (𝓝 (0 : ℝ))) :
    (∀ epsilon > 0, ∀ᶠ i in l, ∀ z : Space N,
      |correlation (absPow (N := N) p ((normalizedProfile (zeroParameters N p (2 * p) (alpha i)) (u i) : Profile N))) z -
        correlation (ballTrial N) z| < epsilon) ∧
    (∀ z : Space N, Tendsto (fun i => translationError
      (absPow (N := N) p ((normalizedProfile (zeroParameters N p (2 * p) (alpha i)) (u i) : Profile N))) z)
      l (𝓝 (translationError (ballTrial N) z))) := by
  have hf : ∀ᶠ i in l,
      MemLp (absPow (N := N) p ((normalizedProfile (zeroParameters N p (2 * p) (alpha i)) (u i) : Profile N))) 2 (lebesgue N) ∧
        massL2 (absPow (N := N) p ((normalizedProfile (zeroParameters N p (2 * p) (alpha i)) (u i) : Profile N))) = 1 := by
    filter_upwards [hu] with i hi
    exact ⟨(ground_normalized_density_data hi (by rfl)).1, (ground_critical_density_moments hi rfl).2⟩
  have hg := ballTrial_memLp N 2
  have hMg := ballTrial_massL2 hN
  exact ⟨uniform_correlation_of_unit_density_limit hf hg hMg hlimit,
    fun z => translationError_tendsto_of_unit_density_limit hf hg hMg hlimit z⟩

end TfcTf000.AlphaZero
end S01

section S02
/-!
# Actual common far-tail modulus in both critical density ranges

F040, original shape-proof Section 4. The bare powers are genuine also at
alpha=0. For 1<p<2 ordinary quantitative Young supplies a common modulus
from ONE fixed Lt kernel; dominated convergence proves its tail norm tends
to zero. The unused sharper explicit power rate is not claimed. For p>=2,
including m=2/p<1, the actual derived L1 bound supplies 4*R^(a-N).
The final original-state statement selects R before alpha and EVERY state.
No tail limit, correlation norm, compactness or desired separation is an input.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def criticalTailKernel (N : ℕ) (alpha R : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) R)ᶜ.indicator (criticalFarKernel N alpha)

def criticalTailCost (N : ℕ) (p a R : ℝ) : ℝ :=
  if p < 2 then
    (∫ z, |criticalTailKernel N a R z| ^ farExponent p ∂lebesgue N) ^ (1 / farExponent p)
  else 4 * R ^ (a - (N : ℝ))

theorem criticalFarKernel_measurable (N : ℕ) (alpha : ℝ) :
    Measurable (criticalFarKernel N alpha) := by
  exact (measurable_norm.pow_const (alpha - (N : ℝ))).indicator measurableSet_ball.compl

theorem criticalTailKernel_measurable (N : ℕ) (alpha R : ℝ) :
    Measurable (criticalTailKernel N alpha R) :=
  (criticalFarKernel_measurable N alpha).indicator measurableSet_ball.compl

theorem criticalFarKernel_nonneg (N : ℕ) (alpha : ℝ) (z : Space N) :
    0 ≤ criticalFarKernel N alpha z := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · simpa only [criticalFarKernel, indicator_of_mem hz] using Real.rpow_nonneg (norm_nonneg z) _
  · simp only [criticalFarKernel, indicator_of_notMem hz, le_refl]

theorem criticalTailKernel_nonneg (N : ℕ) (alpha R : ℝ) (z : Space N) :
    0 ≤ criticalTailKernel N alpha R z := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) R)ᶜ
  · simpa only [criticalTailKernel, indicator_of_mem hz] using criticalFarKernel_nonneg N alpha z
  · simp only [criticalTailKernel, indicator_of_notMem hz, le_refl]

theorem criticalFarKernel_memLp {N : ℕ} (hN : 1 ≤ N) {a t : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (ht : 0 < t)
    (hfar : (N : ℝ) < ((N : ℝ) - a) * t) :
    MemLp (criticalFarKernel N a) (ENNReal.ofReal t) (lebesgue N) := by
  rw [criticalFarKernel_eq_rawFarKernel ha haN]
  exact rawFarKernel_memLp hN ha haN ht hfar

theorem criticalTailKernel_le_fixed {N : ℕ} {alpha a R : ℝ}
    (halpha : alpha ≤ a) (z : Space N) :
    |criticalTailKernel N alpha R z| ≤ criticalTailKernel N a R z := by
  rw [abs_of_nonneg (criticalTailKernel_nonneg N alpha R z)]
  by_cases hzR : z ∈ (Metric.ball (0 : Space N) R)ᶜ
  · simp only [criticalTailKernel, indicator_of_mem hzR]
    by_cases hz1 : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hz : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz1
      simp only [criticalFarKernel, indicator_of_mem hz1]
      exact Real.rpow_le_rpow_of_exponent_le hz (sub_le_sub_right halpha _)
    · simp only [criticalFarKernel, indicator_of_notMem hz1, le_refl]
  · simp only [criticalTailKernel, indicator_of_notMem hzR, le_refl]

theorem criticalTailKernel_memLp {N : ℕ} {a alpha R t : ℝ}
    (hK : MemLp (criticalFarKernel N a) (ENNReal.ofReal t) (lebesgue N))
    (halpha : alpha ≤ a) :
    MemLp (criticalTailKernel N alpha R) (ENNReal.ofReal t) (lebesgue N) := by
  have hs : MeasurableSet (Metric.ball (0 : Space N) R)ᶜ := measurableSet_ball.compl
  apply (hK.indicator hs.nullMeasurableSet).mono'
    (criticalTailKernel_measurable N alpha R).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    change |criticalTailKernel N alpha R z| ≤ criticalTailKernel N a R z
    exact criticalTailKernel_le_fixed halpha z

private theorem small_p_tail_exponents {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    0 < 2 / p ∧ 1 < farExponent p ∧ 2 / (2 / p) + 1 / farExponent p = 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd : 0 < 2 - p := sub_pos.mpr hp2
  refine ⟨div_pos two_pos hp0, ?_, ?_⟩
  · unfold farExponent
    rw [lt_div_iff₀ hd]
    linarith
  · unfold farExponent
    field_simp [hp0.ne', hd.ne'] <;> ring

private theorem small_p_tail_condition {N : ℕ} {p a : ℝ} (hp2 : p < 2)
    (ha : a < (N : ℝ) * (p - 1)) :
    (N : ℝ) < ((N : ℝ) - a) * farExponent p := by
  unfold farExponent
  rw [mul_one_div, lt_div_iff₀ (sub_pos.mpr hp2)]
  nlinarith

/-- The ordinary Young tail bound is an actual signed-density implication.
Its fixed majorant is independent of alpha and rho, including alpha=0. -/
theorem critical_far_tail_small_p {N : ℕ} {rho : Profile N} {r t alpha a R : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp (criticalFarKernel N a) (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) (halpha : alpha ≤ a) :
    Integrable (fun z => criticalTailKernel N alpha R z * correlation rho z) (lebesgue N) ∧
    |∫ z, criticalTailKernel N alpha R z * correlation rho z ∂lebesgue N| ≤
      (∫ z, |criticalTailKernel N a R z| ^ t ∂lebesgue N) ^ (1 / t) := by
  have hKa : MemLp (criticalTailKernel N a R) (ENNReal.ofReal t) (lebesgue N) :=
    criticalTailKernel_memLp hK le_rfl
  have hKalpha := criticalTailKernel_memLp (R := R) hK halpha
  have hi := YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hKalpha
  have hj := YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hKa
  refine ⟨weighted_correlation_integrable hi, ?_⟩
  rw [← pairEnergy_eq_correlation hi]
  calc
    _ ≤ ∫ z, ‖pairIntegrand (criticalTailKernel N alpha R) rho rho z‖
        ∂((lebesgue N).prod (lebesgue N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (pairIntegrand (criticalTailKernel N alpha R) rho rho)
    _ ≤ ∫ z, ‖pairIntegrand (criticalTailKernel N a R) rho rho z‖
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_mono_ae hi.norm hj.norm
      exact Eventually.of_forall fun z => by
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (criticalTailKernel_nonneg N a R (z.1 - z.2))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (criticalTailKernel_le_fixed halpha _) (abs_nonneg _))
          (abs_nonneg _)
    _ ≤ _ := pair_norm_integral_bound_unit_moment hr ht hbalance hrho hKa hnorm

theorem criticalTailKernel_le_radius_power {N : ℕ} {alpha a R : ℝ}
    (haN : a < (N : ℝ)) (halpha : alpha ≤ a) (hR : 1 ≤ R) (z : Space N) :
    |criticalTailKernel N alpha R z| ≤ R ^ (a - (N : ℝ)) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hmajor := criticalTailKernel_le_fixed (R := R) halpha z
  by_cases hzR : z ∈ (Metric.ball (0 : Space N) R)ᶜ
  · have hz : R ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hzR
    have hz1 : z ∈ (Metric.ball (0 : Space N) 1)ᶜ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hR.trans hz
    simp only [criticalTailKernel, indicator_of_mem hzR, criticalFarKernel,
      indicator_of_mem hz1] at hmajor
    simp only [criticalTailKernel, indicator_of_mem hzR, criticalFarKernel, indicator_of_mem hz1]
    exact hmajor.trans (Real.rpow_le_rpow_of_nonpos hR0 hz (sub_nonpos.mpr haN.le))
  · simpa only [criticalTailKernel, indicator_of_notMem hzR, abs_zero] using
      Real.rpow_nonneg hR0.le (a - (N : ℝ))

/-- No Young inequality is used at m<=1. Actual L1 finiteness pays all rows. -/
theorem critical_far_tail_large_p {N : ℕ} {rho : Profile N} {alpha a R : ℝ}
    (hrho : Integrable rho (lebesgue N)) (hmass : (∫ x, |rho x| ∂lebesgue N) ≤ 2)
    (haN : a < (N : ℝ)) (halpha : alpha ≤ a) (hR : 1 ≤ R) :
    Integrable (fun z => criticalTailKernel N alpha R z * correlation rho z) (lebesgue N) ∧
    |∫ z, criticalTailKernel N alpha R z * correlation rho z ∂lebesgue N| ≤
      4 * R ^ (a - (N : ℝ)) := by
  have hB := Real.rpow_nonneg (zero_lt_one.trans_le hR).le (a - (N : ℝ))
  have hbound := criticalTailKernel_le_radius_power haN halpha hR
  have hi := pairIntegrable_L1_bounded hrho (criticalTailKernel_measurable N alpha R) hB hbound
  have hpair := pairEnergy_abs_bound_L1_bounded hrho
    (criticalTailKernel_measurable N alpha R) hB hbound
  have hm0 : 0 ≤ ∫ x, |rho x| ∂lebesgue N := integral_nonneg (fun _ => abs_nonneg _)
  have hsq : (∫ x, |rho x| ∂lebesgue N) ^ 2 ≤ (4 : ℝ) := by nlinarith
  refine ⟨weighted_correlation_integrable hi, ?_⟩
  rw [← pairEnergy_eq_correlation hi]
  calc
    _ ≤ R ^ (a - (N : ℝ)) * (∫ x, |rho x| ∂lebesgue N) ^ 2 := hpair
    _ ≤ R ^ (a - (N : ℝ)) * 4 := mul_le_mul_of_nonneg_left hsq hB
    _ = _ := by ring

/-- The common kernel norm is an ACTUAL vanishing tail integral. -/
theorem critical_tail_moment_tendsto {N : ℕ} {a t : ℝ} (ht : 0 < t)
    (hK : MemLp (criticalFarKernel N a) (ENNReal.ofReal t) (lebesgue N)) :
    Tendsto (fun R : ℝ => ∫ z, |criticalTailKernel N a R z| ^ t ∂lebesgue N)
      atTop (𝓝 (0 : ℝ)) := by
  have hI : Integrable (fun z => |criticalFarKernel N a z| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  have hF : ∀ R : ℝ, AEStronglyMeasurable
      (fun z => |criticalTailKernel N a R z| ^ t) (lebesgue N) := fun R => by
    have hs : MeasurableSet (Metric.ball (0 : Space N) R)ᶜ := measurableSet_ball.compl
    exact (((hK.indicator hs.nullMeasurableSet).aemeasurable.abs).pow_const t).aestronglyMeasurable
  have hbound : ∀ R : ℝ, ∀ᵐ z ∂lebesgue N,
      ‖|criticalTailKernel N a R z| ^ t‖ ≤ |criticalFarKernel N a z| ^ t := by
    intro R
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hz : z ∈ (Metric.ball (0 : Space N) R)ᶜ
      · simp only [criticalTailKernel, indicator_of_mem hz, le_refl]
      · simp only [criticalTailKernel, indicator_of_notMem hz, abs_zero, Real.zero_rpow ht.ne']
        exact Real.rpow_nonneg (abs_nonneg _) _
  have hlim : ∀ᵐ z ∂lebesgue N,
      Tendsto (fun R : ℝ => |criticalTailKernel N a R z| ^ t) atTop (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro z
    have hz : ∀ᶠ R : ℝ in atTop, |criticalTailKernel N a R z| ^ t = 0 := by
      filter_upwards [eventually_gt_atTop ‖z‖] with R hR
      have hmem : z ∉ (Metric.ball (0 : Space N) R)ᶜ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_not] using hR
      simp only [criticalTailKernel, indicator_of_notMem hmem, abs_zero, Real.zero_rpow ht.ne']
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with R hR
    exact hR.symm
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun z => |criticalFarKernel N a z| ^ t)
      (Eventually.of_forall hF) (Eventually.of_forall hbound) hI hlim

theorem criticalTailCost_tendsto {N : ℕ} (hN : 1 ≤ N) {p a : ℝ} (hp : 1 < p)
    (ha : 0 < a) (haN : a < (N : ℝ)) (hac : a < (N : ℝ) * (p - 1)) :
    Tendsto (criticalTailCost N p a) atTop (𝓝 (0 : ℝ)) := by
  by_cases hp2 : p < 2
  · have ht : 0 < farExponent p := zero_lt_one.trans (small_p_tail_exponents hp hp2).2.1
    have hK := criticalFarKernel_memLp hN ha haN ht (small_p_tail_condition hp2 hac)
    have hM := critical_tail_moment_tendsto ht hK
    change Tendsto (fun R : ℝ => criticalTailCost N p a R) atTop (𝓝 (0 : ℝ))
    simpa only [criticalTailCost, if_pos hp2] using
      hM.rpow_const_nhds_zero (div_pos zero_lt_one ht)
  · have hpow := tendsto_rpow_neg_atTop (sub_pos.mpr haN)
    change Tendsto (fun R : ℝ => criticalTailCost N p a R) atTop (𝓝 (0 : ℝ))
    simpa only [criticalTailCost, if_neg hp2, neg_sub, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (4 : ℝ)) atTop (𝓝 (4 : ℝ))).mul hpow

/-- Every actual normalized original profile supplies the density inputs.
The evaluation alpha may be zero; its bare kernel remains meaningful there. -/
theorem normalized_critical_far_tail_bound {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) (hB : localLq params.q w = 1) {a alpha R : ℝ}
    (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : alpha ≤ a) (hR : 1 ≤ R) :
    Integrable (fun z => criticalTailKernel params.N alpha R z * correlation (absPow params.p w) z)
      (lebesgue params.N) ∧
    |∫ z, criticalTailKernel params.N alpha R z * correlation (absPow params.p w) z ∂lebesgue params.N| ≤
      criticalTailCost params.N params.p a R := by
  by_cases hp2 : params.p < 2
  · obtain ⟨hr, ht, hbalance⟩ := small_p_tail_exponents hp.p_gt_one hp2
    have heq : params.p * (2 / params.p) = 2 := by field_simp [hp.p_pos.ne']
    have hhi : params.p * (2 / params.p) ≤ params.q := by
      rw [heq]
      exact hp.q_gt_two.le
    have hrho := hw.density_memLp hp hr heq.ge hhi
    have hnorm : (∫ x, |absPow params.p w x| ^ (2 / params.p) ∂lebesgue params.N) = 1 := by
      change localLq (2 / params.p) (absPow params.p w) = 1
      rw [density_m_moment hp.p_pos, hA]
    have hK := criticalFarKernel_memLp hp.1 ha haN (zero_lt_one.trans ht)
      (small_p_tail_condition hp2 hac)
    simpa only [criticalTailCost, if_pos hp2] using
      critical_far_tail_small_p hr ht hbalance hrho hK hnorm halpha (R := R)
  · obtain ⟨hrho, hmass⟩ := normalized_density_L1_of_two_le_p hp hw (le_of_not_gt hp2) hq hA hB
    simpa only [criticalTailCost, if_neg hp2] using
      critical_far_tail_large_p hrho hmass haN halpha hR

theorem ground_critical_far_tail_bound {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : params.q = 2 * params.p) {a R : ℝ}
    (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) (hR : 1 ≤ R) :
    |∫ z, criticalTailKernel params.N params.alpha R z *
        correlation (absPow params.p (normalizedProfile params u)) z ∂lebesgue params.N| ≤
      criticalTailCost params.N params.p a R := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  exact (normalized_critical_far_tail_bound hp (normalizedProfile_admissible hp had hnz) hq.ge
    (normalizedProfile_massL2 hp had hnz) (normalizedProfile_localLq hp had hnz)
    ha haN hac halpha hR).2

/-- The exact uniform quantifiers: R is selected BEFORE alpha and every
original ground state. This includes p>2, where m=2/p<1. -/
theorem every_original_ground_critical_uniform_far_tails {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ R ≥ 1, ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaZeroWindow N p →
      ∀ u : Profile N, IsGroundState (zeroParameters N p (2 * p) alpha) u →
        |∫ z, criticalTailKernel N alpha R z *
          correlation (absPow p (normalizedProfile (zeroParameters N p (2 * p) alpha) u)) z
          ∂lebesgue N| < epsilon := by
  let a := alphaZeroWindow N p
  have ha := alphaZeroWindow_pos hN hp
  have haN := alphaZeroWindow_lt_N hN hp
  have hac := alphaZeroWindow_lt_critical hN hp
  have hlimit := criticalTailCost_tendsto hN hp ha haN hac
  have hsmall : ∀ᶠ R : ℝ in atTop, criticalTailCost N p a R < epsilon :=
    hlimit.eventually (gt_mem_nhds hepsilon)
  obtain ⟨R, hR, hRepsilon⟩ := ((eventually_ge_atTop (1 : ℝ)).and hsmall).exists
  refine ⟨R, hR, ?_⟩
  intro alpha halpha halphaa u hu
  have hbound := ground_critical_far_tail_bound hu rfl ha haN hac halphaa hR
  exact hbound.trans_lt hRepsilon

end TfcTf000.AlphaZero
end S02

section S03
/-!
# Every-original-ground interaction and interior-moment capture

F040, shape-proof Section 2 with the admitted direct near/far adaptation.
An arbitrary filter and an arbitrary original-ground family are used; no
subsequence, branch selection, compactness or supplied interaction limit
is a premise. The legal ball comparison and actual uniform envelope force
the normalized interaction to one. The same inequality, with its positive
actual Gamma mass factor, forces the 2p moment to one. The literal source
scalar-deficit integral consequently tends to zero.

This is still a moment/deficit milestone. Strict ball-shape convergence
and critical uniform separation remain separate source consumers.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace TfcTf000.AlphaZero

theorem ground_normalized_interaction_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => interaction (zeroParameters N p q (alpha i))
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) l (𝓝 (1 : ℝ)) := by
  have hright : Tendsto alpha l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, hpos⟩
  have hsmall : ∀ᶠ i in l, alpha i ≤ alphaZeroWindow N p :=
    (ha.eventually (eventually_lt_nhds (alphaZeroWindow_pos hN hp))).mono fun _ h => h.le
  have hball : Tendsto (fun i => interaction (zeroParameters N p q (alpha i)) (ballTrial N))
      l (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def] using (ballTrial_interaction_tendsto hN hp hq).comp hright
  have hupper : Tendsto (fun i => kernelMassFactor N (alpha i) +
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p)) l (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def] using (alphaZero_upperEnvelope_tendsto hN p).comp hright
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hball hupper ?_ ?_
  · filter_upwards [hu] with i hui
    exact ground_normalized_ball_comparison hui
  · filter_upwards [hu, hsmall] with i hui hs
    have hD := ground_normalized_interaction_upper hui hq hs
    have hM := (ground_normalized_density_data hui hq).2.2
    have hai : 0 < alpha i := hui.isAdmissible.alpha_pos
    have haNi : alpha i < (N : ℝ) := hui.isAdmissible.alpha_lt_N
    have hcoeff : 0 ≤ kernelMassFactor N (alpha i) := by
      rw [kernelMassFactor_eq_rieszConstant hN hai]
      exact (div_pos (mul_pos (rieszConstant_pos hai haNi) (sphereCoefficient_pos hN)) hai).le
    change massL2 (absPow p (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) ≤ 1 at hM
    change interaction (zeroParameters N p q (alpha i))
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i)) ≤
      kernelMassFactor N (alpha i) * massL2 (absPow p
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) +
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p) at hD
    have hproduct := mul_le_mul_of_nonneg_left hM hcoeff
    rw [mul_one] at hproduct
    exact hD.trans (add_le_add hproduct (le_refl _))

/-- The actual density L2 moment is captured for every original family,
including the critical parameter value, without a profile-limit premise. -/
theorem ground_normalized_density_mass_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (absPow p
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (1 : ℝ)) := by
  have hright : Tendsto alpha l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, hpos⟩
  have hD := ground_normalized_interaction_tendsto hN hp hq ha hpos hu
  have hF : Tendsto (fun i => kernelMassFactor N (alpha i)) l (𝓝 (1 : ℝ)) := by
    exact (kernelMassFactor_tendsto_zero hN).comp ha
  have hE : Tendsto (fun i => rieszConstant N (alpha i) *
      farCost N p (alphaZeroWindow N p)) l (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul, Function.comp_def] using
      ((rieszConstant_tendsto_zero hN).mul_const (farCost N p (alphaZeroWindow N p))).comp hright
  have hlower : Tendsto (fun i => (interaction (zeroParameters N p q (alpha i))
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i)) -
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p)) /
        kernelMassFactor N (alpha i)) l (𝓝 (1 : ℝ)) := by
    simpa only [Pi.div_def, Pi.sub_apply, sub_zero, div_one] using (hD.sub hE).div hF one_ne_zero
  have hsmall : ∀ᶠ i in l, alpha i ≤ alphaZeroWindow N p :=
    (ha.eventually (eventually_lt_nhds (alphaZeroWindow_pos hN hp))).mono fun _ h => h.le
  have hFpos : ∀ᶠ i in l, 0 < kernelMassFactor N (alpha i) :=
    hF.eventually (eventually_gt_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hu, hsmall, hFpos] with i hui hs hFi
    rw [div_le_iff₀ hFi]
    have hbound := ground_normalized_interaction_upper hui hq hs
    change interaction (zeroParameters N p q (alpha i))
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)) ≤
      kernelMassFactor N (alpha i) * massL2 (absPow p
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) +
        rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p) at hbound
    nlinarith
  · filter_upwards [hu] with i hui
    exact (ground_normalized_density_data hui hq).2.2

theorem ground_normalized_two_p_moment_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => localLq (2 * p)
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) l (𝓝 (1 : ℝ)) := by
  simpa only [density_massL2] using ground_normalized_density_mass_tendsto hN hp hq ha hpos hu

/-- The actual infinite-space source deficit tends to zero; integrability
and both unit moments are derived from the original ground family. -/
theorem ground_normalized_scalarDeficit_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => ∫ x, scalarDeficit q (2 * p)
      |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N)
      l (𝓝 (0 : ℝ)) := by
  have hM := ground_normalized_two_p_moment_tendsto hN hp hq ha hpos hu
  have hdiff : Tendsto (fun i => 1 - localLq (2 * p)
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hM
  apply hdiff.congr'
  filter_upwards [hu] with i hui
  have hparams := hui.isAdmissible
  have had := hui.isPohozaevCompetitor.1
  have hnz := hui.isPohozaevCompetitor.2.1
  exact (scalarDeficit_integral hparams (normalizedProfile_admissible hparams had hnz)
    (by linarith : (2 : ℝ) ≤ 2 * p) hq
    (normalizedProfile_massL2 hparams had hnz) (normalizedProfile_localLq hparams had hnz)).symm

end TfcTf000.AlphaZero
end S03

section S04
/-!
# The actual Newton shell at equal radii

F027 / G1.1. Interior radii approach the singular shell. The genuine angular
null-pole theorem gives a.e. convergence, and the actual constant interior
integrals give a finite Fatou bound. Thus equal-radius integrability is proved.
An explicit geometric bound supplies dominated convergence and the exact
Gamma value. Neither singular integrability nor a shell law is an assumption.
This proof pays the singular-shell conclusion by Fatou/dominated convergence;
it does not claim the informal proof's separate numerical cap O(delta) rate.
-/



open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ENNReal

namespace TfcTf000.NewtonShellBoundary

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic TfcTf000.NewtonAngular
open TfcTf000.NewtonRadialHarmonic TfcTf000.NewtonShellInterior TfcTf000.NewtonShellExterior
open TfcTf000.NewtonSphereNull

private def approachRadius (s : ℝ) (n : ℕ) : ℝ := s * (1 - 1 / ((n : ℝ) + 2))

private theorem approachRadius_bounds {s : ℝ} (hs : 0 < s) (n : ℕ) :
    s / 2 ≤ approachRadius s n ∧ approachRadius s n < s := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hd0 : 0 < (n : ℝ) + 2 := by linarith
  have hq0 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hd0
  have hql : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hd
  unfold approachRadius
  constructor <;> nlinarith

private theorem approachRadius_tendsto (s : ℝ) :
    Tendsto (approachRadius s) atTop (𝓝 s) := by
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      ((tendsto_add_atTop_iff_nat 1).2
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  change Tendsto (fun n : ℕ => s * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 s)
  simpa only [sub_zero, mul_one] using
    (tendsto_const_nhds (x := s)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hq)

private theorem kernel_row_measurable (N : ℕ) (x : Space N) (s : ℝ) :
    Measurable (fun η : UnitSphere N => rieszKernel N 2 (x - s • η.1)) := by
  have hd : Measurable (fun η : UnitSphere N => x - s • η.1) :=
    (measurable_const : Measurable (fun _ : UnitSphere N => x)).sub
      (measurable_subtype_coe.const_smul s)
  exact (rieszKernel_measurable N 2).comp hd

/-- Fatou is used with genuinely derived constant integrals in the consumer. -/
private theorem integrable_of_fatou_constant {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {F : ℕ → A → ℝ} {f : A → ℝ} {c : ℝ}
    (hm : AEStronglyMeasurable f μ) (hpos : 0 ≤ᵐ[μ] f)
    (hI : ∀ n, Integrable (F n) μ) (hP : ∀ n, 0 ≤ᵐ[μ] F n)
    (hV : ∀ n, (∫ a, F n a ∂μ) = c)
    (hL : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (f a))) :
    Integrable f μ := by
  have hlim : (fun a => liminf (fun n => ENNReal.ofReal (F n a)) atTop) =ᵐ[μ]
      fun a => ENNReal.ofReal (f a) := by
    filter_upwards [hL] with a ha
    exact ((ENNReal.continuous_ofReal.tendsto (f a)).comp ha).liminf_eq
  have hval : ∀ n, (∫⁻ a, ENNReal.ofReal (F n a) ∂μ) = ENNReal.ofReal c := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (hP n), hV n]
  have hfatou := lintegral_liminf_le' (μ := μ) (u := (atTop : Filter ℕ))
    (fun n => (hI n).aemeasurable.ennreal_ofReal)
  rw [lintegral_congr_ae hlim] at hfatou
  simp only [hval, liminf_const] at hfatou
  exact (lintegral_ofReal_ne_top_iff_integrable hm hpos).mp
    (hfatou.trans_lt ENNReal.ofReal_lt_top).ne

private theorem shell_limit_ae {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (θ : UnitSphere N) :
    ∀ᵐ η ∂angularMeasure N,
      Tendsto (fun n => rieszKernel N 2 (approachRadius s n • θ.1 - s • η.1))
        atTop (𝓝 (rieszKernel N 2 (s • θ.1 - s • η.1))) := by
  filter_upwards [shell_pole_ne_ae hN hs θ] with η hη
  have hd : Tendsto (fun n => approachRadius s n • θ.1 - s • η.1) atTop
      (𝓝 (s • θ.1 - s • η.1)) :=
    ((approachRadius_tendsto s).smul_const θ.1).sub tendsto_const_nhds
  exact (rieszKernel_harmonicAt hN hη).1.continuousAt.tendsto.comp hd

/-- Equal-radius integrability is proved by the finite Fatou bound. -/
theorem shell_integrand_integrable_equalRadius {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) (θ : UnitSphere N) :
    Integrable (fun η : UnitSphere N => rieszKernel N 2 (s • θ.1 - s • η.1))
      (angularMeasure N) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  apply integrable_of_fatou_constant
    (F := fun n η => rieszKernel N 2 (approachRadius s n • θ.1 - s • η.1))
    (c := s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2))
  · exact (kernel_row_measurable N (s • θ.1) s).aestronglyMeasurable
  · exact Eventually.of_forall (fun η => rieszKernel_nonneg (by norm_num) hNr _)
  · intro n
    have hb := approachRadius_bounds hs n
    have hr : 0 < approachRadius s n := lt_of_lt_of_le (half_pos hs) hb.1
    have hx : ‖approachRadius s n • θ.1‖ ≠ s := by
      rw [norm_positive_smul_sphere θ hr]
      exact ne_of_lt hb.2
    exact shell_integrand_integrable hN hs hx
  · intro n
    exact Eventually.of_forall (fun η => rieszKernel_nonneg (by norm_num) hNr _)
  · intro n
    change shellProfile s θ (approachRadius s n) = _
    have hb := approachRadius_bounds hs n
    exact shellProfile_eq_origin_of_lt hN hs
      (lt_of_lt_of_le (half_pos hs) hb.1) hb.2 θ
  · exact shell_limit_ae hN hs θ

private theorem displacement_lower_bound {N : ℕ} {s r : ℝ} (hs : 0 < s)
    (hr : s / 2 ≤ r) (θ η : UnitSphere N) :
    (1 / 2 : ℝ) * ‖s • θ.1 - s • η.1‖ ≤ ‖r • θ.1 - s • η.1‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hη : ‖η.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using η.2
  have hi : ⟪θ.1, η.1⟫ ≤ (1 : ℝ) := by
    simpa only [hθ, hη, mul_one] using real_inner_le_norm θ.1 η.1
  have hp : 0 ≤ 2 * s * (r - s / 2) * (1 - ⟪θ.1, η.1⟫) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.le) (sub_nonneg.mpr hr))
      (sub_nonneg.mpr hi)
  have hid : ‖r • θ.1 - s • η.1‖ ^ 2 -
      (1 / 2 : ℝ) * ‖s • θ.1 - s • η.1‖ ^ 2 =
      (r - s) ^ 2 + 2 * s * (r - s / 2) * (1 - ⟪θ.1, η.1⟫) := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hθ, hη, one_pow, mul_one, real_inner_smul_left, real_inner_smul_right]
    ring
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)).mp
  nlinarith [sq_nonneg (r - s), sq_nonneg ‖s • θ.1 - s • η.1‖]

/-- A genuine uniform angular domination, independent of the approaching radius. -/
private theorem kernel_domination {N : ℕ} (hN : 3 ≤ N) {s r : ℝ} (hs : 0 < s)
    (hr : s / 2 ≤ r) (θ η : UnitSphere N) (hη : η ≠ θ) :
    ‖rieszKernel N 2 (r • θ.1 - s • η.1)‖ ≤
      (1 / 2 : ℝ) ^ (2 - (N : ℝ)) * rieszKernel N 2 (s • θ.1 - s • η.1) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hne : s • θ.1 - s • η.1 ≠ 0 := by
    intro hz
    apply hη
    apply Subtype.ext
    have heq := congrArg (fun x : Space N => s⁻¹ • x) (sub_eq_zero.mp hz)
    have hv : θ.1 = η.1 := by
      simpa only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using heq
    exact hv.symm
  have hbase : 0 < (1 / 2 : ℝ) * ‖s • θ.1 - s • η.1‖ :=
    mul_pos (by norm_num) (norm_pos_iff.mpr hne)
  have hpow := Real.rpow_le_rpow_of_nonpos hbase
    (displacement_lower_bound hs hr θ η) (sub_nonpos.mpr hNr.le)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg _)] at hpow
  have hc : 0 ≤ rieszConstant N 2 := (rieszConstant_pos (by norm_num) hNr).le
  rw [norm_rieszKernel (by norm_num) hNr, rieszKernel_eq_norm_rpow hNr]
  calc
    _ ≤ rieszConstant N 2 * ((1 / 2 : ℝ) ^ (2 - (N : ℝ)) *
        ‖s • θ.1 - s • η.1‖ ^ (2 - (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow hc
    _ = _ := by ring

/-- The actual equal-radius Gamma value, with no singular-shell oracle. -/
theorem shellProfile_eq_origin_equalRadius {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) (θ : UnitSphere N) :
    shellProfile s θ s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  let F : ℕ → UnitSphere N → ℝ := fun n η =>
    rieszKernel N 2 (approachRadius s n • θ.1 - s • η.1)
  let f : UnitSphere N → ℝ := fun η => rieszKernel N 2 (s • θ.1 - s • η.1)
  let M : ℝ := (1 / 2 : ℝ) ^ (2 - (N : ℝ))
  have hfm : Integrable f (angularMeasure N) := shell_integrand_integrable_equalRadius hN hs θ
  have hmeas : ∀ n, AEStronglyMeasurable (F n) (angularMeasure N) :=
    fun n => (kernel_row_measurable N (approachRadius s n • θ.1) s).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ η ∂angularMeasure N, ‖F n η‖ ≤ M * f η := by
    intro n
    filter_upwards [angular_ae_ne hN θ] with η hη
    exact kernel_domination hN hs (approachRadius_bounds hs n).1 θ η hη
  have hconv := tendsto_integral_of_dominated_convergence (fun η => M * f η)
    hmeas (hfm.const_mul M) hbound (shell_limit_ae hN hs θ)
  have hvalue : ∀ n, (∫ η, F n η ∂angularMeasure N) =
      s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
    intro n
    change shellProfile s θ (approachRadius s n) = _
    have hb := approachRadius_bounds hs n
    exact shellProfile_eq_origin_of_lt hN hs
      (lt_of_lt_of_le (half_pos hs) hb.1) hb.2 θ
  have hconst : Tendsto (fun n => ∫ η, F n η ∂angularMeasure N) atTop
      (𝓝 (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2))) := by
    simpa only [hvalue] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
        s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2)) atTop
        (𝓝 (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2))))
  exact tendsto_nhds_unique hconv hconst

/-- The genuine shell integrand is integrable at every observation point. -/
theorem shell_integrand_integrable_all {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (x : Space N) :
    Integrable (fun η : UnitSphere N => rieszKernel N 2 (x - s • η.1))
      (angularMeasure N) := by
  by_cases hxsh : ‖x‖ = s
  · have hx : x ≠ 0 := norm_pos_iff.mp (by rw [hxsh]; exact hs)
    let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    have heq : s • θ.1 = x := by
      change s • (‖x‖⁻¹ • x) = x
      rw [hxsh, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [← heq]
    exact shell_integrand_integrable_equalRadius hN hs θ
  · exact shell_integrand_integrable hN hs hxsh

/-- G1.1: the literal original Gamma Newton shell law, including equal radii. -/
theorem kernelShell_eq_max {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s)
    (x : Space N) :
    kernelShell N x s = (max ‖x‖ s) ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  by_cases hxsh : ‖x‖ = s
  · have hx : x ≠ 0 := norm_pos_iff.mp (by rw [hxsh]; exact hs)
    let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    rw [kernelShell_eq_shellProfile hN s θ x, hxsh, max_self]
    exact shellProfile_eq_origin_equalRadius hN hs θ
  · exact kernelShell_eq_max_of_norm_ne hN hs hxsh

end TfcTf000.NewtonShellBoundary
end S04

section S05
/-!
# The actual interior height derivative

DYY Lemma 2.1: continuity of the genuine clipped-mass inverse and its
derivative equal to the inverse superlevel volume.  Level-nullness remains
an explicit geometric input for this local helper and is not certified
here for original grounds or substituted for the height-convexity proof.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem height_at_zero {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) : height sigma 0 = 0 := by
  have h := height_heightMass hsigma hcont (show (0 : ℝ) ∈ Icc 0 (sigma 0) from ⟨le_rfl, hzero⟩)
  rw [heightMass_zero hsigma] at h
  exact h

theorem height_at_one {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) : height sigma 1 = sigma 0 := by
  have h := height_heightMass hsigma hcont (show sigma 0 ∈ Icc 0 (sigma 0) from ⟨hzero, le_rfl⟩)
  rw [heightMass_at_upper_bound hsigma (Filter.Eventually.of_forall hmax)] at h
  exact h

theorem height_mem_open {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    height sigma s ∈ Ioo 0 (sigma 0) := by
  have hmono := height_strictMonoOn hsigma hcont hzero hmax
  have hlow := hmono (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ⟨hs.1.le, hs.2.le⟩ hs.1
  have hupp := hmono ⟨hs.1.le, hs.2.le⟩ (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hs.2
  rw [height_at_zero hsigma hcont hzero] at hlow
  rw [height_at_one hsigma hcont hzero hmax] at hupp
  exact ⟨hlow, hupp⟩

theorem height_image {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    height sigma '' Icc 0 1 = Icc 0 (sigma 0) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact height_mem hsigma hcont hzero hmax hs
  · intro h hh
    refine ⟨heightMass sigma h, ?_, height_heightMass hsigma hcont hh⟩
    exact ⟨heightMass_nonnegative hsigma hh.1, heightMass_le_one hsigma hh.1⟩

theorem height_continuousAt {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ContinuousAt (height sigma) s := by
  apply (height_strictMonoOn hsigma hcont hzero hmax).continuousAt_of_image_mem_nhds
    (Icc_mem_nhds hs.1 hs.2)
  rw [height_image hsigma hcont hzero hmax]
  have hH := height_mem_open hsigma hcont hzero hmax hs
  exact Icc_mem_nhds hH.1 hH.2

theorem superlevelVolume_pos {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hcont : Continuous sigma)
    {h : ℝ} (hh : 0 < h) (htop : h < sigma 0) :
    0 < (lebesgue N).real {x | h < sigma x} := by
  letI : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  have hpos : 0 < lebesgue N {x | h < sigma x} :=
    IsOpen.measure_pos _ (isOpen_lt continuous_const hcont) ⟨0, htop⟩
  exact ENNReal.toReal_pos hpos.ne' (hsigma.measure_gt_lt_top hh).ne

theorem height_hasDerivAt {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hlevel : lebesgue params.N {x | sigma x = height sigma s} = 0) :
    HasDerivAt (height sigma)
      ((lebesgue params.N).real {x | height sigma s < sigma x})⁻¹ s := by
  have hH := height_mem_open hsigma hcont hzero hmax hs
  apply HasDerivAt.of_local_left_inverse (height_continuousAt hsigma hcont hzero hmax hs)
    (heightMass_hasDerivAt hsigma.2.1 hcont hH.1 hlevel)
    (superlevelVolume_pos hsigma.2.1 hcont hH.1 hH.2).ne'
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
  exact heightMass_height hsigma hcont hzero hmax ht

end TfcTf000.P2Mass
end S05
