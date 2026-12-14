import Conjectures.Tfc.Tf010.AlphaZeroBall
import Conjectures.Tfc.Tf010.AlphaZeroBallLimit
import Conjectures.Tfc.Tf010.AlphaZeroMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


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

noncomputable section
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
        massL2 g ^ ((1 : ℝ) / 2) * massL2 (f - g) ^ ((1 : ℝ) / 2) := by
      exact add_le_add (crossCorrelation_abs_le (hf.sub hg) hf z) (crossCorrelation_abs_le hg (hf.sub hg) z)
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
