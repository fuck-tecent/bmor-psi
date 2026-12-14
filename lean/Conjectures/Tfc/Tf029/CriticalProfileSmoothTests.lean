import Conjectures.Tfc.Tf029.CriticalProfileTestRiesz
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.UniformSpace.HeineCantor

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual compact nonnegative Lipschitz tests for a bounded measurable density

F042 / TF029, the supporting classical approximation passage in Section 1.
Continuous compact L2 approximation produces a genuine AE subsequence.
Uniform smooth approximation, a literal fixed smooth ball cutoff, and
scalar max/min clipping give actual nonnegative compact Lipschitz tests
with the SAME bound and support ball, converging AE to the actual source.
Neither this sequence nor any AE convergence is assumed. The later moment
and Riesz DCT consumers retain all finite positive powers, including m<1.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).Regular := by
  unfold lebesgue
  infer_instance

/-- The only source inputs are the actual bounded measurable compact test
class. The limit and its compact Lipschitz approximants are constructed. -/
theorem exists_bounded_compact_lipschitz_tests {N : ℕ} {f : Profile N} {B R : ℝ}
    (hR : 0 ≤ R) (hB0 : 0 ≤ B) (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ g : ℕ → Profile N, (∀ j, ∃ K : NNReal, LipschitzWith K (g j)) ∧
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ B) ∧
      (∀ j x, R + 2 < ‖x‖ → g j x = 0) ∧
      ∀ᵐ x ∂lebesgue N, Tendsto (fun j => g j x) atTop (𝓝 (f x)) := by
  classical
  have hf : MemLp f 2 (lebesgue N) :=
    (compact_test_hasCompactSupport hsupport).memLp_of_bound hm B
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hB x).1] using (hB x).2)
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hepsilon (j : ℕ) : 0 < epsilon j := by dsimp only [epsilon]; positivity
  have hE : Tendsto epsilon atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc (j : ℕ) : ∃ c : Profile N, HasCompactSupport c ∧
      eLpNorm (f - c) 2 (lebesgue N) ≤ ENNReal.ofReal (epsilon j) ∧
      Continuous c ∧ MemLp c 2 (lebesgue N) :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (hepsilon j)).ne'
  choose c hcSupp hcNorm hcCont hcMem using hc
  have hNorm : Tendsto (fun j => eLpNorm (c j - f) 2 (lebesgue N))
      atTop (𝓝 (0 : ENNReal)) := by
    have hUpper : Tendsto (fun j => ENNReal.ofReal (epsilon j)) atTop (𝓝 (0 : ENNReal)) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hE
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    · intro j
      exact (zero_le : (0 : ENNReal) ≤ eLpNorm (c j - f) 2 (lebesgue N))
    · intro j
      change eLpNorm (c j - f) 2 (lebesgue N) ≤ ENNReal.ofReal (epsilon j)
      rw [eLpNorm_sub_comm]
      exact hcNorm j
  have hMeasure : TendstoInMeasure (lebesgue N) c atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
      hNorm
  obtain ⟨sigma, hsigma, hAE⟩ := hMeasure.exists_seq_tendsto_ae
  have hSmooth (j : ℕ) : ∃ s : Profile N, ContDiff ℝ ∞ s ∧
      ∀ x, dist (s x) (c (sigma j) x) < epsilon j :=
    ((hcSupp (sigma j)).uniformContinuous_of_continuous (hcCont (sigma j))).exists_contDiff_dist_le
      (hepsilon j)
  choose s hsCont hsError using hSmooth
  have hsAE : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => s j x) atTop (𝓝 (f x)) := by
    filter_upwards [hAE] with x hx
    have herr : Tendsto (fun j => s j x - c (sigma j) x) atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero_norm (fun j => by simpa only [dist_eq_norm] using (hsError j x).le) hE
    have hsum := herr.add hx
    simpa only [sub_add_cancel, zero_add] using hsum
  let phi : ContDiffBump (0 : Space N) :=
    { rIn := R + 1
      rOut := R + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let g : ℕ → Profile N := fun j x => max 0 (min (phi x * s j x) B)
  have hLip (j : ℕ) : ∃ K : NNReal, LipschitzWith K (g j) := by
    have hComp : HasCompactSupport (fun x => phi x * s j x) := phi.hasCompactSupport.mul_right
    have hDiff : ContDiff ℝ ∞ (fun x => phi x * s j x) := phi.contDiff.mul (hsCont j)
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hComp hDiff (by simp)
    exact ⟨K, (hK.min_const B).const_max 0⟩
  have hgB (j : ℕ) (x : Space N) : 0 ≤ g j x ∧ g j x ≤ B :=
    ⟨le_max_left _ _, max_le hB0 (min_le_right _ _)⟩
  have hgSupport (j : ℕ) (x : Space N) (hx : R + 2 < ‖x‖) : g j x = 0 := by
    have hphi : phi x = 0 := phi.zero_of_le_dist (by
      change R + 2 ≤ dist x 0
      simpa only [dist_zero_right] using hx.le)
    simp only [g, hphi, zero_mul, min_eq_left hB0, max_self]
  have hPhi (x : Space N) : phi x * f x = f x := by
    by_cases hx : ‖x‖ ≤ R
    · have hphi : phi x = 1 := phi.one_of_mem_closedBall (by
        change dist x 0 ≤ R + 1
        rw [dist_zero_right]
        linarith)
      simp only [hphi, one_mul]
    · rw [hsupport x (lt_of_not_ge hx), mul_zero]
  refine ⟨g, hLip, hgB, hgSupport, ?_⟩
  filter_upwards [hsAE] with x hx
  have hmul : Tendsto (fun j => phi x * s j x) atTop (𝓝 (phi x * f x)) := hx.const_mul _
  have hclip : Tendsto (fun j => max 0 (min (phi x * s j x) B)) atTop
      (𝓝 (max 0 (min (phi x * f x) B))) :=
    tendsto_const_nhds.max (hmul.min tendsto_const_nhds)
  simpa only [g, hPhi, min_eq_left (hB x).2, max_eq_right (hB x).1] using hclip

end TfcTf000.CriticalProfile
