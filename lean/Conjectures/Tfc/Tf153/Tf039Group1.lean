import Conjectures.Tfc.Tf153.Tf000Group1
import Conjectures.Tfc.Tf153.Tf000Group3
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf039 by epiclolia (ef69c7130), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf039.AlphaZeroCorrelation
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual correlation and L2/L1 pair estimates

F040, shape-proof Sections 3.1 and 4. The quantities below are the literal
Euclidean integrals, not assumed correlation functions or supplied bounds.
Translation covariance is reused from Representatives. The L2/L1 near-pair
bound and the bounded-kernel L1 far-pair bound prove product integrability
before taking or rearranging integrals. The critical negative near-term
identity will consume the proved correlation/translation-error identity.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.AlphaZero

def correlation {N : ℕ} (f : Profile N) (z : Space N) : ℝ :=
  ∫ x, f x * f (x - z) ∂lebesgue N

def translationError {N : ℕ} (f : Profile N) (z : Space N) : ℝ :=
  massL2 (f - translate z f)

def pairIntegrand {N : ℕ} (K f g : Profile N) (z : Space N × Space N) : ℝ :=
  f z.1 * K (z.1 - z.2) * g z.2

def pairEnergy {N : ℕ} (K f g : Profile N) : ℝ :=
  ∫ z, pairIntegrand K f g z ∂((lebesgue N).prod (lebesgue N))

private theorem square_integrable {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) : Integrable (fun x => f x ^ 2) (lebesgue N) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    hf.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)

theorem correlation_integrable {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (z : Space N) :
    Integrable (fun x => f x * f (x - z)) (lebesgue N) := by
  have h : Integrable (f * translate z f) (lebesgue N) :=
    hf.integrable_mul (memLp_translate hf z)
  exact h.congr (Filter.Eventually.of_forall fun x => rfl)

theorem correlation_zero {N : ℕ} (f : Profile N) : correlation f 0 = massL2 f := by
  unfold correlation massL2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change f x * f (x - 0) = |f x| ^ 2
    rw [sub_zero, sq_abs, pow_two]

theorem correlation_abs_le {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (z : Space N) : |correlation f z| ≤ massL2 f := by
  have hshift := memLp_translate hf z
  have hholder : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have hbound := integral_mul_norm_le_Lp_mul_Lq hholder
    (by simpa using hf) (by simpa using hshift)
  have hAshift : (∫ x, ‖translate z f x‖ ^ (2 : ℝ) ∂lebesgue N) = massL2 f := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, massL2] using massL2_translate z f
  have hA : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂lebesgue N) = massL2 f := by
    simp only [Real.norm_eq_abs, Real.rpow_two, massL2]
  rw [hA, hAshift] at hbound
  have hroot : massL2 f ^ ((1 : ℝ) / 2) * massL2 f ^ ((1 : ℝ) / 2) = massL2 f := by
    rw [← Real.rpow_add_of_nonneg (massL2_nonneg f) (by norm_num) (by norm_num)]
    norm_num
  rw [hroot] at hbound
  calc
    |correlation f z| ≤ ∫ x, ‖f x * f (x - z)‖ ∂lebesgue N := by
      simpa only [correlation, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => f x * f (x - z))
    _ ≤ massL2 f := by
      simpa only [norm_mul, translate] using hbound

theorem correlation_nonneg {N : ℕ} {f : Profile N} (hf : NonnegativeAE f)
    (z : Space N) : 0 ≤ correlation f z := by
  apply integral_nonneg_of_ae
  have hs := (nonnegativeAE_translate_iff z f).2 hf
  filter_upwards [hf, hs] with x hx hxz
  exact mul_nonneg hx hxz

/-- The actual L2 translation error, with no regularity or supplied identity. -/
theorem translationError_eq {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (z : Space N) :
    translationError f z = 2 * massL2 f - 2 * correlation f z := by
  have hi := square_integrable hf
  have hj := square_integrable (memLp_translate hf z)
  have hp := correlation_integrable hf z
  have hshift : (∫ x, translate z f x ^ 2 ∂lebesgue N) = massL2 f := by
    simpa only [massL2, sq_abs] using massL2_translate z f
  calc
    translationError f z = ∫ x, (f x ^ 2 + translate z f x ^ 2) -
        2 * (f x * f (x - z)) ∂lebesgue N := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [translationError, massL2, Pi.sub_apply, translate, sq_abs]
        ring
    _ = 2 * massL2 f - 2 * correlation f z := by
      have hij : Integrable (fun x => f x ^ 2 + translate z f x ^ 2) (lebesgue N) :=
        (hi.add hj).congr (Filter.Eventually.of_forall fun x => rfl)
      rw [integral_sub hij (hp.const_mul 2), integral_add hi hj,
        integral_const_mul, hshift]
      simp only [massL2, sq_abs, correlation]
      ring

theorem correlation_eq_error {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (z : Space N) :
    correlation f z = massL2 f - translationError f z / 2 := by
  rw [translationError_eq hf z]
  ring

private theorem square_kernel_left_integrable {N : ℕ} {K f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hK : Integrable K (lebesgue N)) :
    Integrable (fun z : Space N × Space N => f z.1 ^ 2 * |K (z.1 - z.2)|)
      ((lebesgue N).prod (lebesgue N)) := by
  dsimp only [lebesgue] at hf hK ⊢
  have hs : Integrable (fun x => f x ^ 2) (volume : Measure (Space N)) :=
    square_integrable hf
  have hk : Integrable (fun x => |K x|) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs] using hK.norm
  have h := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
    (hs.mul_prod hk.comp_neg)
  simpa only [Function.comp_def, neg_sub] using h

private theorem square_kernel_right_integrable {N : ℕ} {K f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hK : Integrable K (lebesgue N)) :
    Integrable (fun z : Space N × Space N => f z.2 ^ 2 * |K (z.1 - z.2)|)
      ((lebesgue N).prod (lebesgue N)) := by
  dsimp only [lebesgue] at hf hK ⊢
  have hs : Integrable (fun x => f x ^ 2) (volume : Measure (Space N)) :=
    square_integrable hf
  have hk : Integrable (fun x => |K x|) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs] using hK.norm
  have h := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
    (hk.mul_prod hs)
  simpa only [Function.comp_def, mul_comm] using h

/-- The near-field criterion includes the endpoint r=2, t=1. -/
theorem pairIntegrable_L2_L1 {N : ℕ} {K f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hK : Integrable K (lebesgue N)) :
    Integrable (pairIntegrand K f f) ((lebesgue N).prod (lebesgue N)) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hl := square_kernel_left_integrable hf hK
  have hr := square_kernel_right_integrable hf hK
  have hKd : AEStronglyMeasurable (fun z : Space N × Space N => K (z.1 - z.2))
      ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hK ⊢
    exact hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub (volume : Measure (Space N)) volume)
  refine ((hl.add hr).div_const 2).mono'
    ((hf.aestronglyMeasurable.comp_fst.mul hKd).mul
      hf.aestronglyMeasurable.comp_snd) ?_
  exact Filter.Eventually.of_forall fun z => by
    simp only [pairIntegrand, Real.norm_eq_abs, abs_mul, Pi.add_apply, sq_abs]
    have hsq := mul_nonneg (sq_nonneg (|f z.1| - |f z.2|)) (abs_nonneg (K (z.1 - z.2)))
    simp only [sub_sq, sq_abs] at hsq
    nlinarith

/-- Actual signed pair bound, not an assumed convolution estimate. -/
theorem pairEnergy_abs_bound_L2_L1 {N : ℕ} {K f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hK : Integrable K (lebesgue N)) :
    |pairEnergy K f f| ≤ massL2 f * (∫ x, |K x| ∂lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hl := square_kernel_left_integrable hf hK
  have hr := square_kernel_right_integrable hf hK
  have hi := pairIntegrable_L2_L1 hf hK
  have hleft : (∫ z : Space N × Space N, f z.1 ^ 2 * |K (z.1 - z.2)|
      ∂((lebesgue N).prod (lebesgue N))) = massL2 f * (∫ x, |K x| ∂lebesgue N) := by
    rw [integral_prod _ hl]
    simp_rw [integral_const_mul, integral_sub_left_eq_self (fun x => |K x|) (lebesgue N)]
    rw [integral_mul_const]
    simp only [massL2, sq_abs]
  have hright : (∫ z : Space N × Space N, f z.2 ^ 2 * |K (z.1 - z.2)|
      ∂((lebesgue N).prod (lebesgue N))) = massL2 f * (∫ x, |K x| ∂lebesgue N) := by
    rw [integral_prod_symm _ hr]
    simp_rw [integral_const_mul,
      integral_sub_right_eq_self (fun x => |K x|)]
    rw [integral_mul_const]
    simp only [massL2, sq_abs]
  calc
    |pairEnergy K f f| ≤ ∫ z, ‖pairIntegrand K f f z‖
        ∂((lebesgue N).prod (lebesgue N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (pairIntegrand K f f)
    _ ≤ ∫ z : Space N × Space N,
        (f z.1 ^ 2 * |K (z.1 - z.2)| + f z.2 ^ 2 * |K (z.1 - z.2)|) / 2
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_mono_ae hi.norm ((hl.add hr).div_const 2)
      exact Filter.Eventually.of_forall fun z => by
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul, Pi.add_apply]
        have hsq := mul_nonneg (sq_nonneg (|f z.1| - |f z.2|)) (abs_nonneg (K (z.1 - z.2)))
        simp only [sub_sq, sq_abs] at hsq
        nlinarith
    _ = massL2 f * (∫ x, |K x| ∂lebesgue N) := by
      rw [integral_div, integral_add hl hr, hleft, hright]
      ring

theorem pairIntegrable_L1_bounded {N : ℕ} {K f : Profile N} {B : ℝ}
    (hf : Integrable f (lebesgue N)) (hK : Measurable K)
    (hB : 0 ≤ B) (hbound : ∀ x, |K x| ≤ B) :
    Integrable (pairIntegrand K f f) ((lebesgue N).prod (lebesgue N)) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hprod : Integrable (fun z : Space N × Space N => |f z.1| * |f z.2|)
      ((lebesgue N).prod (lebesgue N)) := by
    simpa only [Real.norm_eq_abs] using hf.norm.mul_prod hf.norm
  have hKd : Measurable (fun z : Space N × Space N => K (z.1 - z.2)) :=
    hK.comp (measurable_fst.sub measurable_snd)
  refine (hprod.const_mul B).mono'
    ((hf.aestronglyMeasurable.comp_fst.mul hKd.aestronglyMeasurable).mul
      hf.aestronglyMeasurable.comp_snd) ?_
  exact Filter.Eventually.of_forall fun z => by
    simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]
    calc
      |f z.1| * |K (z.1 - z.2)| * |f z.2| ≤ |f z.1| * B * |f z.2| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring

theorem pairEnergy_abs_bound_L1_bounded {N : ℕ} {K f : Profile N} {B : ℝ}
    (hf : Integrable f (lebesgue N)) (hK : Measurable K)
    (hB : 0 ≤ B) (hbound : ∀ x, |K x| ≤ B) :
    |pairEnergy K f f| ≤ B * (∫ x, |f x| ∂lebesgue N) ^ 2 := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hi := pairIntegrable_L1_bounded hf hK hB hbound
  have hprod : Integrable (fun z : Space N × Space N => |f z.1| * |f z.2|)
      ((lebesgue N).prod (lebesgue N)) := by
    simpa only [Real.norm_eq_abs] using hf.norm.mul_prod hf.norm
  calc
    |pairEnergy K f f| ≤ ∫ z, ‖pairIntegrand K f f z‖
        ∂((lebesgue N).prod (lebesgue N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (pairIntegrand K f f)
    _ ≤ ∫ z : Space N × Space N, B * (|f z.1| * |f z.2|)
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_mono_ae hi.norm (hprod.const_mul B)
      exact Filter.Eventually.of_forall fun z => by
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]
        calc
          |f z.1| * |K (z.1 - z.2)| * |f z.2| ≤ |f z.1| * B * |f z.2| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _)) (abs_nonneg _)
          _ = _ := by ring
    _ = B * (∫ x, |f x| ∂lebesgue N) ^ 2 := by
      have hmul : (∫ z : Space N × Space N, |f z.1| * |f z.2|
          ∂((lebesgue N).prod (lebesgue N))) =
          (∫ x, |f x| ∂lebesgue N) * (∫ x, |f x| ∂lebesgue N) :=
        integral_prod_mul (fun x : Space N => |f x|) (fun x : Space N => |f x|)
      rw [integral_const_mul, hmul]
      ring

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroCorrelationIntegral
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual displacement/correlation change of variables

F040, shape-proof Section 3.1. The two-point real interaction is changed to
the literal weighted correlation integral by a measure-preserving shear,
actual product integrability and Fubini. The original-domain consumers pay
their product input using the frozen universal Riesz integrability theorem;
they do not assume a target correlation formula or interaction finiteness.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.AlphaZero

private theorem displacement_data {N : ℕ} {K f : Profile N}
    (hint : Integrable (pairIntegrand K f f) ((lebesgue N).prod (lebesgue N))) :
    Integrable (fun z => K z * correlation f z) (lebesgue N) ∧
      pairEnergy K f f = ∫ z, K z * correlation f z ∂lebesgue N := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let F : Space N × Space N → ℝ :=
    fun z => pairIntegrand K f f (z.1, z.1 + z.2)
  have hmp := measurePreserving_prod_add (lebesgue N) (lebesgue N)
  have hFI : Integrable F ((lebesgue N).prod (lebesgue N)) :=
    hmp.integrable_comp_of_integrable hint
  have hchange : (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) = pairEnergy K f f :=
    hmp.integral_comp (MeasurableEquiv.shearAddRight (Space N)).measurableEmbedding
      (pairIntegrand K f f)
  have hrow (z : Space N) : (∫ x, F (x, z) ∂lebesgue N) = K (-z) * correlation f (-z) := by
    calc
      _ = ∫ x, K (-z) * (f x * f (x + z)) ∂lebesgue N := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          simp only [F, pairIntegrand, sub_add_eq_sub_sub, sub_self, zero_sub]
          ring
      _ = _ := by
        rw [integral_const_mul]
        simp only [correlation, sub_neg_eq_add]
  have hneg : Integrable (fun z => K (-z) * correlation f (-z)) (lebesgue N) := by
    apply hFI.integral_prod_right.congr
    exact Filter.Eventually.of_forall hrow
  constructor
  · simpa only [neg_neg] using hneg.comp_neg
  · calc
      pairEnergy K f f = ∫ z, F z ∂((lebesgue N).prod (lebesgue N)) := hchange.symm
      _ = ∫ z, ∫ x, F (x, z) ∂lebesgue N ∂lebesgue N := integral_prod_symm _ hFI
      _ = ∫ z, K (-z) * correlation f (-z) ∂lebesgue N :=
        integral_congr_ae (Filter.Eventually.of_forall hrow)
      _ = _ := integral_neg_eq_self (fun z => K z * correlation f z) (lebesgue N)

theorem weighted_correlation_integrable {N : ℕ} {K f : Profile N}
    (hint : Integrable (pairIntegrand K f f) ((lebesgue N).prod (lebesgue N))) :
    Integrable (fun z => K z * correlation f z) (lebesgue N) :=
  (displacement_data hint).1

theorem pairEnergy_eq_correlation {N : ℕ} {K f : Profile N}
    (hint : Integrable (pairIntegrand K f f) ((lebesgue N).prod (lebesgue N))) :
    pairEnergy K f f = ∫ z, K z * correlation f z ∂lebesgue N :=
  (displacement_data hint).2

/-- The requested correlation identity is a consequence for every REAL
original admissible profile, with no extra finiteness or support input. -/
theorem interaction_eq_correlation {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) :
    interaction params u = ∫ z, rieszKernel params.N params.alpha z *
      correlation (absPow params.p u) z ∂lebesgue params.N := by
  have hi : Integrable (pairIntegrand (rieszKernel params.N params.alpha)
      (absPow params.p u) (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    exact (hu.coulomb_integrable hp).congr (Filter.Eventually.of_forall fun z => by
      change absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2) =
          absPow params.p u z.1 * rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2
      ring)
  have hpair : interaction params u = pairEnergy (rieszKernel params.N params.alpha)
      (absPow params.p u) (absPow params.p u) := by
    simpa only [pairEnergy, pairIntegrand, mul_assoc] using hu.interaction_eq_coulomb hp
  exact hpair.trans (pairEnergy_eq_correlation hi)

theorem original_weighted_correlation_integrable {params : Parameters}
    (hp : params.IsAdmissible) {u : Profile params.N} (hu : AdmissibleFunction params u) :
    Integrable (fun z => rieszKernel params.N params.alpha z *
      correlation (absPow params.p u) z) (lebesgue params.N) := by
  apply weighted_correlation_integrable
  exact (hu.coulomb_integrable hp).congr (Filter.Eventually.of_forall fun z => by
    change absPow params.p u z.1 *
      (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2) =
        absPow params.p u z.1 * rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2
    ring)

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.P2MassMoments
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Original quadratic ground moments

Steps 1 and the parameter identities for Steps 2--3 of the existing
U-P2-MASS consumer.  The original Gamma kernel, real L2/Lq class and
full own-P minimum are the imported TfcTf000 definitions.  No mass is prescribed.
This file does not prove uniqueness or a height-interpolation theorem.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.P2Mass

/-- The probability entropy exponent, with the original real q. -/
def entropyExponent (params : Parameters) : ℝ := params.q / 2

/-- The local-moment exponent of the sharp quadratic quotient. -/
def beta (params : Parameters) : ℝ :=
  2 * ((params.N : ℝ) - params.alpha) / ((params.N : ℝ) * (params.q - 2))

/-- The mass exponent of the sharp quadratic quotient. -/
def massExponent (params : Parameters) : ℝ :=
  1 + params.alpha / (params.N : ℝ) - beta params

/-- Both excluded source endpoints are retained: q=4 and N=1 are allowed. -/
theorem parameters_admissible {params : Parameters} (hN : 1 ≤ params.N)
    (ha : 0 < params.alpha) (haN : params.alpha < (params.N : ℝ))
    (hp : params.p = 2) (hq : 4 ≤ params.q) : params.IsAdmissible := by
  have hNr : (0 : ℝ) < params.N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNa : 0 < (params.N : ℝ) + params.alpha := by positivity
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [hp, div_lt_iff₀ hNr]
    linarith
  · rw [hp]
    apply lt_of_lt_of_le _ hq
    rw [div_lt_iff₀ hNa]
    nlinarith

theorem entropyExponent_ge_two {params : Parameters} (hq : 4 ≤ params.q) :
    2 ≤ entropyExponent params := by
  unfold entropyExponent
  linarith

theorem beta_pos {params : Parameters} (hparams : params.IsAdmissible) :
    0 < beta params := by
  unfold beta
  exact div_pos (mul_pos two_pos (sub_pos.mpr hparams.alpha_lt_N))
    (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))

theorem beta_lt_one {params : Parameters} (hparams : params.IsAdmissible)
    (hq : 4 ≤ params.q) : beta params < 1 := by
  unfold beta
  rw [div_lt_one (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))]
  have hN := hparams.N_pos_real
  have ha := hparams.alpha_pos
  nlinarith

theorem massExponent_pos {params : Parameters} (hparams : params.IsAdmissible)
    (hq : 4 ≤ params.q) : 0 < massExponent params := by
  have hb := beta_lt_one hparams hq
  have ha := div_pos hparams.alpha_pos hparams.N_pos_real
  unfold massExponent
  linarith

theorem exponents_dilation {params : Parameters} (hparams : params.IsAdmissible) :
    (params.N : ℝ) * (massExponent params + beta params) =
      (params.N : ℝ) + params.alpha := by
  unfold massExponent
  field_simp [hparams.N_pos_real.ne']
  ring

theorem exponents_amplitude {params : Parameters} (hparams : params.IsAdmissible) :
    2 * massExponent params + params.q * beta params = 4 := by
  unfold massExponent beta
  field_simp [hparams.N_pos_real.ne', (sub_pos.mpr hparams.q_gt_two).ne']
  ring

theorem ground_localLq_eq_beta_interaction {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp : params.p = 2) :
    localLq params.q u = params.q * beta params / 4 * interaction params u := by
  have hqne := hu.isAdmissible.q_pos.ne'
  have hNne := hu.isAdmissible.N_pos_real.ne'
  have hq2ne := (sub_pos.mpr hu.isAdmissible.q_gt_two).ne'
  have hcost := hu.isPohozaevCompetitor.cost_balance
  rw [hp] at hcost
  unfold localEnergy at hcost
  have hclear : 2 * (params.N : ℝ) * params.q * massL2 u +
      4 * (params.N : ℝ) * localLq params.q u =
      params.q * ((params.N : ℝ) + params.alpha) * interaction params u := by
    field_simp [hqne] at hcost
    nlinarith [hcost]
  have hneh := hu.isSolution.nehari hu.isAdmissible
  have hB : 2 * (params.N : ℝ) * (params.q - 2) * localLq params.q u =
      params.q * ((params.N : ℝ) - params.alpha) * interaction params u := by
    linear_combination -hclear - 2 * (params.N : ℝ) * params.q * hneh
  unfold beta
  field_simp [hNne, hq2ne]
  nlinarith [hB]

theorem ground_massL2_eq_interaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) :
    massL2 u = (1 - params.q * beta params / 4) * interaction params u := by
  have hB := ground_localLq_eq_beta_interaction hu hp
  have hneh := hu.isSolution.nehari hu.isAdmissible
  nlinarith

theorem ground_energy_eq_interaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) :
    energy params u = params.alpha * interaction params u / (4 * (params.N : ℝ)) := by
  have hcost := hu.isPohozaevCompetitor.cost_balance
  rw [hp] at hcost
  rw [energy_eq_localEnergy, hp]
  field_simp [hu.isAdmissible.N_pos_real.ne']
  nlinarith [hcost]

/-- This is a consumer of the existing common-moment proofs, not a new
definition of a ground or a premise of prescribed common mass. -/
theorem original_common_moments {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    energy params u = energy params v ∧
      interaction params u = interaction params v ∧
      massL2 u = massL2 v ∧ localLq params.q u = localLq params.q v :=
  ⟨hu.common_energy hv, hu.common_interaction hv,
    hu.common_massL2 hv, hu.common_localLq hv⟩

end TfcTf000.P2Mass
end
end

-- Conjectures.Tfc.Tf039.P2MassScaling
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Actual amplitude/dilation matching for the quadratic quotient

Step 2 of the existing U-P2-MASS proof.  The matching profile is an actual
real original-domain function.  Its interaction comparison uses the imported
full own-P minimum through FixedCostInteraction, not a supplied quotient law.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.P2Mass

def amplitude {N : ℕ} (c : ℝ) (u : Profile N) : Profile N := fun x => c * u x

theorem amplitude_admissible {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (c : ℝ) :
    AdmissibleFunction params (amplitude c u) :=
  ⟨hu.1.const_mul c, hu.2.const_mul c⟩

theorem amplitude_nonzero {N : ℕ} {u : Profile N} (hu : NonzeroAE u)
    {c : ℝ} (hc : c ≠ 0) : NonzeroAE (amplitude c u) := by
  intro hzero
  apply hu
  filter_upwards [hzero] with x hx
  change c * u x = 0 at hx
  change u x = 0
  exact (mul_eq_zero.mp hx).resolve_left hc

theorem absPow_amplitude {N : ℕ} (r : ℝ) (u : Profile N) {c : ℝ}
    (hc : 0 ≤ c) (x : Space N) :
    absPow r (amplitude c u) x = c ^ r * absPow r u x := by
  unfold absPow amplitude
  rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg (u x))]

theorem massL2_amplitude {N : ℕ} (c : ℝ) (u : Profile N) :
    massL2 (amplitude c u) = c ^ 2 * massL2 u := by
  unfold massL2 amplitude
  simp_rw [abs_mul, mul_pow, sq_abs]
  exact integral_const_mul _ _

theorem localLq_amplitude {N : ℕ} (q : ℝ) (u : Profile N) {c : ℝ}
    (hc : 0 ≤ c) : localLq q (amplitude c u) = c ^ q * localLq q u := by
  unfold localLq
  simp_rw [absPow_amplitude q u hc]
  exact integral_const_mul _ _

theorem potential_amplitude (params : Parameters) (u : Profile params.N)
    {c : ℝ} (hc : 0 ≤ c) (x : Space params.N) :
    potential params (amplitude c u) x = c ^ params.p * potential params u x := by
  unfold potential
  calc
    (∫ y, rieszKernel params.N params.alpha (x - y) *
        absPow params.p (amplitude c u) y ∂lebesgue params.N) =
      ∫ y, c ^ params.p * (rieszKernel params.N params.alpha (x - y) *
        absPow params.p u y) ∂lebesgue params.N := by
          congr 1
          funext y
          rw [absPow_amplitude params.p u hc]
          ring
    _ = _ := integral_const_mul _ _

theorem interaction_amplitude_quadratic {params : Parameters}
    (hp : params.p = 2) (u : Profile params.N) {c : ℝ} (hc : 0 ≤ c) :
    interaction params (amplitude c u) = c ^ 4 * interaction params u := by
  unfold interaction
  calc
    (∫ x, potential params (amplitude c u) x *
        absPow params.p (amplitude c u) x ∂lebesgue params.N) =
      ∫ x, c ^ 4 * (potential params u x * absPow params.p u x)
        ∂lebesgue params.N := by
          congr 1
          funext x
          rw [potential_amplitude params u hc, absPow_amplitude params.p u hc,
            hp, Real.rpow_two]
          ring
    _ = _ := integral_const_mul _ _

theorem localLq_eq_zero_iff {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q) :
    localLq params.q u = 0 ↔ u =ᵐ[lebesgue params.N] 0 := by
  have hnn : (0 : Profile params.N) ≤ᵐ[lebesgue params.N] absPow params.q u :=
    Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg (u x)) _)
  constructor
  · intro hzero
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (hu.localLq_integrable hq)).1 hzero
    filter_upwards [hae] with x hx
    change |u x| ^ params.q = 0 at hx
    change u x = 0
    exact abs_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg (u x))).mp hx).1
  · intro hzero
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with x hx
    change u x = 0 at hx
    simp [absPow, hx, Real.zero_rpow hq.ne']

theorem localLq_pos {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q) (hnz : NonzeroAE u) :
    0 < localLq params.q u := by
  have hne : localLq params.q u ≠ 0 := fun h => hnz ((localLq_eq_zero_iff hu hq).mp h)
  exact lt_of_le_of_ne (localLq_nonneg params.q u) hne.symm

def momentProduct (params : Parameters) (u : Profile params.N) : ℝ :=
  massL2 u ^ massExponent params * localLq params.q u ^ beta params

def sharpConstant (params : Parameters) (u : Profile params.N) : ℝ :=
  interaction params u / momentProduct params u

theorem momentProduct_pos {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q) (hnz : NonzeroAE u) :
    0 < momentProduct params u :=
  mul_pos (Real.rpow_pos_of_pos (hu.massL2_pos hnz) _)
    (Real.rpow_pos_of_pos (localLq_pos hu hq hnz) _)

/-- An actual matched original-domain competitor; no fixed mass is imposed
on the original v. -/
theorem exists_matched_profile {params : Parameters} {u v : Profile params.N}
    (hparams : params.IsAdmissible)
    (hu : AdmissibleFunction params u) (hunz : NonzeroAE u)
    (hv : AdmissibleFunction params v) (hvnz : NonzeroAE v) :
    ∃ c t : ℝ, 0 < c ∧ 0 < t ∧
      massL2 (amplitude c (dilate t v)) = massL2 u ∧
      localLq params.q (amplitude c (dilate t v)) = localLq params.q u := by
  have hAu := hu.massL2_pos hunz
  have hAv := hv.massL2_pos hvnz
  have hBu := localLq_pos hu hparams.q_pos hunz
  have hBv := localLq_pos hv hparams.q_pos hvnz
  let ratio := localLq params.q u * massL2 v / (massL2 u * localLq params.q v)
  have hratio : 0 < ratio := div_pos (mul_pos hBu hAv) (mul_pos hAu hBv)
  let c : ℝ := ratio ^ (params.q - 2)⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos hratio _
  have hcroot : c ^ (params.q - 2) = ratio :=
    Real.rpow_inv_rpow hratio.le (sub_pos.mpr hparams.q_gt_two).ne'
  have hcq : c ^ params.q = ratio * c ^ 2 := by
    calc
      c ^ params.q = c ^ ((params.q - 2) + 2) := by congr 1; ring
      _ = c ^ (params.q - 2) * c ^ (2 : ℝ) := Real.rpow_add hc _ _
      _ = ratio * c ^ 2 := by rw [hcroot, Real.rpow_two]
  let radiusPower := massL2 u / (c ^ 2 * massL2 v)
  have hradiusPower : 0 < radiusPower := div_pos hAu (mul_pos (sq_pos_of_pos hc) hAv)
  let t : ℝ := radiusPower ^ ((params.N : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hradiusPower _
  have htroot : t ^ params.N = radiusPower := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_inv_rpow hradiusPower.le hparams.N_pos_real.ne'
  refine ⟨c, t, hc, ht, ?_, ?_⟩
  · rw [massL2_amplitude, massL2_dilate v ht, htroot]
    dsimp [radiusPower]
    field_simp [hc.ne', hAv.ne']
  · rw [localLq_amplitude params.q (dilate t v) hc.le, localLq_dilate params.q v ht,
      hcq, htroot]
    dsimp [radiusPower, ratio]
    field_simp [hc.ne', hAu.ne', hAv.ne', hBv.ne']
    <;> ring

theorem momentProduct_amplitude_dilate {params : Parameters}
    (hparams : params.IsAdmissible) (v : Profile params.N) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) :
    momentProduct params (amplitude c (dilate t v)) =
      c ^ 4 * t ^ ((params.N : ℝ) + params.alpha) * momentProduct params v := by
  have htp : 0 ≤ t ^ params.N := (pow_pos ht _).le
  have hA := massL2_nonneg v
  have hB := localLq_nonneg params.q v
  unfold momentProduct
  rw [massL2_amplitude, massL2_dilate v ht,
    localLq_amplitude params.q (dilate t v) hc.le, localLq_dilate params.q v ht,
    Real.mul_rpow (sq_nonneg c) (mul_nonneg htp hA), Real.mul_rpow htp hA,
    Real.mul_rpow (Real.rpow_nonneg hc.le _) (mul_nonneg htp hB), Real.mul_rpow htp hB]
  have hcA : (c ^ 2) ^ massExponent params = c ^ (2 * massExponent params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
  have hcB : (c ^ params.q) ^ beta params = c ^ (params.q * beta params) :=
    (Real.rpow_mul hc.le _ _).symm
  have htA : (t ^ params.N) ^ massExponent params =
      t ^ ((params.N : ℝ) * massExponent params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have htB : (t ^ params.N) ^ beta params = t ^ ((params.N : ℝ) * beta params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  rw [hcA, hcB, htA, htB]
  calc
    _ = (c ^ (2 * massExponent params) * c ^ (params.q * beta params)) *
        (t ^ ((params.N : ℝ) * massExponent params) * t ^ ((params.N : ℝ) * beta params)) *
        (massL2 v ^ massExponent params * localLq params.q v ^ beta params) := by ring
    _ = _ := by
      rw [← Real.rpow_add hc, ← Real.rpow_add ht,
        exponents_amplitude hparams]
      have hd : (params.N : ℝ) * massExponent params + (params.N : ℝ) * beta params =
          (params.N : ℝ) + params.alpha := by
        simpa only [mul_add] using exponents_dilation hparams
      rw [hd]
      simp only [Real.rpow_ofNat]

/-- The sharp quotient bound is derived for every nonzero real original
L2/Lq competitor, using the actual matched own-P restoration comparison. -/
theorem ground_sharp_bound_nonzero {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2)
    (hv : AdmissibleFunction params v) (hvnz : NonzeroAE v) :
    interaction params v ≤ sharpConstant params u * momentProduct params v := by
  have hparams := hu.isAdmissible
  have hAu := hu.isPohozaevCompetitor.1
  have hunz := hu.isPohozaevCompetitor.2.1
  obtain ⟨c, t, hc, ht, hA, hB⟩ := exists_matched_profile hparams hAu hunz hv hvnz
  let w := amplitude c (dilate t v)
  have hw : AdmissibleFunction params w := amplitude_admissible (hv.dilate ht) c
  have hwnz : NonzeroAE w := amplitude_nonzero (hvnz.dilate ht) hc.ne'
  have hC : localEnergy params w = localEnergy params u := by
    unfold localEnergy
    change massL2 (amplitude c (dilate t v)) / 2 +
      localLq params.q (amplitude c (dilate t v)) / params.q = _
    rw [hA, hB]
  have hD := hu.interaction_le_of_localEnergy_eq hw hwnz hC
  have hPw : momentProduct params w = momentProduct params u := by
    unfold momentProduct
    change massL2 (amplitude c (dilate t v)) ^ massExponent params *
      localLq params.q (amplitude c (dilate t v)) ^ beta params = _
    rw [hA, hB]
  have hfactor : 0 < c ^ 4 * t ^ ((params.N : ℝ) + params.alpha) :=
    mul_pos (pow_pos hc _) (Real.rpow_pos_of_pos ht _)
  have hPv := momentProduct_pos hv hparams.q_pos hvnz
  have hPu : momentProduct params u =
      c ^ 4 * t ^ ((params.N : ℝ) + params.alpha) * momentProduct params v :=
    hPw.symm.trans (momentProduct_amplitude_dilate hparams v hc ht)
  have hDv : c ^ 4 * t ^ ((params.N : ℝ) + params.alpha) * interaction params v ≤
      interaction params u := by
    change interaction params (amplitude c (dilate t v)) ≤ _ at hD
    rw [interaction_amplitude_quadratic hp (dilate t v) hc.le, interaction_dilate params v ht] at hD
    simpa only [mul_assoc] using hD
  unfold sharpConstant
  rw [hPu]
  have hsimp : interaction params u /
      (c ^ 4 * t ^ ((params.N : ℝ) + params.alpha) * momentProduct params v) *
      momentProduct params v =
      interaction params u / (c ^ 4 * t ^ ((params.N : ℝ) + params.alpha)) := by
    field_simp [hfactor.ne', hPv.ne']
  rw [hsimp]
  exact (le_div_iff₀ hfactor).2 (by simpa only [mul_comm] using hDv)

theorem interaction_eq_zero_of_ae_zero {params : Parameters} {u : Profile params.N}
    (hp : 0 < params.p) (hu : u =ᵐ[lebesgue params.N] 0) : interaction params u = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hu] with x hx
  change u x = 0 at hx
  simp [absPow, hx, Real.zero_rpow hp.ne']

/-- The zero a.e. competitor is included in the universal real-domain bound. -/
theorem ground_sharp_bound {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) (hq : 4 ≤ params.q)
    (hv : AdmissibleFunction params v) :
    interaction params v ≤ sharpConstant params u * momentProduct params v := by
  by_cases hvnz : NonzeroAE v
  · exact ground_sharp_bound_nonzero hu hp hv hvnz
  · have hz : v =ᵐ[lebesgue params.N] 0 := not_not.mp hvnz
    have hAz := hv.massL2_eq_zero_iff.mpr hz
    rw [interaction_eq_zero_of_ae_zero hu.isAdmissible.p_pos hz]
    unfold momentProduct
    rw [hAz, Real.zero_rpow (massExponent_pos hu.isAdmissible hq).ne']
    simp

end TfcTf000.P2Mass
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroQuotient
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual arbitrary-p alpha-zero quotient and endpoint gauge

F040, shape-proof Section 1. The original parameters and full real own-P
ground definition are retained. The general amplitude/moment-matching APIs
in P2MassScaling are reused; its quadratic quotient theorem is not used.
This file supplies the missing c^(2p) covariance, the source exponents, the
every-ground quotient comparison, and the literal two-moment endpoint gauge.
No normalized profile is asserted to solve the original equation.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.AlphaZero

/-- Original A exponent, without a quadratic restriction. -/
def massExponent (params : Parameters) : ℝ :=
  (params.q * ((params.N : ℝ) + params.alpha) - 2 * (params.N : ℝ) * params.p) /
    ((params.N : ℝ) * (params.q - 2))

/-- Original B exponent, without a quadratic restriction. -/
def localExponent (params : Parameters) : ℝ :=
  2 * ((params.N : ℝ) * (params.p - 1) - params.alpha) /
    ((params.N : ℝ) * (params.q - 2))

def momentProduct (params : Parameters) (u : Profile params.N) : ℝ :=
  massL2 u ^ massExponent params * localLq params.q u ^ localExponent params

def quotient (params : Parameters) (u : Profile params.N) : ℝ :=
  interaction params u / momentProduct params u

theorem massExponent_pos {params : Parameters} (hparams : params.IsAdmissible) :
    0 < massExponent params := by
  have hnum := (div_lt_iff₀ hparams.N_add_alpha_pos).1 hparams.2.2.2.2
  unfold massExponent
  apply div_pos _ (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))
  nlinarith

theorem localExponent_pos {params : Parameters} (hparams : params.IsAdmissible) :
    0 < localExponent params := by
  have hnum := (div_lt_iff₀ hparams.N_pos_real).1 hparams.2.2.2.1
  unfold localExponent
  apply div_pos _ (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))
  nlinarith

theorem exponents_amplitude {params : Parameters} (hparams : params.IsAdmissible) :
    2 * massExponent params + params.q * localExponent params = 2 * params.p := by
  unfold massExponent localExponent
  field_simp [hparams.N_pos_real.ne', (sub_pos.mpr hparams.q_gt_two).ne'] <;> ring

theorem exponents_dilation {params : Parameters} (hparams : params.IsAdmissible) :
    (params.N : ℝ) * (massExponent params + localExponent params) =
      (params.N : ℝ) + params.alpha := by
  unfold massExponent localExponent
  field_simp [hparams.N_pos_real.ne', (sub_pos.mpr hparams.q_gt_two).ne'] <;> ring

/-- Actual original Gamma-Riesz interaction covariance for arbitrary p. -/
theorem interaction_amplitude (params : Parameters) (u : Profile params.N)
    {c : ℝ} (hc : 0 < c) :
    interaction params (P2Mass.amplitude c u) = c ^ (2 * params.p) * interaction params u := by
  unfold interaction
  calc
    (∫ x, potential params (P2Mass.amplitude c u) x *
        absPow params.p (P2Mass.amplitude c u) x ∂lebesgue params.N) =
      ∫ x, c ^ (2 * params.p) *
        (potential params u x * absPow params.p u x) ∂lebesgue params.N := by
      congr 1
      funext x
      rw [P2Mass.potential_amplitude params u hc.le,
        P2Mass.absPow_amplitude params.p u hc.le]
      have hpow : c ^ (2 * params.p) = c ^ params.p * c ^ params.p := by
        convert Real.rpow_add hc params.p params.p using 1 <;> ring
      rw [hpow]
      ring
    _ = _ := integral_const_mul _ _

theorem momentProduct_pos {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q) (hnz : NonzeroAE u) :
    0 < momentProduct params u :=
  mul_pos (Real.rpow_pos_of_pos (hu.massL2_pos hnz) _)
    (Real.rpow_pos_of_pos (P2Mass.localLq_pos hu hq hnz) _)

/-- Both homogeneities are the source identities for the actual real profile. -/
theorem momentProduct_amplitude_dilate {params : Parameters}
    (hparams : params.IsAdmissible) (v : Profile params.N) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) :
    momentProduct params (P2Mass.amplitude c (dilate t v)) =
      c ^ (2 * params.p) * t ^ ((params.N : ℝ) + params.alpha) *
        momentProduct params v := by
  have htp : 0 ≤ t ^ params.N := (pow_pos ht _).le
  have hA := massL2_nonneg v
  have hB := localLq_nonneg params.q v
  unfold momentProduct
  rw [P2Mass.massL2_amplitude, massL2_dilate v ht,
    P2Mass.localLq_amplitude params.q (dilate t v) hc.le, localLq_dilate params.q v ht,
    Real.mul_rpow (sq_nonneg c) (mul_nonneg htp hA), Real.mul_rpow htp hA,
    Real.mul_rpow (Real.rpow_nonneg hc.le _) (mul_nonneg htp hB), Real.mul_rpow htp hB]
  have hcA : (c ^ 2) ^ massExponent params = c ^ (2 * massExponent params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
  have hcB : (c ^ params.q) ^ localExponent params = c ^ (params.q * localExponent params) :=
    (Real.rpow_mul hc.le _ _).symm
  have htA : (t ^ params.N) ^ massExponent params =
      t ^ ((params.N : ℝ) * massExponent params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have htB : (t ^ params.N) ^ localExponent params =
      t ^ ((params.N : ℝ) * localExponent params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  rw [hcA, hcB, htA, htB]
  calc
    _ = (c ^ (2 * massExponent params) * c ^ (params.q * localExponent params)) *
        (t ^ ((params.N : ℝ) * massExponent params) *
          t ^ ((params.N : ℝ) * localExponent params)) *
        (massL2 v ^ massExponent params * localLq params.q v ^ localExponent params) := by ring
    _ = _ := by
      rw [← Real.rpow_add hc, ← Real.rpow_add ht, exponents_amplitude hparams]
      have hd : (params.N : ℝ) * massExponent params +
          (params.N : ℝ) * localExponent params = (params.N : ℝ) + params.alpha := by
        simpa only [mul_add] using exponents_dilation hparams
      rw [hd]

/-- The full real competitor class, not just nonnegative profiles, is tested. -/
theorem ground_quotient_bound_nonzero {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : AdmissibleFunction params v) (hvnz : NonzeroAE v) :
    interaction params v ≤ quotient params u * momentProduct params v := by
  have hparams := hu.isAdmissible
  have hAu := hu.isPohozaevCompetitor.1
  have hunz := hu.isPohozaevCompetitor.2.1
  obtain ⟨c, t, hc, ht, hA, hB⟩ := P2Mass.exists_matched_profile hparams hAu hunz hv hvnz
  let w := P2Mass.amplitude c (dilate t v)
  have hw : AdmissibleFunction params w := P2Mass.amplitude_admissible (hv.dilate ht) c
  have hwnz : NonzeroAE w := P2Mass.amplitude_nonzero (hvnz.dilate ht) hc.ne'
  have hC : localEnergy params w = localEnergy params u := by
    unfold localEnergy
    change massL2 (P2Mass.amplitude c (dilate t v)) / 2 +
      localLq params.q (P2Mass.amplitude c (dilate t v)) / params.q = _
    rw [hA, hB]
  have hD := hu.interaction_le_of_localEnergy_eq hw hwnz hC
  have hPw : momentProduct params w = momentProduct params u := by
    unfold momentProduct
    change massL2 (P2Mass.amplitude c (dilate t v)) ^ massExponent params *
      localLq params.q (P2Mass.amplitude c (dilate t v)) ^ localExponent params = _
    rw [hA, hB]
  let factor := c ^ (2 * params.p) * t ^ ((params.N : ℝ) + params.alpha)
  have hfactor : 0 < factor :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos ht _)
  have hPv := momentProduct_pos hv hparams.q_pos hvnz
  have hPu : momentProduct params u = factor * momentProduct params v :=
    hPw.symm.trans (momentProduct_amplitude_dilate hparams v hc ht)
  have hDv : factor * interaction params v ≤ interaction params u := by
    change interaction params (P2Mass.amplitude c (dilate t v)) ≤ _ at hD
    rw [interaction_amplitude params (dilate t v) hc, interaction_dilate params v ht] at hD
    simpa only [factor, mul_assoc] using hD
  unfold quotient
  rw [hPu]
  have hsimp : interaction params u / (factor * momentProduct params v) *
      momentProduct params v = interaction params u / factor := by
    field_simp [hfactor.ne', hPv.ne']
  rw [hsimp]
  exact (le_div_iff₀ hfactor).2 (by simpa only [mul_comm] using hDv)

theorem ground_quotient_bound {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : AdmissibleFunction params v) :
    interaction params v ≤ quotient params u * momentProduct params v := by
  by_cases hvnz : NonzeroAE v
  · exact ground_quotient_bound_nonzero hu hv hvnz
  · have hz : v =ᵐ[lebesgue params.N] 0 := not_not.mp hvnz
    rw [P2Mass.interaction_eq_zero_of_ae_zero hu.isAdmissible.p_pos hz]
    unfold momentProduct
    rw [hv.massL2_eq_zero_iff.mpr hz, Real.zero_rpow (massExponent_pos hu.isAdmissible).ne']
    simp

theorem quotient_amplitude_dilate {params : Parameters}
    (hparams : params.IsAdmissible) {v : Profile params.N}
    (hv : AdmissibleFunction params v) (hvnz : NonzeroAE v) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) :
    quotient params (P2Mass.amplitude c (dilate t v)) = quotient params v := by
  have hPv := momentProduct_pos hv hparams.q_pos hvnz
  have hf : 0 < c ^ (2 * params.p) * t ^ ((params.N : ℝ) + params.alpha) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos ht _)
  unfold quotient
  rw [interaction_amplitude params (dilate t v) hc, interaction_dilate params v ht,
    momentProduct_amplitude_dilate hparams v hc ht]
  field_simp [hf.ne', hPv.ne'] <;> ring

/-- Source amplitude c=(A/B)^(1/(q-2)); this is only an endpoint gauge. -/
def normalizingAmplitude (params : Parameters) (u : Profile params.N) : ℝ :=
  (massL2 u / localLq params.q u) ^ (params.q - 2)⁻¹

/-- Source ell, with ell^N=c^2*A. -/
def normalizingRadius (params : Parameters) (u : Profile params.N) : ℝ :=
  (normalizingAmplitude params u ^ 2 * massL2 u) ^ ((params.N : ℝ)⁻¹)

def normalizedProfile (params : Parameters) (u : Profile params.N) : Profile params.N :=
  P2Mass.amplitude (normalizingAmplitude params u) (dilate (normalizingRadius params u)⁻¹ u)

theorem normalizingAmplitude_pos {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    0 < normalizingAmplitude params u :=
  Real.rpow_pos_of_pos (div_pos (hu.massL2_pos hnz) (P2Mass.localLq_pos hu hparams.q_pos hnz)) _

theorem normalizingAmplitude_root {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    normalizingAmplitude params u ^ (params.q - 2) = massL2 u / localLq params.q u :=
  Real.rpow_inv_rpow
    (div_pos (hu.massL2_pos hnz) (P2Mass.localLq_pos hu hparams.q_pos hnz)).le
    (sub_pos.mpr hparams.q_gt_two).ne'

theorem normalizingRadius_pos {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    0 < normalizingRadius params u :=
  Real.rpow_pos_of_pos
    (mul_pos (sq_pos_of_pos (normalizingAmplitude_pos hparams hu hnz)) (hu.massL2_pos hnz)) _

theorem normalizingRadius_root {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    normalizingRadius params u ^ params.N = normalizingAmplitude params u ^ 2 * massL2 u := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_inv_rpow
    (mul_pos (sq_pos_of_pos (normalizingAmplitude_pos hparams hu hnz)) (hu.massL2_pos hnz)).le
    hparams.N_pos_real.ne'

/-- Literal pointwise source gauge w(x)=c*u(ell*x). -/
theorem normalizedProfile_apply (params : Parameters) (u : Profile params.N)
    (x : Space params.N) :
    normalizedProfile params u x = normalizingAmplitude params u *
      u (normalizingRadius params u • x) := by
  simp only [normalizedProfile, P2Mass.amplitude, dilate, inv_inv]

theorem normalizedProfile_admissible {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    AdmissibleFunction params (normalizedProfile params u) :=
  P2Mass.amplitude_admissible (hu.dilate (inv_pos.mpr (normalizingRadius_pos hparams hu hnz))) _

theorem normalizedProfile_nonzero {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    NonzeroAE (normalizedProfile params u) :=
  P2Mass.amplitude_nonzero (hnz.dilate (inv_pos.mpr (normalizingRadius_pos hparams hu hnz)))
    (normalizingAmplitude_pos hparams hu hnz).ne'

theorem normalizedProfile_massL2 {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    massL2 (normalizedProfile params u) = 1 := by
  have hc := normalizingAmplitude_pos hparams hu hnz
  have hell := normalizingRadius_pos hparams hu hnz
  have hA := hu.massL2_pos hnz
  unfold normalizedProfile
  rw [P2Mass.massL2_amplitude, massL2_dilate u (inv_pos.mpr hell), inv_pow,
    normalizingRadius_root hparams hu hnz]
  field_simp [hc.ne', hA.ne']

theorem normalizedProfile_localLq {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    localLq params.q (normalizedProfile params u) = 1 := by
  have hc := normalizingAmplitude_pos hparams hu hnz
  have hell := normalizingRadius_pos hparams hu hnz
  have hA := hu.massL2_pos hnz
  have hB := P2Mass.localLq_pos hu hparams.q_pos hnz
  have hcq : normalizingAmplitude params u ^ params.q =
      massL2 u / localLq params.q u * normalizingAmplitude params u ^ 2 := by
    calc
      _ = normalizingAmplitude params u ^ ((params.q - 2) + 2) := by congr 1; ring
      _ = normalizingAmplitude params u ^ (params.q - 2) *
          normalizingAmplitude params u ^ (2 : ℝ) := Real.rpow_add hc _ _
      _ = _ := by rw [normalizingAmplitude_root hparams hu hnz, Real.rpow_two]
  unfold normalizedProfile
  rw [P2Mass.localLq_amplitude params.q _ hc.le,
    localLq_dilate params.q u (inv_pos.mpr hell), inv_pow,
    normalizingRadius_root hparams hu hnz, hcq]
  field_simp [hc.ne', hA.ne', hB.ne'] <;> ring

theorem normalizedProfile_momentProduct {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    momentProduct params (normalizedProfile params u) = 1 := by
  unfold momentProduct
  rw [normalizedProfile_massL2 hparams hu hnz, normalizedProfile_localLq hparams hu hnz]
  simp only [Real.one_rpow, one_mul]

/-- The normalized interaction is the actual original maximizing quotient. -/
theorem normalizedProfile_interaction_eq_quotient {params : Parameters}
    (hparams : params.IsAdmissible) {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    interaction params (normalizedProfile params u) = quotient params u := by
  have hQ : quotient params (normalizedProfile params u) = quotient params u :=
    quotient_amplitude_dilate hparams hu hnz (normalizingAmplitude_pos hparams hu hnz)
      (inv_pos.mpr (normalizingRadius_pos hparams hu hnz))
  simpa only [quotient, normalizedProfile_momentProduct hparams hu hnz, div_one] using hQ

/-- Every original ground supplies the comparison needed by BOTH alpha-zero
branches. The trial is any real admissible profile with the two unit moments. -/
theorem ground_normalized_interaction_ge {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : AdmissibleFunction params v)
    (hA : massL2 v = 1) (hB : localLq params.q v = 1) :
    interaction params v ≤ interaction params (normalizedProfile params u) := by
  have hbound := ground_quotient_bound hu hv
  have hPu : AdmissibleFunction params u := hu.isPohozaevCompetitor.1
  have hunz : NonzeroAE u := hu.isPohozaevCompetitor.2.1
  rw [normalizedProfile_interaction_eq_quotient hu.isAdmissible hPu hunz]
  have hPv : momentProduct params v = 1 := by
    simp only [momentProduct, hA, hB, Real.one_rpow, one_mul]
  simpa only [hPv, mul_one] using hbound

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroBall
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The legal volume-one centered ball and its actual correlation

F040, source Sections 1, 2 and 3.3. The radius is defined from the canonical
Euclidean Lebesgue volume, and its volume and both trial moments are proved.
Every original ground is compared against this actual real admissible trial
through the paid original quotient theorem. Correlation continuity at zero
is proved by dominated convergence for the literal ball indicator; no
approximate-identity or ball-selection hypothesis is inserted.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

def unitVolume (N : ℕ) : ℝ := (lebesgue N).real (Metric.ball (0 : Space N) 1)

def unitRadius (N : ℕ) : ℝ := (1 / unitVolume N) ^ ((N : ℝ)⁻¹)

def volumeOneBall (N : ℕ) : Set (Space N) := Metric.ball 0 (unitRadius N)

def ballTrial (N : ℕ) : Profile N := TfcTf000.ballIndicator N (unitRadius N)

theorem unitVolume_pos (N : ℕ) : 0 < unitVolume N :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem unitRadius_pos (N : ℕ) : 0 < unitRadius N :=
  Real.rpow_pos_of_pos (div_pos zero_lt_one (unitVolume_pos N)) _

theorem unitRadius_root {N : ℕ} (hN : 1 ≤ N) : unitRadius N ^ N = 1 / unitVolume N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  rw [← Real.rpow_natCast]
  exact Real.rpow_inv_rpow (div_pos zero_lt_one (unitVolume_pos N)).le hn.ne'

theorem volumeOneBall_real {N : ℕ} (hN : 1 ≤ N) : (lebesgue N).real (volumeOneBall N) = 1 := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) (unitRadius_pos N)
  have hreal : (lebesgue N).real (volumeOneBall N) = unitRadius N ^ N * unitVolume N := by
    simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (unitRadius_pos N).le _),
      volumeOneBall, unitVolume] using congrArg ENNReal.toReal h
  rw [hreal, unitRadius_root hN]
  field_simp [(unitVolume_pos N).ne']

theorem ballTrial_bounds (N : ℕ) (x : Space N) : 0 ≤ ballTrial N x ∧ ballTrial N x ≤ 1 := by
  by_cases hx : x ∈ volumeOneBall N
  · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
    simp only [indicator_of_mem hx, zero_le_one, le_refl, and_self]
  · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
    simp only [indicator_of_notMem hx, le_refl, zero_le_one, and_self]

theorem ballTrial_measurable (N : ℕ) : Measurable (ballTrial N) :=
  measurable_const.indicator measurableSet_ball

theorem ballTrial_memLp (N : ℕ) (r : ℝ≥0∞) : MemLp (ballTrial N) r (lebesgue N) :=
  TfcTf000.ballIndicator_memLp N r (unitRadius N)

theorem ballTrial_integrable (N : ℕ) : Integrable (ballTrial N) (lebesgue N) :=
  memLp_one_iff_integrable.mp (ballTrial_memLp N 1)

theorem ballTrial_absPow {N : ℕ} {r : ℝ} (hr : 0 < r) : absPow r (ballTrial N) = ballTrial N := by
  funext x
  by_cases hx : x ∈ volumeOneBall N
  · have hxb : x ∈ Metric.ball (0 : Space N) (unitRadius N) := hx
    simp only [ballTrial, TfcTf000.ballIndicator, indicator_of_mem hxb, absPow, abs_one, Real.one_rpow]
  · have hxb : x ∉ Metric.ball (0 : Space N) (unitRadius N) := hx
    simp only [ballTrial, TfcTf000.ballIndicator, indicator_of_notMem hxb, absPow, abs_zero, Real.zero_rpow hr.ne']

theorem ballTrial_localLq {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    localLq r (ballTrial N) = 1 := by
  unfold localLq
  rw [ballTrial_absPow hr]
  change (∫ x, (volumeOneBall N).indicator (fun _ => (1 : ℝ)) x ∂lebesgue N) = 1
  rw [integral_indicator_const (1 : ℝ)
    (show MeasurableSet (volumeOneBall N) from measurableSet_ball),
    smul_eq_mul, mul_one, volumeOneBall_real hN]

theorem ballTrial_massL2 {N : ℕ} (hN : 1 ≤ N) : massL2 (ballTrial N) = 1 := by
  simpa only [localLq, absPow, Real.rpow_two, massL2] using
    ballTrial_localLq hN (by norm_num : (0 : ℝ) < 2)

theorem ballTrial_admissible (params : Parameters) : AdmissibleFunction params (ballTrial params.N) :=
  ⟨ballTrial_memLp _ _, ballTrial_memLp _ _⟩

theorem ballTrial_nonzero {N : ℕ} (hN : 1 ≤ N) : NonzeroAE (ballTrial N) := by
  intro hz
  have h := massL2_congr_ae hz
  rw [ballTrial_massL2 hN] at h
  have hzero : massL2 (0 : Profile N) = 0 := by simp [massL2]
  exact one_ne_zero (h.trans hzero)

/-- The source's lower trial comparison is a genuine consequence of every
original full-real own-P ground, not a supplied normalized maximum. -/
theorem ground_normalized_ball_comparison {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    interaction params (ballTrial params.N) ≤ interaction params (normalizedProfile params u) :=
  ground_normalized_interaction_ge hu (ballTrial_admissible params)
    (ballTrial_massL2 hu.isAdmissible.1) (ballTrial_localLq hu.isAdmissible.1 hu.isAdmissible.q_pos)

/-- Literal ball correlation tends to its unit moment by actual DCT.
No sphere-boundary convention or discontinuous a.e. limit is assumed. -/
theorem ballTrial_correlation_tendsto_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (correlation (ballTrial N)) (𝓝 (0 : Space N)) (𝓝 (1 : ℝ)) := by
  have hmeas : ∀ z : Space N, AEStronglyMeasurable
      (fun x => ballTrial N x * ballTrial N (x - z)) (lebesgue N) := fun z =>
    ((ballTrial_measurable N).mul
      ((ballTrial_measurable N).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  have hdom : ∀ z : Space N, ∀ x : Space N,
      ‖ballTrial N x * ballTrial N (x - z)‖ ≤ ballTrial N x := by
    intro z x
    have hx := ballTrial_bounds N x
    have hxz := ballTrial_bounds N (x - z)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 hxz.1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hxz.2 hx.1
  have hlim : ∀ᵐ x ∂lebesgue N, Tendsto
      (fun z : Space N => ballTrial N x * ballTrial N (x - z))
      (𝓝 0) (𝓝 (ballTrial N x * ballTrial N x)) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ volumeOneBall N
    · have hcont : Continuous (fun z : Space N => x - z) := continuous_const.sub continuous_id
      have hx0 : x - (0 : Space N) ∈ volumeOneBall N := by simpa only [sub_zero] using hx
      have hevent : ∀ᶠ z : Space N in 𝓝 0, x - z ∈ volumeOneBall N :=
        hcont.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hx0)
      apply tendsto_const_nhds.congr'
      filter_upwards [hevent] with z hz
      simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx hz ⊢
      simp only [indicator_of_mem hx, indicator_of_mem hz]
    · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
      simp only [indicator_of_notMem hx, zero_mul]
      exact tendsto_const_nhds
  have h := tendsto_integral_filter_of_dominated_convergence (ballTrial N)
    (Eventually.of_forall hmeas) (Eventually.of_forall fun z => Eventually.of_forall (hdom z))
    (ballTrial_integrable N) hlim
  have htarget : (∫ x, ballTrial N x * ballTrial N x ∂lebesgue N) = 1 := by
    have hzero := correlation_zero (ballTrial N)
    simpa only [correlation, sub_zero, ballTrial_massL2 hN] using hzero
  have h' : Tendsto (fun z : Space N => ∫ x, ballTrial N x * ballTrial N (x - z) ∂lebesgue N)
      (𝓝 0) (𝓝 (1 : ℝ)) := by simpa only [htarget] using h
  exact h'.congr' (Eventually.of_forall fun z => rfl)

/-- Genuine compact correlation support from the actual two ball factors. -/
theorem ballTrial_correlation_eq_zero_of_norm_ge {N : ℕ} {z : Space N}
    (hz : 2 * unitRadius N ≤ ‖z‖) : correlation (ballTrial N) z = 0 := by
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro x
  change ballTrial N x * ballTrial N (x - z) = 0
  by_cases hx : x ∈ volumeOneBall N
  · have hxz : x - z ∉ volumeOneBall N := by
      intro hxz
      have hxn : ‖x‖ < unitRadius N := by simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right] using hx
      have hxzn : ‖x - z‖ < unitRadius N := by
        simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right] using hxz
      have hsum : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by simpa only [sub_sub_cancel] using norm_sub_le x (x - z)
      linarith
    simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hxz ⊢
    simp only [indicator_of_notMem hxz, mul_zero]
  · simp only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] at hx ⊢
    simp only [indicator_of_notMem hx, zero_mul]

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroMoments
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Whole-space normalized moments and the actual scalar deficit

F040, source Sections 2 and 4. These estimates apply on the actual infinite
Euclidean measure, with integrability from the original L2/Lq domain. The
root-approved near/far adaptation uses the fixed interior exponent 2p.
The genuine normalization consumer supplies both unit moments from every
original ground; they are not additional state assumptions.

At q=2p the density |w|^p has unit m=2/p and L2 moments. For p>=2 its
L1 estimate uses interpolation of the original ROOT moments, not a
quasi-Banach Young inequality or an assumed compact support.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.AlphaZero

def interpolationWeight (q s : ℝ) : ℝ := (q - s) / (q - 2)

def scalarDeficit (q s v : ℝ) : ℝ :=
  interpolationWeight q s * v ^ 2 + (1 - interpolationWeight q s) * v ^ q - v ^ s

theorem interpolationWeight_nonneg {q s : ℝ} (hq : 2 < q) (hsq : s ≤ q) :
    0 ≤ interpolationWeight q s :=
  div_nonneg (sub_nonneg.mpr hsq) (sub_pos.mpr hq).le

theorem interpolationWeight_le_one {q s : ℝ} (hq : 2 < q) (hs : 2 ≤ s) :
    interpolationWeight q s ≤ 1 := by
  unfold interpolationWeight
  rw [div_le_one (sub_pos.mpr hq)]
  linarith

theorem interpolationWeight_balance {q s : ℝ} (hq : 2 < q) :
    2 * interpolationWeight q s + q * (1 - interpolationWeight q s) = s := by
  unfold interpolationWeight
  field_simp [(sub_pos.mpr hq).ne'] <;> ring

theorem power_interpolation_bound {q s v : ℝ} (hq : 2 < q) (hs : 2 ≤ s)
    (hsq : s ≤ q) (hv : 0 ≤ v) :
    v ^ s ≤ interpolationWeight q s * v ^ 2 +
      (1 - interpolationWeight q s) * v ^ q := by
  have ht := interpolationWeight_nonneg hq hsq
  have htc : 0 ≤ 1 - interpolationWeight q s :=
    sub_nonneg.mpr (interpolationWeight_le_one hq hs)
  have hgm := Real.geom_mean_le_arith_mean2_weighted ht htc
    (sq_nonneg v) (Real.rpow_nonneg hv q) (by ring :
      interpolationWeight q s + (1 - interpolationWeight q s) = 1)
  have hfactor : (v ^ 2) ^ interpolationWeight q s *
      (v ^ q) ^ (1 - interpolationWeight q s) = v ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv, ← Real.rpow_mul hv]
    rw [← Real.rpow_add_of_nonneg hv (mul_nonneg (by norm_num) ht)
      (mul_nonneg (le_trans (by norm_num) hq.le) htc)]
    norm_num only [Nat.cast_ofNat]
    rw [interpolationWeight_balance hq]
  rw [hfactor] at hgm
  exact hgm

theorem scalarDeficit_nonneg {q s v : ℝ} (hq : 2 < q) (hs : 2 ≤ s)
    (hsq : s ≤ q) (hv : 0 ≤ v) : 0 ≤ scalarDeficit q s v :=
  sub_nonneg.mpr (power_interpolation_bound hq hs hsq hv)

theorem power_moment_interpolation {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) :
    localLq s u ≤ interpolationWeight params.q s * massL2 u +
      (1 - interpolationWeight params.q s) * localLq params.q u := by
  have hi := hu.absPow_integrable_between hp hs hsq
  have hqint : Integrable (fun x => |u x| ^ params.q) (lebesgue params.N) :=
    (hu.localLq_integrable hp.q_pos).congr (Filter.Eventually.of_forall fun x => rfl)
  have hmajorant : Integrable (fun x => interpolationWeight params.q s * |u x| ^ 2 +
      (1 - interpolationWeight params.q s) * |u x| ^ params.q) (lebesgue params.N) :=
    ((hu.massL2_integrable.const_mul (interpolationWeight params.q s)).add
      (hqint.const_mul (1 - interpolationWeight params.q s))).congr
        (Filter.Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hi hmajorant (Filter.Eventually.of_forall fun x =>
    power_interpolation_bound hp.q_gt_two hs hsq (abs_nonneg (u x)))
  rw [integral_add (hu.massL2_integrable.const_mul (interpolationWeight params.q s))
    (hqint.const_mul (1 - interpolationWeight params.q s)),
    integral_const_mul, integral_const_mul] at hle
  simpa only [localLq, massL2, absPow] using hle

theorem normalized_power_moment_le_one {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    localLq s u ≤ 1 := by
  have h := power_moment_interpolation hp hu hs hsq
  rw [hA, hB] at h
  linarith

theorem scalarDeficit_integrable {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) :
    Integrable (fun x => scalarDeficit params.q s |u x|) (lebesgue params.N) :=
  ((hu.massL2_integrable.const_mul (interpolationWeight params.q s)).add
    ((hu.localLq_integrable hp.q_pos).const_mul (1 - interpolationWeight params.q s))).sub
      (hu.absPow_integrable_between hp hs hsq)

/-- The source deficit is an actual integral, not an assumed error budget. -/
theorem scalarDeficit_integral {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    (∫ x, scalarDeficit params.q s |u x| ∂lebesgue params.N) = 1 - localLq s u := by
  have hqint : Integrable (fun x => |u x| ^ params.q) (lebesgue params.N) :=
    (hu.localLq_integrable hp.q_pos).congr (Filter.Eventually.of_forall fun x => rfl)
  have hsint : Integrable (fun x => |u x| ^ s) (lebesgue params.N) :=
    (hu.absPow_integrable_between hp hs hsq).congr
      (Filter.Eventually.of_forall fun x => rfl)
  have hmajorant : Integrable (fun x => interpolationWeight params.q s * |u x| ^ 2 +
      (1 - interpolationWeight params.q s) * |u x| ^ params.q) (lebesgue params.N) :=
    ((hu.massL2_integrable.const_mul (interpolationWeight params.q s)).add
      (hqint.const_mul (1 - interpolationWeight params.q s))).congr
        (Filter.Eventually.of_forall fun x => rfl)
  unfold scalarDeficit
  rw [integral_sub hmajorant hsint,
    integral_add (hu.massL2_integrable.const_mul (interpolationWeight params.q s))
      (hqint.const_mul (1 - interpolationWeight params.q s)),
    integral_const_mul, integral_const_mul]
  change interpolationWeight params.q s * massL2 u +
    (1 - interpolationWeight params.q s) * localLq params.q u - localLq s u = _
  rw [hA, hB]
  ring

theorem density_massL2 {N : ℕ} (p : ℝ) (u : Profile N) :
    massL2 (absPow p u) = localLq (2 * p) u := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [massL2, localLq, absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)]
    rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (u x))]
    congr 1
    ring

/-- Valid even when m=2/p<1; no norm-space structure at m is required. -/
theorem density_m_moment {N : ℕ} {p : ℝ} (hp : 0 < p) (u : Profile N) :
    localLq (2 / p) (absPow p u) = massL2 u := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [localLq, absPow, massL2,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)]
    rw [← Real.rpow_mul (abs_nonneg (u x))]
    have hprod : p * (2 / p) = 2 := by field_simp [hp.ne']
    rw [hprod, Real.rpow_two]

theorem density_memLp_two {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hq : 2 * params.p ≤ params.q) :
    MemLp (absPow params.p u) 2 (lebesgue params.N) := by
  have hlo : 2 ≤ params.p * 2 := by linarith [hp.p_gt_one]
  have hhi : params.p * 2 ≤ params.q := by linarith
  simpa using hu.density_memLp hp (by norm_num : (0 : ℝ) < 2) hlo hhi

theorem normalized_density_massL2_le_one {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    massL2 (absPow params.p u) ≤ 1 := by
  rw [density_massL2]
  exact normalized_power_moment_le_one hp hu (by linarith [hp.p_gt_one]) hq hA hB

/-- The source's critical m<=1 far-tail input follows from the actual root
moments. It does not use Young below exponent one. -/
theorem normalized_density_L1_of_two_le_p {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hplo : 2 ≤ params.p)
    (hq : 2 * params.p ≤ params.q) (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    Integrable (absPow params.p u) (lebesgue params.N) ∧
      (∫ x, |absPow params.p u x| ∂lebesgue params.N) ≤ 2 := by
  have hpq : params.p ≤ params.q := by linarith [hp.p_pos]
  have hi := hu.absPow_integrable_between hp hplo hpq
  have hlim := normalized_power_moment_le_one hp hu hplo hpq hA hB
  refine ⟨hi, ?_⟩
  have heq : (∫ x, |absPow params.p u x| ∂lebesgue params.N) = localLq params.p u := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) params.p)
  rw [heq]
  linarith

/-- A paid all-original-ground consumer of both strict and critical inputs. -/
theorem ground_normalized_density_data {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : 2 * params.p ≤ params.q) :
    MemLp (absPow params.p (normalizedProfile params u)) 2 (lebesgue params.N) ∧
      localLq (2 / params.p) (absPow params.p (normalizedProfile params u)) = 1 ∧
      massL2 (absPow params.p (normalizedProfile params u)) ≤ 1 := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hw := normalizedProfile_admissible hp had hnz
  have hA := normalizedProfile_massL2 hp had hnz
  have hB := normalizedProfile_localLq hp had hnz
  refine ⟨density_memLp_two hp hw hq, ?_, normalized_density_massL2_le_one hp hw hq hA hB⟩
  rw [density_m_moment hp.p_pos, hA]

/-- The critical density has two UNIT moments, for every original state and
every p>1 permitted by the original parameters, including p>2 (m<1). -/
theorem ground_critical_density_moments {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : params.q = 2 * params.p) :
    localLq (2 / params.p) (absPow params.p (normalizedProfile params u)) = 1 ∧
      massL2 (absPow params.p (normalizedProfile params u)) = 1 := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  constructor
  · rw [density_m_moment hp.p_pos, normalizedProfile_massL2 hp had hnz]
  · rw [density_massL2, ← hq, normalizedProfile_localLq hp had hnz]

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroKernelConstants
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Original alpha-zero Gamma coefficients

F040, source shape-proof Sections 2 and 3.2. The Gamma recurrence removes
the actual alpha=0 pole in the original Riesz coefficient. The continuous
extension has value one and its genuine derivative supplies the c1 in the
critical real-space expansion. No HLS inequality or optimal-constant limit
is inferred from these scalar calculations alone.

All N>=1 are included. No source limit, compactness, energy limsup or trial
improvement is supplied as an assumption. Root owns actual checks.
-/

noncomputable section
open Filter
open scoped Topology

namespace TfcTf000.AlphaZero

/-- The source's explicit omega coefficient. Its geometric polar-integral
identification is separate from the scalar Gamma calculations here. -/
def sphereCoefficient (N : ℕ) : ℝ :=
  2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)

/-- Genuine smooth extension of c_alpha*omega/alpha across alpha=0. -/
def kernelMassFactor (N : ℕ) (alpha : ℝ) : ℝ :=
  Real.Gamma (((N : ℝ) - alpha) / 2) /
    (Real.Gamma ((N : ℝ) / 2) * (2 : ℝ) ^ alpha * Real.Gamma (1 + alpha / 2))

/-- c1 is the actual derivative of the displayed smooth extension. -/
def firstCoefficient (N : ℕ) : ℝ := deriv (kernelMassFactor N) 0

private theorem realDimension_pos {N : ℕ} (hN : 1 ≤ N) : 0 < (N : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN

private theorem gamma_differentiableAt_pos {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ Real.Gamma s := by
  apply Real.differentiableAt_Gamma
  intro n
  exact ne_of_gt ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hs)

theorem sphereCoefficient_pos {N : ℕ} (hN : 1 ≤ N) : 0 < sphereCoefficient N := by
  unfold sphereCoefficient
  exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (half_pos (realDimension_pos hN)))

theorem kernelMassFactor_zero {N : ℕ} (hN : 1 ≤ N) : kernelMassFactor N 0 = 1 := by
  have hg := (Real.Gamma_pos_of_pos (half_pos (realDimension_pos hN))).ne'
  simp [kernelMassFactor, Real.Gamma_one, hg]

/-- Exact original Riesz binding at every positive alpha, not a new prefactor. -/
theorem kernelMassFactor_eq_rieszConstant {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) :
    kernelMassFactor N alpha = rieszConstant N alpha * sphereCoefficient N / alpha := by
  have hGhalf := (Real.Gamma_pos_of_pos (half_pos (realDimension_pos hN))).ne'
  have hGa := (Real.Gamma_pos_of_pos (half_pos ha)).ne'
  have hpi := (Real.rpow_pos_of_pos Real.pi_pos ((N : ℝ) / 2)).ne'
  have htwo := (Real.rpow_pos_of_pos two_pos alpha).ne'
  have hrec : Real.Gamma (1 + alpha / 2) = (alpha / 2) * Real.Gamma (alpha / 2) := by
    rw [add_comm]
    exact Real.Gamma_add_one (half_pos ha).ne'
  unfold kernelMassFactor rieszConstant sphereCoefficient
  rw [hrec]
  field_simp [hGhalf, hGa, hpi, htwo, ha.ne'] <;> ring

theorem rieszConstant_div_alpha_eq {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) :
    rieszConstant N alpha / alpha = kernelMassFactor N alpha / sphereCoefficient N := by
  rw [kernelMassFactor_eq_rieszConstant hN ha]
  field_simp [(sphereCoefficient_pos hN).ne', ha.ne']

theorem kernelMassFactor_differentiableAt_zero {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableAt ℝ (kernelMassFactor N) 0 := by
  have hnum : DifferentiableAt ℝ
      (fun a : ℝ => Real.Gamma (((N : ℝ) - a) / 2)) 0 := by
    have harg : DifferentiableAt ℝ (fun a : ℝ => ((N : ℝ) - a) / 2) 0 := by fun_prop
    have hG : DifferentiableAt ℝ Real.Gamma (((N : ℝ) - (0 : ℝ)) / 2) := by
      simpa only [sub_zero] using gamma_differentiableAt_pos (half_pos (realDimension_pos hN))
    exact DifferentiableAt.comp (g := Real.Gamma)
      (f := fun a : ℝ => ((N : ℝ) - a) / 2) (0 : ℝ) hG harg
  have harg1 : DifferentiableAt ℝ (fun a : ℝ => 1 + a / 2) 0 := by fun_prop
  have hG1 : DifferentiableAt ℝ (fun a : ℝ => Real.Gamma (1 + a / 2)) 0 := by
    have hG : DifferentiableAt ℝ Real.Gamma (1 + (0 : ℝ) / 2) := by
      simpa only [zero_div, add_zero] using gamma_differentiableAt_pos zero_lt_one
    exact DifferentiableAt.comp (g := Real.Gamma)
      (f := fun a : ℝ => 1 + a / 2) (0 : ℝ) hG harg1
  have hpow : DifferentiableAt ℝ (fun a : ℝ => (2 : ℝ) ^ a) 0 :=
    (Real.hasStrictDerivAt_const_rpow two_pos (0 : ℝ)).hasDerivAt.differentiableAt
  have hden := (hpow.const_mul (Real.Gamma ((N : ℝ) / 2))).mul hG1
  have hden0 : Real.Gamma ((N : ℝ) / 2) * (2 : ℝ) ^ (0 : ℝ) *
      Real.Gamma (1 + (0 : ℝ) / 2) ≠ 0 := by
    simpa only [Real.rpow_zero, mul_one, zero_div, add_zero, Real.Gamma_one] using
      (Real.Gamma_pos_of_pos (half_pos (realDimension_pos hN))).ne'
  exact hnum.div hden hden0

theorem kernelMassFactor_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (kernelMassFactor N) (firstCoefficient N) 0 :=
  (kernelMassFactor_differentiableAt_zero hN).hasDerivAt

theorem kernelMassFactor_tendsto_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (kernelMassFactor N) (𝓝 0) (𝓝 1) := by
  simpa only [kernelMassFactor_zero hN] using
    (kernelMassFactor_differentiableAt_zero hN).continuousAt.tendsto

/-- Actual first-order difference quotient; c1 is not a supplied jet. -/
theorem kernelMassFactor_first_order {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun a : ℝ => (kernelMassFactor N a - 1) / a)
      (𝓝[>] 0) (𝓝 (firstCoefficient N)) := by
  simpa only [zero_add, kernelMassFactor_zero hN, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (kernelMassFactor_hasDerivAt_zero hN).tendsto_slope_zero_right

theorem rieszConstant_div_alpha_tendsto {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun a : ℝ => rieszConstant N a / a)
      (𝓝[>] 0) (𝓝 (1 / sphereCoefficient N)) := by
  have hlim := (kernelMassFactor_tendsto_zero hN).div_const (sphereCoefficient N)
  have hright := hlim.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (rieszConstant_div_alpha_eq hN ha).symm

theorem original_mass_coefficient_tendsto {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun a : ℝ => rieszConstant N a * sphereCoefficient N / a)
      (𝓝[>] 0) (𝓝 1) := by
  have hright := (kernelMassFactor_tendsto_zero hN).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact kernelMassFactor_eq_rieszConstant hN ha

theorem original_mass_coefficient_first_order {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun a : ℝ => (rieszConstant N a * sphereCoefficient N / a - 1) / a)
      (𝓝[>] 0) (𝓝 (firstCoefficient N)) := by
  apply (kernelMassFactor_first_order hN).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [kernelMassFactor_eq_rieszConstant hN ha]

theorem rieszConstant_tendsto_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (rieszConstant N) (𝓝[>] 0) (𝓝 0) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := ha.mul (rieszConstant_div_alpha_tendsto hN)
  have hzero : Tendsto (fun a : ℝ => a * (rieszConstant N a / a)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hlim
  apply hzero.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha0 : (0 : ℝ) < a := ha
  field_simp [ha0.ne']

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroPolar
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Literal near Riesz mass and its geometric Gamma coefficient

F040, shape-proof Sections 3.2 and 4, also used by the approved strict-branch
near/far adaptation. The explicit omega is identified with N times the
actual Euclidean unit-ball volume. The near-kernel integral is computed by
Mathlib's proved polar change of variables and the genuine scalar integral.
No kernel mass, interaction estimate or source limit is postulated.
-/

noncomputable section
open MeasureTheory Set

namespace TfcTf000.AlphaZero

theorem unitBall_real_gamma {N : ℕ} (hN : 1 ≤ N) :
    (lebesgue N).real (Metric.ball (0 : Space N) 1) =
      Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hg : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hnonneg : 0 ≤ Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hg.le
  have hvol := EuclideanSpace.volume_ball (Fin N) (0 : Space N) (1 : ℝ)
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at hvol
  change (volume (Metric.ball (0 : Space N) 1)).toReal = _
  rw [hvol, ENNReal.toReal_ofReal hnonneg]

/-- Geometric identification includes N=1 and retains the canonical volume. -/
theorem sphereCoefficient_eq_dimension_ballVolume {N : ℕ} (hN : 1 ≤ N) :
    sphereCoefficient N = (N : ℝ) * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hg := (Real.Gamma_pos_of_pos (half_pos hn)).ne'
  have hrec := Real.Gamma_add_one (half_pos hn).ne'
  have hpow : Real.sqrt Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  rw [unitBall_real_gamma hN, hpow, hrec]
  unfold sphereCoefficient
  field_simp [hg, hn.ne'] <;> ring

private theorem integral_scalar_near_power {alpha : ℝ} (ha : 0 < alpha) :
    (∫ r in Ioo (0 : ℝ) 1, r ^ (alpha - 1)) = 1 / alpha := by
  have h := integral_rpow (a := (0 : ℝ)) (b := 1)
    (r := alpha - 1) (Or.inl (by linarith : -1 < alpha - 1))
  have hexp : alpha - 1 + 1 = alpha := by ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hexp] at h
  simpa only [Real.one_rpow, Real.zero_rpow ha.ne', sub_zero] using h

theorem rieszNear_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    Integrable (rieszNearKernel N alpha) (lebesgue N) :=
  (rieszKernel_integrableOn_ball hN ha haN 1).integrable_indicator measurableSet_ball

/-- The actual unit-radius near kernel has exactly the original mass factor. -/
theorem rieszNear_integral {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    (∫ x, rieszNearKernel N alpha x ∂lebesgue N) = kernelMassFactor N alpha := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let f : ℝ → ℝ := (Iio 1).indicator (fun r => rieszConstant N alpha * r ^ (alpha - (N : ℝ)))
  have hrepr : rieszNearKernel N alpha = fun x => f ‖x‖ := by
    funext x
    have hkernel := congrFun (rieszKernel_eq_norm_rpow haN) x
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · have hxnorm : ‖x‖ ∈ Iio (1 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right, mem_Iio] using hx
      simp only [rieszNearKernel, indicator_of_mem hx, f, indicator_of_mem hxnorm, hkernel]
    · have hxnorm : ‖x‖ ∉ Iio (1 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right, mem_Iio] using hx
      simp only [rieszNearKernel, indicator_of_notMem hx, f, indicator_of_notMem hxnorm]
  have hscalar : (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * f r) =
      rieszConstant N alpha / alpha := by
    calc
      _ = ∫ r in Ioi (0 : ℝ),
          (Iio 1).indicator (fun r => rieszConstant N alpha * r ^ (alpha - 1)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hrpos : 0 < r := hr
        by_cases hr1 : r ∈ Iio (1 : ℝ)
        · simp only [f, indicator_of_mem hr1]
          rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one]
          calc
            r ^ ((N : ℝ) - 1) * (rieszConstant N alpha * r ^ (alpha - (N : ℝ))) =
                rieszConstant N alpha *
                  (r ^ ((N : ℝ) - 1) * r ^ (alpha - (N : ℝ))) := by ring
            _ = _ := by
              rw [← Real.rpow_add hrpos]
              congr 2
              ring
        · simp only [f, indicator_of_notMem hr1, mul_zero]
      _ = ∫ r in Ioo (0 : ℝ) 1, rieszConstant N alpha * r ^ (alpha - 1) := by
        rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
      _ = rieszConstant N alpha / alpha := by
        rw [integral_const_mul, integral_scalar_near_power ha]
        ring
  rw [hrepr, integral_fun_norm_addHaar (lebesgue N) f]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, hscalar]
  rw [← mul_assoc, ← sphereCoefficient_eq_dimension_ballVolume hN,
    kernelMassFactor_eq_rieszConstant hN ha]
  ring

theorem rieszNear_absolute_integral {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    (∫ x, |rieszNearKernel N alpha x| ∂lebesgue N) = kernelMassFactor N alpha := by
  have heq : (fun x => |rieszNearKernel N alpha x|) = rieszNearKernel N alpha := by
    funext x
    apply abs_of_nonneg
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · simpa only [rieszNearKernel, indicator_of_mem hx] using rieszKernel_nonneg ha haN x
    · simp only [rieszNearKernel, indicator_of_notMem hx, le_refl]
  rw [heq]
  exact rieszNear_integral hN ha haN

/-- Quantitative actual near-pair estimate for every L2 density. -/
theorem rieszNear_pairEnergy_bound {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    |pairEnergy (rieszNearKernel N alpha) rho rho| ≤ massL2 rho * kernelMassFactor N alpha := by
  have h := pairEnergy_abs_bound_L2_L1 hrho (rieszNear_integrable hN ha haN)
  rw [rieszNear_absolute_integral hN ha haN] at h
  exact h

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroYoung
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Quantitative actual Young bound for unit density moments

F040, shape-proof Section 4, ordinary Young range 1<m<2 only. The frozen
YoungEnergy qualitative criterion is reused for product integrability.
The new quantitative implication uses Mathlib's proved finite-product
Holder inequality; no private frozen lemma or convolution bound is assumed.
This is also the strict-branch far estimate when 1<p<2. The m<=1 critical
case is handled by the distinct actual L1 estimate, not by this theorem.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace TfcTf000.AlphaZero

private theorem integral_weighted_product_three {X : Type*} [MeasurableSpace X]
    {mu : Measure X} {F G H : X → ℝ} {a b c : ℝ}
    (hF : Integrable F mu) (hG : Integrable G mu) (hH : Integrable H mu)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x) (hHn : ∀ x, 0 ≤ H x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    (∫ x, F x ^ a * G x ^ b * H x ^ c ∂mu) ≤
      (∫ x, F x ∂mu) ^ a * (∫ x, G x ∂mu) ^ b * (∫ x, H x ∂mu) ^ c := by
  let v : Fin 3 → X → ℝ≥0∞ :=
    ![fun x => ENNReal.ofReal (F x), fun x => ENNReal.ofReal (G x), fun x => ENNReal.ofReal (H x)]
  let w : Fin 3 → ℝ := ![a, b, c]
  have hv : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (v i) mu := by
    intro i hi
    fin_cases i
    · exact hF.aemeasurable.ennreal_ofReal
    · exact hG.aemeasurable.ennreal_ofReal
    · exact hH.aemeasurable.ennreal_ofReal
  have hw : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
    simpa [Fin.sum_univ_three, w] using hsum
  have hwn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i hi
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have h := ENNReal.lintegral_prod_norm_pow_le (Finset.univ : Finset (Fin 3)) hv hw hwn
  simp only [Fin.prod_univ_three, v, w, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  have hFn' : 0 ≤ᵐ[mu] F := Filter.Eventually.of_forall hFn
  have hGn' : 0 ≤ᵐ[mu] G := Filter.Eventually.of_forall hGn
  have hHn' : 0 ≤ᵐ[mu] H := Filter.Eventually.of_forall hHn
  have hFt : (∫⁻ x, ENNReal.ofReal (F x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hFn').2 hF
  have hGt : (∫⁻ x, ENNReal.ofReal (G x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable hGn').2 hG
  have hHt : (∫⁻ x, ENNReal.ofReal (H x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hH.aestronglyMeasurable hHn').2 hH
  have htop := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha hFt)
      (ENNReal.rpow_ne_top_of_nonneg hb hGt)) (ENNReal.rpow_ne_top_of_nonneg hc hHt)
  have hreal := ENNReal.toReal_mono htop h
  have hm : AEStronglyMeasurable (fun x => F x ^ a * G x ^ b * H x ^ c) mu :=
    (((hF.aemeasurable.pow_const a).mul (hG.aemeasurable.pow_const b)).mul
      (hH.aemeasurable.pow_const c)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[mu] (fun x => F x ^ a * G x ^ b * H x ^ c) :=
    Filter.Eventually.of_forall fun x =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hFn x) a) (Real.rpow_nonneg (hGn x) b))
        (Real.rpow_nonneg (hHn x) c)
  have hprod : (∫⁻ x, ENNReal.ofReal (F x ^ a * G x ^ b * H x ^ c) ∂mu) =
      ∫⁻ x, ENNReal.ofReal (F x) ^ a * ENNReal.ofReal (G x) ^ b * ENNReal.ofReal (H x) ^ c ∂mu := by
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hFn x) a) (Real.rpow_nonneg (hGn x) b)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hFn x) a),
      ENNReal.ofReal_rpow_of_nonneg (hFn x) ha,
      ENNReal.ofReal_rpow_of_nonneg (hGn x) hb,
      ENNReal.ofReal_rpow_of_nonneg (hHn x) hc]
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hprod]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← integral_eq_lintegral_of_nonneg_ae hFn' hF.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hGn' hG.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hHn' hH.aestronglyMeasurable] at hreal
  exact hreal

/-- Quantitative Young controls the actual ABSOLUTE pair integral. -/
theorem pair_norm_integral_bound_unit_moment {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) :
    (∫ z, ‖pairIntegrand K rho rho z‖ ∂((lebesgue N).prod (lebesgue N))) ≤
      (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let a : ℝ := 1 - 1 / t
  let b : ℝ := 1 / (2 * t)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hrel : 2 * t + r = 2 * r * t := by
    have h := hbalance
    field_simp [hr.ne', ht0.ne'] at h
    nlinarith
  have ha : 0 ≤ a := by
    have hi : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by simpa only [one_mul] using ht.le)
    dsimp [a]
    linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum : a + b + b = 1 := by dsimp [a, b]; field_simp [ht0.ne'] <;> ring
  have hexp : r * a + r * b = 1 := by
    dsimp [a, b]
    field_simp [ht0.ne'] <;> nlinarith [hrel]
  have htexp : t * b + t * b = 1 := by
    dsimp [b]
    field_simp [ht0.ne'] <;> ring
  have hbp : b + b = 1 / t := by dsimp [b]; field_simp [ht0.ne'] <;> ring
  have hrI : Integrable (fun x => |rho x| ^ r) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hrho.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hKI : Integrable (fun x => |K x| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  let F : Space N × Space N → ℝ := fun z => |rho z.1| ^ r * |rho z.2| ^ r
  let G : Space N × Space N → ℝ := fun z => |rho z.1| ^ r * |K (z.1 - z.2)| ^ t
  let H : Space N × Space N → ℝ := fun z => |rho z.2| ^ r * |K (z.1 - z.2)| ^ t
  have hFI : Integrable F ((lebesgue N).prod (lebesgue N)) := hrI.mul_prod hrI
  have hGI : Integrable G ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hrI hKI ⊢
    have h := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hrI.mul_prod hKI.comp_neg)
    simpa only [Function.comp_def, G, neg_sub] using h
  have hHI : Integrable H ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hrI hKI ⊢
    have h := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKI.mul_prod hrI)
    simpa only [Function.comp_def, H, mul_comm] using h
  have hFn : ∀ z, 0 ≤ F z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hGn : ∀ z, 0 ≤ G z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hHn : ∀ z, 0 ≤ H z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hFint : (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) = 1 := by
    have hmul : (∫ z : Space N × Space N, |rho z.1| ^ r * |rho z.2| ^ r
        ∂((lebesgue N).prod (lebesgue N))) =
        (∫ x, |rho x| ^ r ∂lebesgue N) * (∫ x, |rho x| ^ r ∂lebesgue N) :=
      integral_prod_mul (fun x : Space N => |rho x| ^ r) (fun x : Space N => |rho x| ^ r)
    change (∫ z : Space N × Space N, |rho z.1| ^ r * |rho z.2| ^ r
      ∂((lebesgue N).prod (lebesgue N))) = 1
    rw [hmul, hnorm, one_mul]
  have hGint : (∫ z, G z ∂((lebesgue N).prod (lebesgue N))) =
      ∫ x, |K x| ^ t ∂lebesgue N := by
    rw [integral_prod _ hGI]
    simp only [G]
    simp_rw [integral_const_mul, integral_sub_left_eq_self (fun x => |K x| ^ t) (lebesgue N)]
    rw [integral_mul_const, hnorm, one_mul]
  have hHint : (∫ z, H z ∂((lebesgue N).prod (lebesgue N))) =
      ∫ x, |K x| ^ t ∂lebesgue N := by
    rw [integral_prod_symm _ hHI]
    simp only [H]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x => |K x| ^ t)]
    rw [integral_mul_const, hnorm, one_mul]
  have hfactor : ∀ z : Space N × Space N,
      ‖pairIntegrand K rho rho z‖ = F z ^ a * G z ^ b * H z ^ b := by
    intro z
    symm
    dsimp only [F, G, H]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
    simp_rw [← Real.rpow_mul (abs_nonneg (rho z.1)), ← Real.rpow_mul (abs_nonneg (rho z.2)),
      ← Real.rpow_mul (abs_nonneg (K (z.1 - z.2)))]
    calc
      _ = (|rho z.1| ^ (r * a) * |rho z.1| ^ (r * b)) *
          (|rho z.2| ^ (r * a) * |rho z.2| ^ (r * b)) *
          (|K (z.1 - z.2)| ^ (t * b) * |K (z.1 - z.2)| ^ (t * b)) := by
        ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg (rho z.1)) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg (abs_nonneg (rho z.2)) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg (abs_nonneg (K (z.1 - z.2))) (mul_nonneg ht0.le hb) (mul_nonneg ht0.le hb),
          hexp, htexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]
        ring
  have hgm := integral_weighted_product_three hFI hGI hHI hFn hGn hHn ha hb hb hsum
  rw [hFint, hGint, hHint, Real.one_rpow, one_mul,
    ← Real.rpow_add_of_nonneg
      (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) hb hb, hbp] at hgm
  calc
    _ = ∫ z, F z ^ a * G z ^ b * H z ^ b ∂((lebesgue N).prod (lebesgue N)) :=
      integral_congr_ae (Filter.Eventually.of_forall hfactor)
    _ ≤ _ := hgm

theorem pairEnergy_abs_bound_unit_moment {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) :
    |pairEnergy K rho rho| ≤ (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) := by
  calc
    _ ≤ ∫ z, ‖pairIntegrand K rho rho z‖ ∂((lebesgue N).prod (lebesgue N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (pairIntegrand K rho rho)
    _ ≤ _ := pair_norm_integral_bound_unit_moment hr ht hbalance hrho hK hnorm

/-- Product finiteness is reused from the frozen qualitative theorem; the
quantitative estimate above is a distinct proved implication. -/
theorem pair_unit_moment_data {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) :
    Integrable (pairIntegrand K rho rho) ((lebesgue N).prod (lebesgue N)) ∧
      |pairEnergy K rho rho| ≤ (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) :=
  ⟨YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hK,
    pairEnergy_abs_bound_unit_moment hr ht hbalance hrho hK hnorm⟩

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroInteractionBounds
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual uniform near/far upper bound at alpha zero

F040, source Sections 3--4 and the root-approved within-source strict-branch
adaptation. Every final consumer is an original full-real own-P ground,
normalized by the actual source gauge. The far constant is the integral of
ONE fixed kernel, independent of alpha and the state. In 1<p<2 its Lt moment
is proved finite. In p>=2 the actual density L1 bound is used, including the
critical m=2/p<1 range. No HLS constant limit, interaction limit, compactness,
correlation bound or target shape is supplied as a premise.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000.AlphaZero

def rawFarKernel (N : ℕ) (a : ℝ) : Profile N :=
  fun x => (rieszConstant N a)⁻¹ * rieszFarKernel N a x

def farExponent (p : ℝ) : ℝ := 1 / (2 - p)

def alphaZeroWindow (N : ℕ) (p : ℝ) : ℝ := (N : ℝ) * min 1 (p - 1) / 2

def farCost (N : ℕ) (p a : ℝ) : ℝ :=
  if p < 2 then (∫ x, |rawFarKernel N a x| ^ farExponent p ∂lebesgue N) ^
    (1 / farExponent p) else 4

theorem alphaZeroWindow_pos {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    0 < alphaZeroWindow N p := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  exact half_pos (mul_pos hn (lt_min zero_lt_one (sub_pos.mpr hp)))

theorem alphaZeroWindow_lt_N {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    alphaZeroWindow N p < (N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hle := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (p - 1)) hn.le
  unfold alphaZeroWindow
  nlinarith

theorem alphaZeroWindow_lt_critical {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    alphaZeroWindow N p < (N : ℝ) * (p - 1) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hpos := mul_pos hn (sub_pos.mpr hp)
  have hle := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (p - 1)) hn.le
  unfold alphaZeroWindow
  nlinarith

private theorem farKernel_norm_le_coefficient {N : ℕ} {a : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (x : Space N) :
    |rieszFarKernel N a x| ≤ rieszConstant N a := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) 1
  · have hxc : x ∉ (Metric.ball (0 : Space N) 1)ᶜ := not_not.mpr hx
    simpa only [rieszFarKernel, indicator_of_notMem hxc, abs_zero]
      using (rieszConstant_pos ha haN).le
  · have hn : 1 ≤ ‖x‖ := by
      have hnot : ¬ ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact le_of_not_gt hnot
    have hpow := Real.rpow_le_rpow_of_exponent_le hn (sub_nonpos.mpr haN.le)
    rw [Real.rpow_zero] at hpow
    have hxc : x ∈ (Metric.ball (0 : Space N) 1)ᶜ := hx
    rw [rieszFarKernel, indicator_of_mem hxc, ← Real.norm_eq_abs, norm_rieszKernel ha haN]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (rieszConstant_pos ha haN).le

theorem farKernel_le_fixed_raw {N : ℕ} {alpha a : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (halpha : 0 < alpha)
    (halphaa : alpha ≤ a) (x : Space N) :
    |rieszFarKernel N alpha x| ≤ rieszConstant N alpha * |rawFarKernel N a x| := by
  have halphaN : alpha < (N : ℝ) := halphaa.trans_lt haN
  have hc := rieszConstant_pos ha haN
  by_cases hx : x ∈ Metric.ball (0 : Space N) 1
  · have hxc : x ∉ (Metric.ball (0 : Space N) 1)ᶜ := not_not.mpr hx
    simp only [rieszFarKernel, indicator_of_notMem hxc, rawFarKernel, mul_zero, abs_zero, le_refl]
  · have hn : 1 ≤ ‖x‖ := by
      have hnot : ¬ ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact le_of_not_gt hnot
    have hxc : x ∈ (Metric.ball (0 : Space N) 1)ᶜ := hx
    have hraw : |rawFarKernel N a x| = ‖x‖ ^ (a - (N : ℝ)) := by
      rw [rawFarKernel, abs_mul, abs_of_pos (inv_pos.mpr hc), rieszFarKernel, indicator_of_mem hxc,
        ← Real.norm_eq_abs, norm_rieszKernel ha haN]
      field_simp [hc.ne']
    rw [hraw, rieszFarKernel, indicator_of_mem hxc, ← Real.norm_eq_abs,
      norm_rieszKernel halpha halphaN]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (sub_le_sub_right halphaa _))
      (rieszConstant_pos halpha halphaN).le

theorem rawFarKernel_memLp {N : ℕ} (hN : 1 ≤ N) {a t : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (ht : 0 < t)
    (hfar : (N : ℝ) < ((N : ℝ) - a) * t) :
    MemLp (rawFarKernel N a) (ENNReal.ofReal t) (lebesgue N) :=
  (rieszFarKernel_memLp hN ha haN ht hfar).const_mul _

private theorem small_p_far_exponents {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    0 < 2 / p ∧ 1 < farExponent p ∧ 2 / (2 / p) + 1 / farExponent p = 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd : 0 < 2 - p := sub_pos.mpr hp2
  refine ⟨div_pos two_pos hp0, ?_, ?_⟩
  · unfold farExponent
    rw [lt_div_iff₀ hd]
    linarith
  · unfold farExponent
    field_simp [hp0.ne', hd.ne'] <;> ring

private theorem small_p_far_condition {N : ℕ} {p a : ℝ} (hp2 : p < 2)
    (ha : a < (N : ℝ) * (p - 1)) :
    (N : ℝ) < ((N : ℝ) - a) * farExponent p := by
  unfold farExponent
  rw [mul_one_div, lt_div_iff₀ (sub_pos.mpr hp2)]
  nlinarith

/-- Actual fixed-kernel quantitative bound in the ordinary Young range. -/
theorem normalized_far_bound_of_p_lt_two {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp2 : params.p < 2) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) {a : ℝ} (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) :
    |pairEnergy (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w)| ≤
      rieszConstant params.N params.alpha *
        (∫ x, |rawFarKernel params.N a x| ^ farExponent params.p ∂lebesgue params.N) ^
          (1 / farExponent params.p) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  obtain ⟨hr, ht, hbalance⟩ := small_p_far_exponents hp.p_gt_one hp2
  have heq : params.p * (2 / params.p) = 2 := by field_simp [hp.p_pos.ne']
  have hlo : 2 ≤ params.p * (2 / params.p) := heq.ge
  have hhi : params.p * (2 / params.p) ≤ params.q := by
    rw [heq]
    exact hp.q_gt_two.le
  have hrho := hw.density_memLp hp hr hlo hhi
  have hnorm : (∫ x, |absPow params.p w x| ^ (2 / params.p) ∂lebesgue params.N) = 1 := by
    change localLq (2 / params.p) (absPow params.p w) = 1
    rw [density_m_moment hp.p_pos, hA]
  have ht0 : 0 < farExponent params.p := zero_lt_one.trans ht
  have hraw := rawFarKernel_memLp hp.1 ha haN ht0 (small_p_far_condition hp2 hac)
  have hfar := rieszFarKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N ht0
    (small_p_far_condition hp2 (halpha.trans_lt hac))
  have hi : Integrable (pairIntegrand (rieszFarKernel params.N params.alpha)
      (absPow params.p w) (absPow params.p w))
      ((lebesgue params.N).prod (lebesgue params.N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hfar
  have hj : Integrable (pairIntegrand (rawFarKernel params.N a)
      (absPow params.p w) (absPow params.p w))
      ((lebesgue params.N).prod (lebesgue params.N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hraw
  have hc := rieszConstant_pos hp.alpha_pos hp.alpha_lt_N
  have hbound := pair_norm_integral_bound_unit_moment hr ht hbalance hrho hraw hnorm
  calc
    _ ≤ ∫ z, ‖pairIntegrand (rieszFarKernel params.N params.alpha)
        (absPow params.p w) (absPow params.p w) z‖
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using norm_integral_le_integral_norm
        (pairIntegrand (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w))
    _ ≤ ∫ z, rieszConstant params.N params.alpha *
        ‖pairIntegrand (rawFarKernel params.N a) (absPow params.p w) (absPow params.p w) z‖
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_mono_ae hi.norm (hj.norm.const_mul _)
      exact Filter.Eventually.of_forall fun z => by
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ |absPow params.p w z.1| *
              (rieszConstant params.N params.alpha * |rawFarKernel params.N a (z.1 - z.2)|) *
                |absPow params.p w z.2| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (farKernel_le_fixed_raw ha haN hp.alpha_pos halpha _) (abs_nonneg _))
              (abs_nonneg _)
          _ = _ := by ring
    _ = rieszConstant params.N params.alpha *
        (∫ z, ‖pairIntegrand (rawFarKernel params.N a) (absPow params.p w) (absPow params.p w) z‖
          ∂((lebesgue params.N).prod (lebesgue params.N))) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hc.le

/-- Actual m<=1 range, including p=2: L1 times a bounded far kernel. -/
theorem normalized_far_bound_of_two_le_p {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hp2 : 2 ≤ params.p)
    (hq : 2 * params.p ≤ params.q) (hA : massL2 w = 1) (hB : localLq params.q w = 1) :
    |pairEnergy (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w)| ≤
      4 * rieszConstant params.N params.alpha := by
  obtain ⟨hrho, hI⟩ := normalized_density_L1_of_two_le_p hp hw hp2 hq hA hB
  have hc := rieszConstant_pos hp.alpha_pos hp.alpha_lt_N
  have h := pairEnergy_abs_bound_L1_bounded hrho
    (rieszFarKernel_measurable params.N params.alpha) hc.le
    (farKernel_norm_le_coefficient hp.alpha_pos hp.alpha_lt_N)
  have hIn : 0 ≤ ∫ x, |absPow params.p w x| ∂lebesgue params.N :=
    integral_nonneg (fun _ => abs_nonneg _)
  have hs : (∫ x, |absPow params.p w x| ∂lebesgue params.N) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    nlinarith
  calc
    _ ≤ rieszConstant params.N params.alpha *
        (∫ x, |absPow params.p w x| ∂lebesgue params.N) ^ 2 := h
    _ ≤ rieszConstant params.N params.alpha * (2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hs hc.le
    _ = _ := by ring

theorem normalized_far_bound {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) (hB : localLq params.q w = 1) {a : ℝ}
    (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) :
    |pairEnergy (rieszFarKernel params.N params.alpha) (absPow params.p w) (absPow params.p w)| ≤
      rieszConstant params.N params.alpha * farCost params.N params.p a := by
  by_cases hp2 : params.p < 2
  · simpa only [farCost, if_pos hp2] using
      normalized_far_bound_of_p_lt_two hp hw hp2 hq hA ha haN hac halpha
  · simpa only [farCost, if_neg hp2, mul_comm] using
      normalized_far_bound_of_two_le_p hp hw (le_of_not_gt hp2) hq hA hB

/-- Genuine original integral is bound to the literal two-point pair integral. -/
theorem interaction_eq_pairEnergy {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) :
    interaction params w = pairEnergy (rieszKernel params.N params.alpha)
      (absPow params.p w) (absPow params.p w) := by
  simpa only [pairEnergy, pairIntegrand, mul_assoc] using hw.interaction_eq_coulomb hp

/-- All normalized profiles in the original domain satisfy the actual bound;
the near integral, far product and full Fubini equality are all paid. -/
theorem normalized_interaction_upper {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) (hB : localLq params.q w = 1) {a : ℝ}
    (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) :
    interaction params w ≤ kernelMassFactor params.N params.alpha * massL2 (absPow params.p w) +
      rieszConstant params.N params.alpha * farCost params.N params.p a := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  let rho := absPow params.p w
  have hrho := density_memLp_two hp hw hq
  have hnear : Integrable (pairIntegrand (rieszNearKernel params.N params.alpha) rho rho)
      ((lebesgue params.N).prod (lebesgue params.N)) :=
    pairIntegrable_L2_L1 hrho (rieszNear_integrable hp.1 hp.alpha_pos hp.alpha_lt_N)
  have hfull : Integrable (pairIntegrand (rieszKernel params.N params.alpha) rho rho)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    exact (hw.coulomb_integrable hp).congr (Filter.Eventually.of_forall fun z => by
      change absPow params.p w z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p w z.2) =
          absPow params.p w z.1 * rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p w z.2
      ring)
  have hfar : Integrable (pairIntegrand (rieszFarKernel params.N params.alpha) rho rho)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    apply (hfull.sub hnear).congr
    exact Filter.Eventually.of_forall fun z => by
      simp only [pairIntegrand, Pi.sub_apply]
      have hs := congrFun (rieszKernel_eq_near_add_far params.N params.alpha) (z.1 - z.2)
      rw [hs]
      ring
  have hsplit : pairEnergy (rieszKernel params.N params.alpha) rho rho =
      pairEnergy (rieszNearKernel params.N params.alpha) rho rho +
        pairEnergy (rieszFarKernel params.N params.alpha) rho rho := by
    unfold pairEnergy
    rw [← integral_add hnear hfar]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      simp only [pairIntegrand]
      rw [congrFun (rieszKernel_eq_near_add_far params.N params.alpha) (z.1 - z.2)]
      ring
  have hn := rieszNear_pairEnergy_bound hp.1 hp.alpha_pos hp.alpha_lt_N hrho
  have hf := normalized_far_bound hp hw hq hA hB ha haN hac halpha
  rw [interaction_eq_pairEnergy hp hw, hsplit]
  have hnl := le_abs_self (pairEnergy (rieszNearKernel params.N params.alpha) rho rho)
  have hfl := le_abs_self (pairEnergy (rieszFarKernel params.N params.alpha) rho rho)
  dsimp only [rho] at hnl hfl
  nlinarith [hn, hf]

/-- The inputs hA/hB above are now supplied by EVERY actual original ground,
with one fixed alpha window depending only on the original N,p. -/
theorem ground_normalized_interaction_upper {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : 2 * params.p ≤ params.q)
    (halpha : params.alpha ≤ alphaZeroWindow params.N params.p) :
    interaction params (normalizedProfile params u) ≤
      kernelMassFactor params.N params.alpha * massL2 (absPow params.p (normalizedProfile params u)) +
        rieszConstant params.N params.alpha *
          farCost params.N params.p (alphaZeroWindow params.N params.p) := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  exact normalized_interaction_upper hp (normalizedProfile_admissible hp had hnz) hq
    (normalizedProfile_massL2 hp had hnz) (normalizedProfile_localLq hp had hnz)
    (alphaZeroWindow_pos hp.1 hp.p_gt_one) (alphaZeroWindow_lt_N hp.1 hp.p_gt_one)
    (alphaZeroWindow_lt_critical hp.1 hp.p_gt_one) halpha

end TfcTf000.AlphaZero
end
end

end TF153Prior
