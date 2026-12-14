import Conjectures.Tfc.Tf000.Representatives
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Tfc.Tf000.Definitions
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Metrizable.Real
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.NormNum
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
import Conjectures.Tfc.Tf000.BoundaryScalar
import Conjectures.Tfc.Tf000.KernelIntegrability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf004.SolutionRegularity

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual correlation and L2/L1 pair estimates

F040, shape-proof Sections 3.1 and 4. The quantities below are the literal
Euclidean integrals, not assumed correlation functions or supplied bounds.
Translation covariance is reused from Representatives. The L2/L1 near-pair
bound and the bounded-kernel L1 far-pair bound prove product integrability
before taking or rearranging integrals. The critical negative near-term
identity will consume the proved correlation/translation-error identity.
-/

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
end S01

section S02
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
end S02

section S03
/-!
# Actual positive-radius Helly extraction

F042 / TF029, original Sections 1 and 3. The classical monotone-function
selection is paid using compact countable products at positive rational
radii, a real right-supremum extension and the countable discontinuities
of antitone functions. Convergence is a CONCLUSION. Bounds and antitonicity
are the source's radial-envelope inputs, which the actual original-state
consumer must separately pay. No original ground existence, maximizing
limit, spatial compactness or analytic Helly oracle is assumed here.
-/

open Filter Set
open scoped Topology

namespace TfcTf000.CriticalProfile

abbrev PositiveRat := {q : ℚ // 0 < q}

private def rightValues (g : PositiveRat → ℝ) (r : ℝ) : Set ℝ :=
  {v | ∃ q : PositiveRat, r < (q.1 : ℝ) ∧ g q = v}

private theorem rightValues_nonempty (g : PositiveRat → ℝ) {r : ℝ} (hr : 0 < r) :
    (rightValues g r).Nonempty := by
  obtain ⟨q, hrq, hqr⟩ := exists_rat_btwn (lt_add_one r)
  have hq : 0 < q := by exact_mod_cast hr.trans hrq
  exact ⟨g ⟨q, hq⟩, ⟨⟨q, hq⟩, hrq, rfl⟩⟩

private theorem rightValues_bddAbove {g : PositiveRat → ℝ} (hg : Antitone g)
    {r : ℝ} (hr : 0 < r) : BddAbove (rightValues g r) := by
  obtain ⟨q, hhalfq, hqr⟩ := exists_rat_btwn (half_lt_self hr)
  have hq : 0 < q := by exact_mod_cast (half_pos hr).trans hhalfq
  refine ⟨g ⟨q, hq⟩, ?_⟩
  rintro v ⟨s, hrs, rfl⟩
  apply hg
  change q ≤ s.1
  exact_mod_cast (hqr.trans hrs).le

/-- The common subsequence is first selected at EVERY positive rational radius. -/
theorem rational_helly_subsequence {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnonneg : ∀ n r, 0 < r → 0 ≤ f n r)
    (hbound : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ n, f n r ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ g : PositiveRat → ℝ,
      Antitone g ∧ (∀ q, 0 ≤ g q) ∧
      ∀ q : PositiveRat, Tendsto (fun n => f (sigma n) (q.1 : ℝ)) atTop (𝓝 (g q)) := by
  classical
  choose C hC using (fun q : PositiveRat => hbound (q.1 : ℝ) (by exact_mod_cast q.2))
  let seq : ℕ → PositiveRat → ℝ := fun n q => f n (q.1 : ℝ)
  let K : Set (PositiveRat → ℝ) := {v | ∀ q, v q ∈ Icc 0 (C q)}
  have hcompact : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmember (n : ℕ) : seq n ∈ K := fun q =>
    ⟨hnonneg n (q.1 : ℝ) (by exact_mod_cast q.2), hC q n⟩
  obtain ⟨g, hg, sigma, hsigma, hlim⟩ := hcompact.tendsto_subseq (x := seq) hmember
  have hq (q : PositiveRat) :
      Tendsto (fun n => f (sigma n) (q.1 : ℝ)) atTop (𝓝 (g q)) := by
    simpa only [Function.comp_def, seq] using ((continuous_apply q).tendsto g).comp hlim
  have hganti : Antitone g := by
    intro a b hab
    apply le_of_tendsto_of_tendsto' (hq b) (hq a)
    intro n
    exact hanti (sigma n) (by
      change (0 : ℝ) < (a.1 : ℝ)
      exact_mod_cast a.2) (by
      change (0 : ℝ) < (b.1 : ℝ)
      exact_mod_cast b.2)
      (by
        have hrat : a.1 ≤ b.1 := hab
        exact_mod_cast hrat)
  exact ⟨sigma, hsigma, g, hganti, fun q => (hg q).1, hq⟩

/-- Genuine real-radius Helly theorem: the exceptional set is proved
countable and the SAME rationally selected subsequence converges everywhere
else. Only explicit source monotonicity/local bounds are inputs. -/
theorem positive_radius_helly_subsequence {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnonneg : ∀ n r, 0 < r → 0 ≤ f n r)
    (hbound : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ n, f n r ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ F : ℝ → ℝ,
      AntitoneOn F (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ F r) ∧
      Set.Countable {r : ℝ | 0 < r ∧ ¬ ContinuousWithinAt F (Ioi 0) r} ∧
      ∀ r : ℝ, 0 < r → ContinuousWithinAt F (Ioi 0) r →
        Tendsto (fun n => f (sigma n) r) atTop (𝓝 (F r)) := by
  obtain ⟨sigma, hsigma, g, hganti, hgnonneg, hq⟩ :=
    rational_helly_subsequence hanti hnonneg hbound
  let F : ℝ → ℝ := fun r => sSup (rightValues g r)
  have hFanti : AntitoneOn F (Ioi 0) := by
    intro a ha b hb hab
    apply csSup_le_csSup (rightValues_bddAbove hganti ha) (rightValues_nonempty g hb)
    rintro v ⟨q, hbq, heq⟩
    exact ⟨q, hab.trans_lt hbq, heq⟩
  have hFnonneg (r : ℝ) (hr : 0 < r) : 0 ≤ F r := by
    obtain ⟨v, q, hrq, rfl⟩ := rightValues_nonempty g hr
    exact (hgnonneg q).trans (le_csSup (rightValues_bddAbove hganti hr) ⟨q, hrq, rfl⟩)
  refine ⟨sigma, hsigma, F, hFanti, hFnonneg, ?_, ?_⟩
  · simpa only [mem_Ioi] using hFanti.countable_not_continuousWithinAt
  · intro r hr hcontinuity
    have hcont : ContinuousAt F r := hcontinuity.continuousAt (isOpen_Ioi.mem_nhds hr)
    apply tendsto_order.mpr
    constructor
    · intro a har
      obtain ⟨v, ⟨q, hrq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup (rightValues_nonempty g hr) har
      have hqpos : 0 < (q.1 : ℝ) := by exact_mod_cast q.2
      filter_upwards [(hq q).eventually (lt_mem_nhds haq)] with n hn
      exact hn.trans_le (hanti (sigma n) hr hqpos hrq.le)
    · intro b hrb
      have hnear : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s ∧ s < r ∧ F s < b := by
        have hp : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s :=
          (lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
        have hf : ∀ᶠ s : ℝ in 𝓝[<] r, F s < b :=
          (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hrb)
        filter_upwards [hp, self_mem_nhdsWithin, hf] with s hs hsr hfs
        exact ⟨hs, hsr, hfs⟩
      obtain ⟨s, hs, hsr, hfs⟩ := hnear.exists
      obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hsr
      have hqpos : 0 < q := by exact_mod_cast hs.trans hsq
      let qp : PositiveRat := ⟨q, hqpos⟩
      have hgb : g qp < b :=
        (le_csSup (rightValues_bddAbove hganti hs) (show g qp ∈ rightValues g s from
          ⟨qp, hsq, rfl⟩)).trans_lt hfs
      filter_upwards [(hq qp).eventually (gt_mem_nhds hgb)] with n hn
      exact (hanti (sigma n) (by
        change (0 : ℝ) < (q : ℝ)
        exact_mod_cast hqpos) hr hqr.le).trans_lt hn

end TfcTf000.CriticalProfile
end S03

section S04
/-!
# The literal real weighted radial Banach space

F043 / TF008, weighted-map Section 1. Elements are stored in weighted
coordinates in the closed radial subspace of bounded continuous functions.
`physical sigma V` is the original unweighted physical function. The proved
exhaustive correspondence and weighted supremum identity make this an actual
realization of X_sigma, rather than a new function class or a completeness
premise. No Riesz-map estimate or compactness is asserted here.
-/


open Set Filter
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.NearNewtonSpace

/-- Radiality means equality at every pair with equal Euclidean norms. -/
def radialSubmodule (N : ℕ) : Submodule ℝ (Space N →ᵇ ℝ) :=
  { carrier := {V | ∀ x y : Space N, ‖x‖ = ‖y‖ → V x = V y},
    zero_mem' := by intro x y hxy; rfl, add_mem' := by
      intro V W hV hW x y hxy
      change V x + W x = V y + W y
      rw [hV x y hxy, hW x y hxy],
    smul_mem' := by
      intro c V hV x y hxy
      change c * V x = c * V y
      rw [hV x y hxy] }

/-- Each radial equality is a closed condition in the uniform norm. -/
theorem radialSubmodule_isClosed (N : ℕ) :
    IsClosed (radialSubmodule N : Set (Space N →ᵇ ℝ)) := by
  have heq : (radialSubmodule N : Set (Space N →ᵇ ℝ)) =
      ⋂ x : Space N, ⋂ y : Space N, ⋂ (_h : ‖x‖ = ‖y‖), {V | V x = V y} := by
    ext V
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rfl
  rw [heq]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval_const x) (continuous_eval_const y)

/-- Closedness is proved, so the inherited real normed space is complete. -/
def radialClosedSubmodule (N : ℕ) : ClosedSubmodule ℝ (Space N →ᵇ ℝ) where
  toSubmodule := radialSubmodule N
  isClosed' := radialSubmodule_isClosed N

/-- Weighted-coordinate realization of X_sigma. The physical interpretation
below carries sigma; the coordinate space is the same closed radial space. -/
abbrev WeightedRadial (N : ℕ) (_sigma : ℝ) : Type := radialClosedSubmodule N

instance weightedRadial_normedAddCommGroup (N : ℕ) (sigma : ℝ) :
    NormedAddCommGroup (WeightedRadial N sigma) :=
  Submodule.normedAddCommGroup (radialClosedSubmodule N).toSubmodule

instance weightedRadial_normedSpace (N : ℕ) (sigma : ℝ) :
    NormedSpace ℝ (WeightedRadial N sigma) :=
  Submodule.normedSpace (radialClosedSubmodule N).toSubmodule

instance weightedRadial_complete (N : ℕ) (sigma : ℝ) :
    CompleteSpace (WeightedRadial N sigma) := by
  unfold WeightedRadial
  infer_instance

/-- The exact positive source weight. No restriction on sigma is needed for
this representation; the original strict sigma interval is paid later. -/
def weight {N : ℕ} (sigma : ℝ) (x : Space N) : ℝ := (1 + ‖x‖) ^ sigma

theorem weight_pos {N : ℕ} (sigma : ℝ) (x : Space N) : 0 < weight sigma x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem weight_continuous {N : ℕ} (sigma : ℝ) :
    Continuous (weight (N := N) sigma) := by
  exact (continuous_const.add continuous_norm).rpow_const (fun x =>
    Or.inl (show (1 : ℝ) + ‖x‖ ≠ 0 from (by positivity)))

/-- Decode the actual original physical function from weighted coordinates. -/
def physical {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma) : Profile N :=
  fun x => (V : Space N →ᵇ ℝ) x / weight sigma x

theorem physical_continuous {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma) :
    Continuous (physical sigma V) :=
  (V : Space N →ᵇ ℝ).continuous.div (weight_continuous sigma)
    (fun x => (weight_pos sigma x).ne')

theorem physical_radial {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    {x y : Space N} (hxy : ‖x‖ = ‖y‖) : physical sigma V x = physical sigma V y := by
  have hV : (V : Space N →ᵇ ℝ) x = (V : Space N →ᵇ ℝ) y := V.property x y hxy
  simp only [physical, weight, hxy, hV]

theorem weight_mul_physical {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : weight sigma x * physical sigma V x = (V : Space N →ᵇ ℝ) x := by
  dsimp only [physical]
  rw [mul_comm (weight sigma x), div_mul_cancel₀ _ (weight_pos sigma x).ne']

theorem weight_mul_abs_physical {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : weight sigma x * |physical sigma V x| = |(V : Space N →ᵇ ℝ) x| := by
  simpa only [abs_mul, abs_of_pos (weight_pos sigma x)] using
    congrArg abs (weight_mul_physical sigma V x)

theorem physical_injective {N : ℕ} (sigma : ℝ) :
    Function.Injective (physical (N := N) sigma) := by
  intro V W hVW
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  rw [← weight_mul_physical sigma V x, ← weight_mul_physical sigma W x, congrFun hVW x]

/-- The inherited coordinate norm is exactly the original weighted supremum. -/
theorem norm_eq_weighted_iSup {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma) :
    ‖V‖ = ⨆ x : Space N, weight sigma x * |physical sigma V x| := by
  change ‖(V : Space N →ᵇ ℝ)‖ = _
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  congr 1
  funext x
  rw [Real.norm_eq_abs, weight_mul_abs_physical]

theorem weighted_abs_le_norm {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : weight sigma x * |physical sigma V x| ≤ ‖V‖ := by
  rw [weight_mul_abs_physical]
  exact (V : Space N →ᵇ ℝ).norm_coe_le_norm x

theorem norm_le_iff_weighted {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    {C : ℝ} (hC : 0 ≤ C) :
    ‖V‖ ≤ C ↔ ∀ x : Space N, weight sigma x * |physical sigma V x| ≤ C := by
  change ‖(V : Space N →ᵇ ℝ)‖ ≤ C ↔ _
  rw [BoundedContinuousFunction.norm_le hC]
  simp only [Real.norm_eq_abs, weight_mul_abs_physical]

/-- The literal continuous radial finite-weight input class. -/
def PhysicalClass {N : ℕ} (sigma : ℝ) (f : Profile N) : Prop :=
  Continuous f ∧ (∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space N, weight sigma x * |f x| ≤ C

/-- Every source physical function is represented; no closure/approximability
or differentiability requirement is added to it. -/
def ofPhysical {N : ℕ} (sigma : ℝ) (f : Profile N)
    (hf : Continuous f) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y)
    (C : ℝ) (hC : ∀ x : Space N, weight sigma x * |f x| ≤ C) : WeightedRadial N sigma :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => weight sigma x * f x)
    ((weight_continuous sigma).mul hf) C (fun x => by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos sigma x)] using hC x),
    by
      intro x y hxy
      change weight sigma x * f x = weight sigma y * f y
      simp only [weight, hxy, hr x y hxy]⟩

theorem physical_ofPhysical {N : ℕ} (sigma : ℝ) (f : Profile N)
    (hf : Continuous f) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y)
    (C : ℝ) (hC : ∀ x : Space N, weight sigma x * |f x| ≤ C) :
    physical sigma (ofPhysical sigma f hf hr C hC) = f := by
  funext x
  change weight sigma x * f x / weight sigma x = f x
  rw [mul_div_cancel_left₀ _ (weight_pos sigma x).ne']

theorem exists_physical_iff {N : ℕ} (sigma : ℝ) (f : Profile N) :
    (∃ V : WeightedRadial N sigma, physical sigma V = f) ↔ PhysicalClass sigma f := by
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨physical_continuous sigma V, fun x y hxy => physical_radial sigma V hxy,
      ‖V‖, norm_nonneg V, weighted_abs_le_norm sigma V⟩
  · rintro ⟨hf, hr, C, hC0, hC⟩
    exact ⟨ofPhysical sigma f hf hr C hC, physical_ofPhysical sigma f hf hr C hC⟩

/-- The usual source decay bound follows from the actual Banach norm. -/
theorem physical_abs_le_rpow {N : ℕ} (sigma : ℝ) (V : WeightedRadial N sigma)
    (x : Space N) : |physical sigma V x| ≤ ‖V‖ * (1 + ‖x‖) ^ (-sigma) := by
  have hx := div_le_div_of_nonneg_right ((V : Space N →ᵇ ℝ).norm_coe_le_norm x)
    (weight_pos sigma x).le
  change |(V : Space N →ᵇ ℝ) x / weight sigma x| ≤
    ‖(V : Space N →ᵇ ℝ)‖ * (1 + ‖x‖) ^ (-sigma)
  calc
    _ = |(V : Space N →ᵇ ℝ) x| / weight sigma x := by
      rw [abs_div, abs_of_pos (weight_pos sigma x)]
    _ ≤ ‖(V : Space N →ᵇ ℝ)‖ / weight sigma x := by
      simpa only [Real.norm_eq_abs] using hx
    _ = _ := by
      rw [weight, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), div_eq_mul_inv]

theorem physical_zero {N : ℕ} (sigma : ℝ) :
    physical (N := N) sigma (0 : WeightedRadial N sigma) = 0 := by
  funext x
  change 0 / weight sigma x = 0
  exact zero_div _

theorem physical_add {N : ℕ} (sigma : ℝ) (V W : WeightedRadial N sigma) :
    physical sigma (V + W) = physical sigma V + physical sigma W := by
  funext x
  change ((V : Space N →ᵇ ℝ) x + (W : Space N →ᵇ ℝ) x) / weight sigma x = _
  exact add_div _ _ _

theorem physical_smul {N : ℕ} (sigma : ℝ) (c : ℝ) (V : WeightedRadial N sigma) :
    physical sigma (c • V) = c • physical sigma V := by
  funext x
  change (c * (V : Space N →ᵇ ℝ) x) / weight sigma x = c * _
  exact mul_div_assoc _ _ _

end TfcTf000.NearNewtonSpace
end S04

section S05
/-!
# Exact differential identities in the existing Newton noncrossing proof

F032 translates G2 and the differential comparison part of G5. These identities
take genuine one-variable functions and explicit differential equations. They
do not construct the original potential, its inverse radius, endpoint limits,
or positivity/noncrossing. No original-ground uniqueness is asserted here.
-/

namespace TfcTf000.NewtonPohozaev

def amplitudePrimitive (p q s : ℝ) : ℝ :=
  (2 - p) / 2 * s ^ 2 + (q - p) / q * s ^ q

def radialJ (N : ℝ) (V w H K : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ N * (w r ^ 2 / 2 + H (V r)) - N * r ^ (N - 1) * w r * K (V r)

def levelY (N : ℝ) (r w H K : ℝ → ℝ) (t : ℝ) : ℝ :=
  r t * w t / 2 + r t * H t / w t - N * K t

theorem amplitudePrimitive_hasDerivAt {p q s : ℝ} (hs : 0 < s) (hq : q ≠ 0) :
    HasDerivAt (amplitudePrimitive p q)
      ((2 - p) * s + (q - p) * s ^ (q - 1)) s := by
  have h := (((hasDerivAt_id s).pow 2).const_mul ((2 - p) / 2)).add
    ((Real.hasDerivAt_rpow_const (x := s) (p := q) (Or.inl hs.ne')).const_mul ((q - p) / q))
  apply h.congr_deriv
  simp only [id_eq, pow_one, mul_one]
  field_simp [hq]
  <;> ring

/-- The lower primitive constant really vanishes at the proved jump value. -/
theorem amplitudePrimitive_zero_of_jump_power {p q L : ℝ}
    (hL : 0 < L) (hq : q ≠ 0) (hqp : q - p ≠ 0)
    (hjump : L ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    amplitudePrimitive p q L = 0 := by
  have hpow : L ^ q = L ^ (2 : ℕ) * L ^ (q - 2) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL]
    congr 1
    norm_num
  rw [amplitudePrimitive, hpow, hjump]
  field_simp [hq, hqp]
  <;> ring

theorem amplitudePrimitive_at_jumpValue {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    amplitudePrimitive p q (BoundaryScalar.jumpValue p q) = 0 := by
  have hq : 0 < q := by linarith
  have hbase : 0 < q * (p - 2) / (2 * (q - p)) := by positivity
  have hL : 0 < BoundaryScalar.jumpValue p q := Real.rpow_pos_of_pos hbase _
  apply amplitudePrimitive_zero_of_jump_power hL hq.ne' (sub_pos.mpr hpq).ne'
  unfold BoundaryScalar.jumpValue
  rw [← Real.rpow_mul hbase.le]
  have hq2 : q - 2 ≠ 0 := by linarith
  rw [one_div_mul_cancel hq2, Real.rpow_one]

/-- A genuine derivative of H/F, rather than an independent formal symbol K'. -/
theorem primitive_ratio_hasDerivAt {H F : ℝ → ℝ} {t Fp : ℝ}
    (hH : HasDerivAt H (F t) t) (hF : HasDerivAt F Fp t) (hnz : F t ≠ 0) :
    HasDerivAt (fun s => H s / F s) (1 - H t * Fp / (F t) ^ 2) t := by
  apply (hH.div hF hnz).congr_deriv
  field_simp [hnz]
  <;> ring

/-- Radial Pohozaev identity G2.3, with the actual ODE and primitive relation. -/
theorem radialJ_hasDerivAt {N x F Kp : ℝ} {V w H K : ℝ → ℝ}
    (hN : N ≠ 0) (hx : 0 < x)
    (hV : HasDerivAt V (-w x) x)
    (hw : HasDerivAt w (F - (N - 1) * w x / x) x)
    (hH : HasDerivAt H F (V x)) (hK : HasDerivAt K Kp (V x))
    (hHK : H (V x) = F * K (V x)) :
    HasDerivAt (radialJ N V w H K)
      (N * x ^ (N - 1) * (w x) ^ 2 * (Kp - (N - 2) / (2 * N))) x := by
  have hn := Real.hasDerivAt_rpow_const (x := x) (p := N) (Or.inl hx.ne')
  have hn1 := Real.hasDerivAt_rpow_const (x := x) (p := N - 1) (Or.inl hx.ne')
  have h := (hn.mul (((hw.pow 2).div_const 2).add (hH.comp x hV))).sub
    (((hn1.const_mul N).mul hw).mul (hK.comp x hV))
  apply h.congr_deriv
  have hp : x ^ N = x ^ (N - 1) * x := by
    calc
      _ = x ^ ((N - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hp1 : x ^ ((N - 1) - 1) = x ^ (N - 1) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, id_eq]
  norm_num only [Pi.pow_apply, Function.comp_apply]
  rw [hp, hp1, hHK]
  field_simp [hx.ne', hN]
  <;> ring

/-- The quotient representation of Y uses nonzero physical slope. -/
theorem radialJ_quotient {N x : ℝ} {V w H K : ℝ → ℝ}
    (hx : 0 < x) (hw : w x ≠ 0) :
    radialJ N V w H K x / (x ^ (N - 1) * w x) =
      x * w x / 2 + x * H (V x) / w x - N * K (V x) := by
  have hpow : x ^ N = x ^ (N - 1) * x := by
    calc
      _ = x ^ ((N - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  unfold radialJ
  rw [hpow]
  field_simp [hw, (Real.rpow_pos_of_pos hx (N - 1)).ne']
  <;> ring

/-- Inverse-level identity G2.4. Radius and slope obey their actual inverse ODE. -/
theorem levelY_hasDerivAt {N t F Kp : ℝ} {r w H K : ℝ → ℝ}
    (hN : N ≠ 0) (hr : r t ≠ 0) (hw : w t ≠ 0)
    (hdr : HasDerivAt r (-1 / w t) t)
    (hdw : HasDerivAt w ((N - 1) / r t - F / w t) t)
    (hdH : HasDerivAt H F t) (hdK : HasDerivAt K Kp t)
    (hHK : H t = F * K t) :
    HasDerivAt (levelY N r w H K)
      (-N * (Kp - (N - 2) / (2 * N)) + F / (w t) ^ 2 * levelY N r w H K t) t := by
  have h := (((hdr.mul hdw).div_const 2).add ((hdr.mul hdH).div hdw hw)).sub
    (hdK.const_mul N)
  apply h.congr_deriv
  unfold levelY
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  rw [hHK]
  field_simp [hN, hr, hw]
  <;> ring

/-- Subtracting two genuine Y equations retains the complete shared term. -/
theorem level_difference_hasDerivAt {Y1 Y2 : ℝ → ℝ} {N Phi F w1 w2 t : ℝ}
    (h1 : HasDerivAt Y1 (-N * Phi + F / w1 ^ 2 * Y1 t) t)
    (h2 : HasDerivAt Y2 (-N * Phi + F / w2 ^ 2 * Y2 t) t) :
    HasDerivAt (fun s => Y1 s - Y2 s)
      (F / w1 ^ 2 * (Y1 t - Y2 t) + F * Y2 t * (1 / w1 ^ 2 - 1 / w2 ^ 2)) t := by
  apply (h1.sub h2).congr_deriv
  ring

theorem compact_boundary_levelY {N beta R : ℝ} {r w H K : ℝ → ℝ}
    (hR : R ≠ 0) (hr : r beta = R) (hw : w beta = (N - 2) * beta / R)
    (hH : H beta = 0) (hK : K beta = 0) :
    levelY N r w H K beta = (N - 2) * beta / 2 := by
  simp only [levelY, hr, hw, hH, hK, mul_zero, zero_div, add_zero, sub_zero]
  field_simp [hR]
  <;> ring

end TfcTf000.NewtonPohozaev
end S05

section S06
/-!
# The first Newton integral-to-ODE consumer in G1

Claim TFC-F027, a supporting consumer of the existing all-dimensional Newton
proof, not the full TF-002 uniqueness theorem. The Gamma coefficient is exact.
The concrete one-dimensional representation in G1.2 has the stated flux
derivative and interior radial ODE. No initial-value uniqueness or shooting
conclusion is asserted. Equality of this representation with the original
N-dimensional convolution requires the separately proved spherical shell theorem.

Only pointwise density continuity at the interior point is used for the ODE.
No global density continuity, boundary reaction Lipschitz condition, or absence
of a compact-support jump is assumed. The flux function is continuous even
when the density jumps. The original-ground proofs of the stated radial
integrability hypotheses remain source obligations.
-/


open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.NewtonRadial

/-- The explicit Gamma expression for the angular factor used in G1. A
surface-measure identification is not asserted merely by this definition. -/
def angularFactor (N : ℕ) : ℝ :=
  2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)

theorem angularFactor_pos {N : ℕ} (hN : 3 ≤ N) : 0 < angularFactor N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (half_pos hNr))

/-- The literal source coefficient at alpha=2, with no arbitrary multiplier. -/
theorem rieszConstant_eq_newton {N : ℕ} (hN : 3 ≤ N) :
    rieszConstant N 2 = 1 / (((N : ℝ) - 2) * angularFactor N) := by
  have hNr : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have hx : 0 < ((N : ℝ) - 2) / 2 := by linarith
  have hg : 0 < Real.Gamma (((N : ℝ) - 2) / 2) := Real.Gamma_pos_of_pos hx
  have hp : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have he : ((N : ℝ) - 2) / 2 + 1 = (N : ℝ) / 2 := by ring
  have hgamma : Real.Gamma ((N : ℝ) / 2) =
      (((N : ℝ) - 2) / 2) * Real.Gamma (((N : ℝ) - 2) / 2) := by
    simpa only [he] using Real.Gamma_add_one hx.ne'
  simp only [rieszConstant, angularFactor, Real.rpow_two]
  norm_num only [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, pow_two, mul_one]
  rw [hgamma]
  field_simp [hp.ne', hg.ne', hx.ne', (sub_pos.mpr hNr).ne'] <;> ring

theorem rieszKernel_eq_newton {N : ℕ} (hN : 3 ≤ N) {x : Space N} (hx : x ≠ 0) :
    rieszKernel N 2 x = ‖x‖ ^ (2 - (N : ℝ)) /
      (((N : ℝ) - 2) * angularFactor N) := by
  rw [rieszKernel_eq_of_ne_zero N 2 hx, rieszConstant_eq_newton hN]
  ring

def radialMass (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, s ^ ((N : ℝ) - 1) * rho s

def radialTail (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Ioi r, s * rho s

/-- The exact one-dimensional Newton representation G1.2. It is not defined
to be the original convolution; the angular/polar bridge remains separate. -/
def radialPotential (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r ^ (2 - (N : ℝ)) * radialMass N rho r + radialTail rho r) / ((N : ℝ) - 2)

def radialSlope (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  -radialMass N rho r * r ^ (1 - (N : ℝ))

private theorem intervalIntegrable_of_positive_tail {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable f volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
    (hf.mono_set Ioc_subset_Ioi_self)

/-- The flux is continuous across a density jump; this does not claim a
second derivative of the potential through that jump. -/
theorem radialMass_continuousAt {N : ℕ} {rho : ℝ → ℝ}
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) : ContinuousAt (radialMass N rho) r := by
  let g : ℝ → ℝ := (Ioi 0).indicator (fun s => s ^ ((N : ℝ) - 1) * rho s)
  have hg : Integrable g := hi.integrable_indicator measurableSet_Ioi
  apply (hg.continuous_primitive 0).continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  change (∫ s in (0 : ℝ)..t, s ^ ((N : ℝ) - 1) * rho s) = ∫ s in (0 : ℝ)..t, g s
  apply intervalIntegral.integral_congr_ae
  exact Eventually.of_forall (fun s hs => by
    have hs' : s ∈ Ioc (0 : ℝ) t := by simpa only [uIoc_of_le ht0.le] using hs
    have hs0 : s ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hs'.1
    simp only [g, indicator_of_mem hs0])

theorem radialSlope_continuousAt {N : ℕ} {rho : ℝ → ℝ}
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) : ContinuousAt (radialSlope N rho) r :=
  (radialMass_continuousAt hi hr).neg.mul
    (continuousAt_id.rpow_const (Or.inl hr.ne'))

theorem radialSlope_eq_quotient {N : ℕ} {rho : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    radialSlope N rho r = -radialMass N rho r / r ^ ((N : ℝ) - 1) := by
  have he : 1 - (N : ℝ) = -((N : ℝ) - 1) := by ring
  rw [radialSlope, he, Real.rpow_neg hr.le, div_eq_mul_inv]

theorem radialMass_hasDerivAt {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialMass N rho) (r ^ ((N : ℝ) - 1) * rho r) r := by
  have hwmeas : Measurable (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) :=
    (measurable_id.pow measurable_const).mul hmeas
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_positive_tail hi hr)
    hwmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousAt_id.rpow_const (Or.inl hr.ne')).mul hcont)

theorem radialTail_hasDerivAt {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hi : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialTail rho) (-(r * rho r)) r := by
  have hm : Measurable (fun s : ℝ => s * rho s) := measurable_id.mul hmeas
  have hd := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_positive_tail hi hr)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter (continuousAt_id.mul hcont)
  have hdt : HasDerivAt
      (fun t => (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s)
      (-(r * rho r)) r := by
    have hsub :=
      (hasDerivAt_const r (∫ s in Ioi (0 : ℝ), s * rho s)).sub hd
    change HasDerivAt
      (fun t => (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s)
      (0 - r * rho r) r at hsub
    simpa only [zero_sub] using hsub
  apply hdt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hid := intervalIntegral.integral_Ioi_sub_Ioi hi ht0.le
  change (∫ s in Ioi t, s * rho s) =
    (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s
  linarith only [hid]

/-- Actual differentiation of G1.2, including cancellation of the local
density terms. The derivative is the integrated source mass, not a premise. -/
theorem radialPotential_hasDerivAt {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialPotential N rho) (radialSlope N rho r) r := by
  have hNr : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have he : (2 - (N : ℝ)) - 1 = 1 - (N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (2 - (N : ℝ)))
      ((2 - (N : ℝ)) * r ^ (1 - (N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 2 - (N : ℝ)) (Or.inl hr.ne')
  have hcancel : r ^ (2 - (N : ℝ)) * r ^ ((N : ℝ) - 1) = r := by
    rw [← Real.rpow_add hr]
    have he' : (2 - (N : ℝ)) + ((N : ℝ) - 1) = 1 := by ring
    rw [he', Real.rpow_one]
  have hd := ((hp.mul (radialMass_hasDerivAt hmeas hmass hr hcont)).add
    (radialTail_hasDerivAt hmeas htail hr hcont)).div_const ((N : ℝ) - 2)
  apply hd.congr_deriv
  change (((2 - (N : ℝ)) * r ^ (1 - (N : ℝ))) * radialMass N rho r +
      r ^ (2 - (N : ℝ)) * (r ^ ((N : ℝ) - 1) * rho r) - r * rho r) / ((N : ℝ) - 2) =
    -radialMass N rho r * r ^ (1 - (N : ℝ))
  rw [← mul_assoc (r ^ (2 - (N : ℝ))), hcancel]
  field_simp [(sub_pos.mpr hNr).ne'] <;> ring

/-- The source's radial ODE G1.3 at an interior density-continuity point.
The density value at a compact-support jump is not used as an interior limit. -/
theorem radialSlope_hasDerivAt {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialSlope N rho)
      (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) r := by
  have he : (1 - (N : ℝ)) - 1 = -(N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (1 - (N : ℝ)))
      ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 1 - (N : ℝ)) (Or.inl hr.ne')
  have hcancel : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr]
    have he' : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
    rw [he', Real.rpow_zero]
  have hcd : r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) = rho r := by
    calc
      _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * rho r := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hdiv : r ^ (1 - (N : ℝ)) / r = r ^ (-(N : ℝ)) := by
    calc
      _ = r ^ ((1 - (N : ℝ)) - 1) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub hr (1 - (N : ℝ)) 1).symm
      _ = _ := by rw [he]
  apply ((radialMass_hasDerivAt hmeas hmass hr hcont).neg.mul hp).congr_deriv
  change -(r ^ ((N : ℝ) - 1) * rho r) * r ^ (1 - (N : ℝ)) +
      (-radialMass N rho r) * ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) =
    -((N : ℝ) - 1) / r * (-radialMass N rho r * r ^ (1 - (N : ℝ))) - rho r
  calc
    _ = -(r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) +
        radialMass N rho r * ((1 - (N : ℝ)) * r ^ (-(N : ℝ)))) := by ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * r ^ (-(N : ℝ)) := by rw [hcd]; ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * (r ^ (1 - (N : ℝ)) / r) := by rw [hdiv]
    _ = _ := by simp only [div_eq_mul_inv]; ring

theorem radial_ode {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    deriv (radialSlope N rho) r + ((N : ℝ) - 1) / r * radialSlope N rho r + rho r = 0 := by
  rw [(radialSlope_hasDerivAt hmeas hmass hr hcont).deriv]
  ring

theorem radialPotential_deriv {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    deriv (radialPotential N rho) r = -radialMass N rho r / r ^ ((N : ℝ) - 1) := by
  rw [(radialPotential_hasDerivAt hN hmeas hmass htail hr hcont).deriv,
    radialSlope_eq_quotient hr]

end TfcTf000.NewtonRadial
end S06

section S07
/-!
# Actual original ground density continuity and its positive origin limit

This is the all-regime original consumer of the proved canonical branch
selection. The existence statements construct genuine representatives, not
regularity hypotheses. For p<2 radius one is just a local neighborhood, never
a support assertion. For p>=2 the radius is the actual support radius.
No value or bound is requested for the weak radial witness at radius zero.
No Newton kernel calculation or center differentiation is performed here.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.OriginalPositiveInverse

open RadialBoundary BoundaryScalar

/-- The genuine canonical representative is continuous and positive at the
center, with exact weak radial values on a positive-radius neighborhood. -/
theorem ground_canonical_positive_core {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ v : Profile params.N, ∃ R : ℝ, 0 < R ∧
      u =ᵐ[lebesgue params.N] v ∧ ContinuousAt v 0 ∧
      (∀ x, ‖x‖ < R → 0 < v x) ∧
      (∀ x, 0 < ‖x‖ → ‖x‖ < R → w.radial ‖x‖ = v x) := by
  classical
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hc := ground_canonical_p_lt_two w hu hp2
    refine ⟨positiveGroundRepresentative params u, 1, zero_lt_one, hc.1,
      hc.2.1.continuousAt, fun x _ => hc.2.2.1 x, ?_⟩
    intro x hx _
    exact ground_radial_inverse_p_lt_two w hu hp2 hx
  · have hs := ground_support_p_eq_two w hu hp2
    have hc := ground_canonical_p_eq_two w hu hp2
    refine ⟨quadraticGroundRepresentative (params := params) w, w.supportRadius, hs.1,
      hc.1, hc.2.1.continuousAt, fun x hx => (hc.2.2.1 x).mpr hx, ?_⟩
    intro x hx hxR
    have hxb : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hxR
    rw [quadraticGroundRepresentative, Set.indicator_of_mem hxb]
    exact ground_radial_inverse_p_eq_two w hu hp2 hx hxR
  · have hp := hu.isAdmissible
    have hR := w.supportRadius_pos hp hu.isSolution hp2
    have hc := ground_canonical_p_gt_two w hu hp2
    have hzero : (0 : Space params.N) ∈ Metric.ball (0 : Space params.N) w.supportRadius :=
      Metric.mem_ball_self hR
    refine ⟨jumpGroundRepresentative (params := params) w, w.supportRadius, hR, hc.1,
      hc.2.1.continuousAt (Metric.isOpen_ball.mem_nhds hzero), ?_, ?_⟩
    · intro x hx
      exact (Endpoint.jumpValue_pos hp2 hp.q_gt_p).trans_le (hc.2.2.1 x hx)
    · intro x hx hxR
      have hxb : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right] using hxR
      rw [jumpGroundRepresentative, Set.indicator_of_mem hxb]
      exact ground_radial_inverse_p_gt_two w hu hp2 hx hxR

/-- The original density has an actually integrable representative continuous
and positive at zero. Its values at every positive interior radius agree with
the original weak radial density. This pays the center analytic input without
strengthening the original solution or weak radial class. -/
theorem ground_canonical_density_at_origin {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ rho : Profile params.N, ∃ R : ℝ, 0 < R ∧
      absPow params.p u =ᵐ[lebesgue params.N] rho ∧
      Integrable rho (lebesgue params.N) ∧ ContinuousAt rho 0 ∧ 0 < rho 0 ∧
      (∀ x, 0 < ‖x‖ → ‖x‖ < R → rho x = |w.radial ‖x‖| ^ params.p) := by
  obtain ⟨v, R, hR, hae, hvC, hvpos, hvpoint⟩ := ground_canonical_positive_core w hu
  have hp := hu.isAdmissible
  have hrhoAE : absPow params.p u =ᵐ[lebesgue params.N] absPow params.p v := by
    filter_upwards [hae] with x hx
    exact congrArg (fun s : ℝ => |s| ^ params.p) hx
  have hrhoC : ContinuousAt (absPow params.p v) 0 :=
    hvC.abs.rpow_const (Or.inr hp.p_pos.le)
  have hv0 := hvpos 0 (by simpa only [norm_zero] using hR)
  refine ⟨absPow params.p v, R, hR, hrhoAE,
    (hu.isSolution.density_integrable hp).congr hrhoAE, hrhoC,
    Real.rpow_pos_of_pos (abs_pos.mpr hv0.ne') _, ?_⟩
  intro x hx hxR
  change |v x| ^ params.p = |w.radial ‖x‖| ^ params.p
  rw [← hvpoint x hx hxR]

/-- The actual weak radial density has a finite positive right limit at zero;
its arbitrarily assigned zero-radius value is never used. This is an original
ground consumer, not an assumed origin value in a Newton theorem. -/
theorem ground_radial_density_origin {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨rho, R, hR, _, _, hC, hpos, hpoint⟩ := ground_canonical_density_at_origin w hu
  letI : Nonempty (Fin params.N) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hu.isAdmissible.1⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space params.N) (show (0 : ℝ) ≤ 1 by norm_num)
  have hrayC : Continuous (fun r : ℝ => r • e) := by fun_prop
  have hray : Tendsto (fun r : ℝ => r • e) (𝓝[>] 0) (𝓝 (0 : Space params.N)) := by
    simpa only [zero_smul] using (hrayC.tendsto 0).mono_left nhdsWithin_le_nhds
  have hT : Tendsto (fun r : ℝ => rho (r • e)) (𝓝[>] 0) (𝓝 (rho 0)) :=
    hC.tendsto.comp hray
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R :=
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds
  refine ⟨rho 0, hpos, ?_⟩
  apply hT.congr'
  filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hrR
  have hr0 : 0 < r := Set.mem_Ioi.mp hr
  have hnorm : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, he, abs_of_pos hr0, mul_one]
  simpa only [hnorm] using hpoint (r • e) (by rwa [hnorm]) (by rwa [hnorm])

end TfcTf000.OriginalPositiveInverse
end S07

section S08
/-!
# The literal all-radii original-ground symmetry interface

Claim TFC-F029, additive completion of the frozen weak positive-radius
symmetry chain. The existing original solution theorem supplies L-infinity
membership. A positive-volume inner strip transfers its finite essential
cap to every positive radius of the actual antitone weak representative.
Assigning that derived cap at radius zero yields the literal NNReal
antitone representative without changing the original profile off a null
set. No origin bound, radiality or extra regularity is an input to the
final original-ground consumer.

All preceding passed source files remain unchanged. Root owns promotion
and actual trust-zero checks; independent proof/fidelity acceptance is
separate from this author candidate.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.RadialBoundary

open ShellAverages

theorem WeakRadialWitness.radial_le_of_ae_bound {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) {M : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, u x ≤ M) {r : ℝ} (hr : 0 < r) :
    w.radial r ≤ M := by
  have hP : ∀ᵐ x ∂lebesgue N, u x = w.radial ‖x‖ ∧ u x ≤ M :=
    w.ae_eq.and hbound
  obtain ⟨x, hxstrip, hxeq, hxbound⟩ := exists_mem_innerStrip_of_ae hN hr
    (half_pos hr) (half_lt_self hr) hP
  have hx0 : 0 < ‖x‖ := by
    have hxlo : r - r / 2 < ‖x‖ := hxstrip.1
    linarith
  have hxr : ‖x‖ < r := hxstrip.2
  have hle : w.radial r ≤ w.radial ‖x‖ := w.antitone hx0 hr hxr.le
  rw [← hxeq] at hle
  exact hle.trans hxbound

theorem WeakRadialWitness.radialNonincreasingAtOrigin_of_ae_bound
    {N : ℕ} {u : Profile N} (w : WeakRadialWitness u) (hN : 1 ≤ N) {M : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, u x ≤ M) :
    RadialNonincreasingAtOrigin u := by
  classical
  let f : NNReal → ℝ := fun r => if r = 0 then M else w.radial (r : ℝ)
  have hf : Antitone f := by
    intro r s hrs
    by_cases hr : r = 0
    · by_cases hs : s = 0
      · simp only [f, hr, hs, if_pos rfl, le_refl]
      · have hs0 : (0 : ℝ) < (s : ℝ) := by
          exact_mod_cast (pos_iff_ne_zero.mpr hs : 0 < s)
        simpa only [f, hr, if_pos rfl, if_neg hs] using
          w.radial_le_of_ae_bound hN hbound hs0
    · have hr0 : (0 : ℝ) < (r : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr hr : 0 < r)
      have hspos : (0 : NNReal) < s := (pos_iff_ne_zero.mpr hr).trans_le hrs
      have hs : s ≠ 0 := hspos.ne'
      have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hspos
      simp only [f, if_neg hr, if_neg hs]
      exact w.antitone hr0 hs0 (by exact_mod_cast hrs)
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  refine ⟨f, hf, ?_⟩
  filter_upwards [w.ae_eq, hne] with x hx hxne
  have hxnorm : ‖x‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr hxne
  change u x = if ‖x‖₊ = 0 then M else w.radial (‖x‖₊ : ℝ)
  simpa only [if_neg hxnorm, coe_nnnorm] using hx

theorem WeakRadialWitness.radialNonincreasingAtOrigin_of_original_ground
    {params : Parameters} {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : RadialNonincreasingAtOrigin u := by
  have hess : eLpNormEssSup u (lebesgue params.N) < ⊤ := by
    have hm : MemLp u ∞ (lebesgue params.N) := hu.isSolution.memLp_top hu.isAdmissible
    simpa only [eLpNorm_exponent_top hm.aestronglyMeasurable] using hm.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hess
  have hbound : ∀ᵐ x ∂lebesgue params.N, u x ≤ (C : ℝ) := by
    filter_upwards [hC] with x hx
    have hxnorm : ‖u x‖ ≤ (C : ℝ) := by
      simpa only [coe_nnnorm] using (NNReal.coe_le_coe.mpr hx)
    exact (le_abs_self (u x)).trans (by simpa only [Real.norm_eq_abs] using hxnorm)
  exact w.radialNonincreasingAtOrigin_of_ae_bound hu.isAdmissible.1 hbound

end TfcTf000.RadialBoundary

namespace TfcTf000.OriginalSymmetry

open RadialBoundary

/-- The exact frozen U-SYMMETRY predicate, with the original ground input and
all real own-P competitors retained. The radius-zero cap is proved above. -/
theorem everyGroundStateHasRadialTranslation (params : Parameters) :
    EveryGroundStateHasRadialTranslation params := by
  intro u hu
  obtain ⟨v, hv, htrans, hw⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨w⟩ := hw
  obtain ⟨f, hf, hfae⟩ := w.radialNonincreasingAtOrigin_of_original_ground hv
  obtain ⟨a, ha⟩ := htrans
  have hshift : translate (-a) u =ᵐ[lebesgue params.N] v := by
    simpa only [translate_neg_translate] using translate_ae_eq (-a) ha
  exact ⟨-a, f, hf, hshift.trans hfae⟩

end TfcTf000.OriginalSymmetry
end S08
