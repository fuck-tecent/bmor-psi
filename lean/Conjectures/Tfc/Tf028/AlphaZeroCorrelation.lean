import Conjectures.Tfc.Tf000.Representatives
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
