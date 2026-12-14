import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf028.CriticalLogNearForm
import Conjectures.Tfc.Tf028.CriticalLogRoots
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Literal raw Riesz energy and its actual near/far first-order split

F045 / TF028, Sections 1--3. The Gamma coefficient is separated by an
actual pointwise identity. Positive dimension pays the true product
null diagonal; the origin value is not an extra assumption. Full-class
square-root legality and universal original interaction finiteness pay
raw pair integrability. Near and far first-order terms are genuinely
integrable, and the literal source J_e=(E_e-1)/e is identified by Fubini
and linearity. The prelimit far bound gives no limiting log-moment or
uniform far domination. No optimizer or original state is supplied.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance

/-- The original unnormalized positive-distance power, with a null-origin value. -/
def rawRieszKernel (N : ℕ) (epsilon : ℝ) : Profile N :=
  fun z => if z = 0 then 0 else ‖z‖ ^ (-epsilon)

def rawDensityEnergy {N : ℕ} (epsilon : ℝ) (rho : Profile N) : ℝ :=
  AlphaZero.pairEnergy (rawRieszKernel N epsilon) rho rho

def nearDifferenceEnergy {N : ℕ} (epsilon : ℝ) (rho : Profile N) : ℝ :=
  AlphaZero.pairEnergy (nearDifferenceKernel N epsilon) rho rho

def farDifferenceEnergy {N : ℕ} (epsilon : ℝ) (rho : Profile N) : ℝ :=
  AlphaZero.pairEnergy (farDifferenceKernel N epsilon) rho rho

def firstOrderEnergy {N : ℕ} (epsilon : ℝ) (rho : Profile N) : ℝ :=
  (rawDensityEnergy epsilon rho - 1) / epsilon

theorem rawRieszKernel_measurable (N : ℕ) (epsilon : ℝ) :
    Measurable (rawRieszKernel N epsilon) :=
  Measurable.ite (measurableSet_singleton (0 : Space N)) measurable_const
    (measurable_norm.pow measurable_const)

theorem rawRieszKernel_nonneg (N : ℕ) (epsilon : ℝ) (z : Space N) :
    0 ≤ rawRieszKernel N epsilon z := by
  by_cases hz : z = 0
  · simp only [rawRieszKernel, if_pos hz, le_refl]
  · simp only [rawRieszKernel, if_neg hz]
    exact Real.rpow_nonneg (norm_nonneg z) _

/-- The literal original Gamma factor is retained at alpha=N-epsilon. -/
theorem rieszKernel_eq_gamma_raw (N : ℕ) (epsilon : ℝ) (z : Space N) :
    rieszKernel N ((N : ℝ) - epsilon) z =
      rieszConstant N ((N : ℝ) - epsilon) * rawRieszKernel N epsilon z := by
  by_cases hz : z = 0
  · subst z
    simp only [rieszKernel_zero, rawRieszKernel, if_true, mul_zero]
  · rw [rieszKernel_eq_of_ne_zero N ((N : ℝ) - epsilon) hz]
    simp only [rawRieszKernel, if_neg hz]
    have hexp : ((N : ℝ) - epsilon) - (N : ℝ) = -epsilon := by ring
    rw [hexp]

/-- Genuine positive-dimensional Lebesgue nullity, before changing any pair value. -/
theorem pair_difference_ne_zero_ae {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)), z.1 - z.2 ≠ 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hzero : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  exact (quasiMeasurePreserving_sub (lebesgue N) (lebesgue N)).ae hzero

/-- The exact source split is used only off the actual null diagonal. -/
theorem rawRieszKernel_difference_identity (N : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    {z : Space N} (hz : z ≠ 0) :
    rawRieszKernel N epsilon z =
      1 + epsilon * (nearDifferenceKernel N epsilon z - farDifferenceKernel N epsilon z) := by
  by_cases hB : z ∈ Metric.ball (0 : Space N) 1
  · have hnear : z ∈ (Metric.ball (0 : Space N) 1) \ {0} :=
      ⟨hB, by simpa only [mem_singleton_iff] using hz⟩
    have hfar : z ∉ (Metric.ball (0 : Space N) 1)ᶜ := by simpa only [mem_compl_iff, not_not] using hB
    simp only [rawRieszKernel, if_neg hz, nearDifferenceKernel, indicator_of_mem hnear,
      farDifferenceKernel, indicator_of_notMem hfar, sub_zero]
    field_simp [he.ne'] <;> ring
  · have hnear : z ∉ (Metric.ball (0 : Space N) 1) \ {0} := fun hx => hB hx.1
    have hfar : z ∈ (Metric.ball (0 : Space N) 1)ᶜ := hB
    simp only [rawRieszKernel, if_neg hz, nearDifferenceKernel, indicator_of_notMem hnear,
      farDifferenceKernel, indicator_of_mem hfar, zero_sub]
    field_simp [he.ne'] <;> ring

/-- Finite prelimit far cost uses only L1; it assumes no logarithmic moment. -/
theorem farDifferenceKernel_norm_le (N : ℕ) {epsilon : ℝ} (he : 0 < epsilon) (z : Space N) :
    ‖farDifferenceKernel N epsilon z‖ ≤ epsilon⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (farDifferenceKernel_nonneg N he z)]
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · simp only [farDifferenceKernel, indicator_of_mem hz]
    calc
      _ ≤ (1 : ℝ) / epsilon :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (norm_nonneg z) (-epsilon)]) he.le
      _ = _ := one_div _
  · simp only [farDifferenceKernel, indicator_of_notMem hz]
    exact inv_nonneg.mpr he.le

theorem DensityClass.farDifference_pair_integrable {N : ℕ} {beta epsilon : ℝ}
    (he : 0 < epsilon) {rho : Profile N} (hrho : DensityClass N beta rho) :
    Integrable (AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) rho rho)
      ((lebesgue N).prod (lebesgue N)) :=
  AlphaZero.pairIntegrable_L1_bounded (memLp_one_iff_integrable.mp hrho.memLp_one)
    (farDifferenceKernel_measurable N epsilon) (inv_nonneg.mpr he.le)
    (fun z => by simpa only [Real.norm_eq_abs] using farDifferenceKernel_norm_le N he z)

/-- The original small-epsilon window pays the actual near Lt input. -/
theorem DensityClass.nearDifference_pair_integrable {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ))
    {rho : Profile N} (hrho : DensityClass N beta rho) :
    Integrable (AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) rho rho)
      ((lebesgue N).prod (lebesgue N)) :=
  pair_integrable_of_one_beta hb hrho.memLp_one hrho.memLp_beta hrho.memLp_one hrho.memLp_beta
    (nearDifferenceKernel_memLp hN he he le_rfl
      (zero_lt_one.trans (dualExponent_gt_one hb)) hedual)

/-- Raw pairing is genuinely finite by the original root/domain bridge. -/
theorem DensityClass.raw_pair_integrable {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon) (heN : epsilon < (N : ℝ))
    (hedual : epsilon * dualExponent beta < (N : ℝ))
    {rho : Profile N} (hrho : DensityClass N beta rho) :
    Integrable (AlphaZero.pairIntegrand (rawRieszKernel N epsilon) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hparams := p2_parameters_admissible hN hb he heN hedual
  have hbeq : (2 * beta) / 2 = beta := by ring
  have hrho' : DensityClass N ((2 * beta) / 2) rho := by simpa only [hbeq] using hrho
  have hi := hrho'.riesz_pair_integrable hparams
  have hGamma : 0 < rieszConstant N ((N : ℝ) - epsilon) :=
    rieszConstant_pos (sub_pos.mpr heN) (sub_lt_self _ he)
  apply (hi.const_mul (rieszConstant N ((N : ℝ) - epsilon))⁻¹).congr
  apply Eventually.of_forall
  intro z
  simp only [AlphaZero.pairIntegrand, rieszKernel_eq_gamma_raw]
  field_simp [hGamma.ne'] <;> ring

/-- The actual original interaction, not an abstract C/D energy, identifies the raw density energy. -/
theorem DensityClass.root_interaction_eq_gamma_raw {N : ℕ} {q epsilon : ℝ}
    (hparams : (AlphaZero.zeroParameters N 2 q ((N : ℝ) - epsilon)).IsAdmissible)
    {rho : Profile N} (hrho : DensityClass N (q / 2) rho) :
    interaction (AlphaZero.zeroParameters N 2 q ((N : ℝ) - epsilon)) (densityRoot rho) =
      rieszConstant N ((N : ℝ) - epsilon) * rawDensityEnergy epsilon rho := by
  rw [hrho.root_interaction_eq_pair hparams]
  calc
    _ = ∫ z, rieszConstant N ((N : ℝ) - epsilon) *
        AlphaZero.pairIntegrand (rawRieszKernel N epsilon) rho rho z
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simp only [AlphaZero.pairIntegrand, rieszKernel_eq_gamma_raw]
        ring
    _ = _ := integral_const_mul _ _

/-- Positivity is inherited from the actual original nonzero-root theorem. -/
theorem DensityClass.rawDensityEnergy_pos {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon) (heN : epsilon < (N : ℝ))
    (hedual : epsilon * dualExponent beta < (N : ℝ))
    {rho : Profile N} (hrho : DensityClass N beta rho) : 0 < rawDensityEnergy epsilon rho := by
  have hparams := p2_parameters_admissible hN hb he heN hedual
  have hbeq : (2 * beta) / 2 = beta := by ring
  have hrho' : DensityClass N ((2 * beta) / 2) rho := by simpa only [hbeq] using hrho
  have hpos := (hrho'.root_admissible ((N : ℝ) - epsilon)).interaction_pos hparams hrho'.root_nonzero
  rw [hrho'.root_interaction_eq_gamma_raw hparams] at hpos
  have hGamma : 0 < rieszConstant N ((N : ℝ) - epsilon) :=
    rieszConstant_pos (sub_pos.mpr heN) (sub_lt_self _ he)
  by_contra hnot
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hGamma.le (le_of_not_gt hnot))) hpos

/-- Exact integral identity from the genuine null-diagonal statement and finite terms. -/
theorem DensityClass.rawDensityEnergy_split {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon) (hedual : epsilon * dualExponent beta < (N : ℝ))
    {rho : Profile N} (hrho : DensityClass N beta rho) :
    rawDensityEnergy epsilon rho =
      1 + epsilon * (nearDifferenceEnergy epsilon rho - farDifferenceEnergy epsilon rho) := by
  have hn := hrho.nearDifference_pair_integrable hN hb he hedual
  have hf := hrho.farDifference_pair_integrable he
  have hm := memLp_one_iff_integrable.mp hrho.memLp_one
  have hconst := hm.mul_prod hm
  have heq : AlphaZero.pairIntegrand (rawRieszKernel N epsilon) rho rho =ᵐ[
      (lebesgue N).prod (lebesgue N)]
      (fun z => rho z.1 * rho z.2 + epsilon *
        (AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) rho rho z -
          AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) rho rho z)) := by
    filter_upwards [pair_difference_ne_zero_ae hN] with z hz
    simp only [AlphaZero.pairIntegrand, rawRieszKernel_difference_identity N he hz]
    ring
  calc
    _ = ∫ z, rho z.1 * rho z.2 + epsilon *
        (AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) rho rho z -
          AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) rho rho z)
        ∂((lebesgue N).prod (lebesgue N)) := integral_congr_ae heq
    _ = (∫ z, rho z.1 * rho z.2 ∂((lebesgue N).prod (lebesgue N))) + epsilon *
        (nearDifferenceEnergy epsilon rho - farDifferenceEnergy epsilon rho) := by
      have hsub : Integrable (fun z : Space N × Space N =>
          AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) rho rho z -
            AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) rho rho z)
          ((lebesgue N).prod (lebesgue N)) :=
        (hn.sub hf).congr (Eventually.of_forall fun z => rfl)
      have hscaled : Integrable (fun z : Space N × Space N => epsilon *
          (AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) rho rho z -
            AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) rho rho z))
          ((lebesgue N).prod (lebesgue N)) := hsub.const_mul epsilon
      have hsubint : (∫ z, AlphaZero.pairIntegrand (nearDifferenceKernel N epsilon) rho rho z -
          AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) rho rho z
          ∂((lebesgue N).prod (lebesgue N))) =
          nearDifferenceEnergy epsilon rho - farDifferenceEnergy epsilon rho := by
        simpa only [Pi.sub_apply, nearDifferenceEnergy, farDifferenceEnergy,
          AlphaZero.pairEnergy] using integral_sub hn hf
      rw [integral_add hconst hscaled, integral_const_mul, hsubint]
    _ = _ := by
      rw [integral_prod_mul, hrho.mass, one_mul]

theorem DensityClass.firstOrderEnergy_identity {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon) (hedual : epsilon * dualExponent beta < (N : ℝ))
    {rho : Profile N} (hrho : DensityClass N beta rho) :
    firstOrderEnergy epsilon rho =
      nearDifferenceEnergy epsilon rho - farDifferenceEnergy epsilon rho := by
  rw [firstOrderEnergy, hrho.rawDensityEnergy_split hN hb he hedual]
  field_simp [he.ne'] <;> ring

end TfcTf000.CriticalLog
