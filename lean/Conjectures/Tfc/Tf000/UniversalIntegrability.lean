import Conjectures.Tfc.Tf000.LocalIntegrability
import Conjectures.Tfc.Tf000.KernelIntegrability
import Conjectures.Tfc.Tf000.YoungEnergy
import Conjectures.Tfc.Tf000.RieszSplitLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Universal original-domain interaction integrability

Claim TfcTf000-F014.  This file keeps the frozen Gamma-normalized Riesz kernel,
canonical Euclidean Lebesgue measure and full real L2 / Lq class.  In particular,
the bare potential is treated independently of whether the profile vanishes at
its evaluation point.  The countable-ball consumer below never cancels density.

The final original-domain consumer is assembled from the separately authored
mixed Young product criterion and near/far Riesz Lp inputs.  No additional
regularity, sign, support, mass or interaction-finiteness premise is added to
the original admissible class.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000

/-- A test density equal to one on a finite-radius Euclidean ball. -/
def ballIndicator (N : ℕ) (R : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) R).indicator (fun _ => (1 : ℝ))

/-- Ball indicators belong to every Lp space; no global finite-measure
assumption is used for the Euclidean ambient space. -/
theorem ballIndicator_memLp (N : ℕ) (s : ℝ≥0∞) (R : ℝ) :
    MemLp (ballIndicator N R) s (lebesgue N) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    unfold lebesgue
    infer_instance
  exact memLp_indicator_const (μ := lebesgue N) (s := Metric.ball (0 : Space N) R)
    s measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_ne_top)

/-- Product integrability tested against countably many ball indicators gives
bare row integrability on all of Euclidean space up to one null set.  In
particular, this argument covers points where a separate profile density is
zero. -/
theorem ae_integrable_kernel_rows_of_ball_products {N : ℕ}
    {K rho : Profile N}
    (hprod : ∀ n : ℕ,
      Integrable (fun z : Space N × Space N =>
        ballIndicator N (n : ℝ) z.1 * (K (z.1 - z.2) * rho z.2))
        ((lebesgue N).prod (lebesgue N))) :
    ∀ᵐ x ∂lebesgue N, Integrable (fun y => K (x - y) * rho y) (lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hrows : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      Integrable (fun y => ballIndicator N (n : ℝ) x * (K (x - y) * rho y))
        (lebesgue N) :=
    ae_all_iff.2 (fun n => (hprod n).prod_right_ae)
  filter_upwards [hrows] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hxb : x ∈ Metric.ball (0 : Space N) (n : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hn
  simpa only [ballIndicator, Set.indicator_of_mem hxb, one_mul] using hx n

/-- A genuinely integrable Coulomb product gives the original outer
potential-times-density integrability by actual Fubini row integration. -/
theorem outer_integrable_of_coulomb_integrable {params : Parameters}
    {u : Profile params.N}
    (hprod : Integrable (fun z : Space params.N × Space params.N =>
      absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
      ((lebesgue params.N).prod (lebesgue params.N))) :
    Integrable (fun x => potential params u x * absPow params.p u x)
      (lebesgue params.N) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  apply hprod.integral_prod_left.congr
  exact Filter.Eventually.of_forall (fun x => by
    change (∫ y, absPow params.p u x *
      (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
      ∂lebesgue params.N) = potential params u x * absPow params.p u x
    rw [integral_const_mul]
    exact mul_comm _ _)

/-- The original Coulomb functional equals its finite two-point integral once
the literal two-point integrand has been proved integrable. -/
theorem interaction_eq_coulomb_of_integrable {params : Parameters}
    {u : Profile params.N}
    (hprod : Integrable (fun z : Space params.N × Space params.N =>
      absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
      ((lebesgue params.N).prod (lebesgue params.N))) :
    interaction params u =
      ∫ z : Space params.N × Space params.N,
        absPow params.p u z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  rw [integral_prod _ hprod]
  unfold interaction
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change potential params u x * absPow params.p u x =
      ∫ y, absPow params.p u x *
        (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
        ∂lebesgue params.N
    rw [integral_const_mul]
    exact mul_comm _ _)

/-- Add the two actual mixed products and use the literal kernel split. -/
private theorem riesz_product_integrable_of_split {params : Parameters}
    {f g : Profile params.N}
    (hn : Integrable (fun z : Space params.N × Space params.N =>
      f z.1 * rieszNearKernel params.N params.alpha (z.1 - z.2) * g z.2)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hf : Integrable (fun z : Space params.N × Space params.N =>
      f z.1 * rieszFarKernel params.N params.alpha (z.1 - z.2) * g z.2)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    Integrable (fun z : Space params.N × Space params.N =>
      f z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * g z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  apply (hn.add hf).congr
  filter_upwards [] with z
  change f z.1 * rieszNearKernel params.N params.alpha (z.1 - z.2) * g z.2 +
      f z.1 * rieszFarKernel params.N params.alpha (z.1 - z.2) * g z.2 =
    f z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * g z.2)
  rw [rieszKernel_eq_near_add_far]
  ring

/-- Every real original L2 / Lq profile has a finite literal double Coulomb
integral, by the two proven kernel/density Lp packages and mixed Young. -/
theorem AdmissibleFunction.coulomb_integrable {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) :
    Integrable (fun z : Space params.N × Space params.N =>
      absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := hu.exists_riesz_split_memLp hp
  rcases hn with ⟨hn1, hn2, htn, hbn, hdn, hkn⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hdf, hkf⟩
  exact riesz_product_integrable_of_split (params := params)
    (YoungEnergy.self_energy_integrable hn1 hn2 (lt_trans zero_lt_one htn) hbn hdn hkn)
    (YoungEnergy.self_energy_integrable hf1 hf2 (lt_trans zero_lt_one htf) hbf hdf hkf)

/-- The same original assumptions pay all ball-test mixed products.  The
test factor is independent of the profile and equals one on its ball. -/
theorem AdmissibleFunction.ball_riesz_product_integrable {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) (R : ℝ) :
    Integrable (fun z : Space params.N × Space params.N =>
      ballIndicator params.N R z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := hu.exists_riesz_split_memLp hp
  rcases hn with ⟨hn1, hn2, htn, hbn, hdn, hkn⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hdf, hkf⟩
  exact riesz_product_integrable_of_split (params := params)
    (YoungEnergy.trilinear_integrable hn1 hn2 (lt_trans zero_lt_one htn) hbn
      (ballIndicator_memLp params.N (ENNReal.ofReal rn) R) hdn hkn)
    (YoungEnergy.trilinear_integrable hf1 hf2 (lt_trans zero_lt_one htf) hbf
      (ballIndicator_memLp params.N (ENNReal.ofReal rf) R) hdf hkf)

/-- Bare Riesz potential integrability almost everywhere for every real
original profile, including its zero-density set. -/
theorem AdmissibleFunction.potential_integrable_ae {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) :
    ∀ᵐ x ∂lebesgue params.N,
      Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
        absPow params.p u y) (lebesgue params.N) :=
  ae_integrable_kernel_rows_of_ball_products
    (fun n => hu.ball_riesz_product_integrable hp (n : ℝ))

/-- The original outer integrand is finite on the whole admissible domain. -/
theorem AdmissibleFunction.outer_integrable {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) :
    Integrable (fun x => potential params u x * absPow params.p u x)
      (lebesgue params.N) :=
  outer_integrable_of_coulomb_integrable (params := params) (hu.coulomb_integrable hp)

/-- Exact original well-definedness, derived rather than inserted as a premise. -/
theorem AdmissibleFunction.interactionWellDefined {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) : InteractionWellDefined params u :=
  ⟨hu.potential_integrable_ae hp, hu.outer_integrable hp⟩

/-- Discharge the frozen universal proposition for all admissible dimensions,
strict parameters and real L2 / Lq profiles. -/
theorem admissibleInteractionFiniteness : AdmissibleInteractionFiniteness := by
  intro params hp u hu
  exact hu.interactionWellDefined hp

/-- Finite double-integral interpretation of the original interaction on
every admissible real profile, preserving the literal kernel normalization. -/
theorem AdmissibleFunction.interaction_eq_coulomb {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) :
    interaction params u =
      ∫ z : Space params.N × Space params.N,
        absPow params.p u z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2)
        ∂((lebesgue params.N).prod (lebesgue params.N)) :=
  interaction_eq_coulomb_of_integrable (params := params) (hu.coulomb_integrable hp)

/-- Every unchanged full-real own-P competitor has a well-defined original
interaction; no condition is added to its predicate. -/
theorem IsPohozaevCompetitor.interactionWellDefined {params : Parameters}
    {u : Profile params.N} (hu : IsPohozaevCompetitor params u)
    (hp : params.IsAdmissible) : InteractionWellDefined params u :=
  hu.1.interactionWellDefined hp

/-- The original ground-state class inherits this universal analytic result. -/
theorem IsGroundState.interactionWellDefined {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    InteractionWellDefined params u :=
  hu.isPohozaevCompetitor.interactionWellDefined hu.isAdmissible

end TfcTf000
