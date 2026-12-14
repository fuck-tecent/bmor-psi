import Conjectures.Tfc.Tf000.UniversalIntegrability
import Conjectures.Tfc.Tf010.AlphaZeroCorrelation
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
