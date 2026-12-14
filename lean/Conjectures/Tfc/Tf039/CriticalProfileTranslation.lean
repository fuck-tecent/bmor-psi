import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine L2 translation and correlation continuity

F042 / TF029, original proof Section 4. The functions here are the literal
Euclidean translation error and autocorrelation. Continuity is derived from
Mathlib's continuous measure-preserving Lp composition and actual AE transports;
it is not a supplied compactness, regularity or correlation-limit premise.
This supports, but does not assert, the original origin-concentration exclusion.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The real integral defining mass is the squared Hilbert norm of its
actual L2 representative, including all AE identifications. -/
theorem lp_massL2 {N : ℕ} (F : Lp ℝ 2 (lebesgue N)) :
    massL2 (fun x => F x) = ‖F‖ ^ 2 := by
  calc
    massL2 (fun x => F x) = ∫ x, inner ℝ (F x) (F x) ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [massL2, real_inner_self_eq_norm_sq, Real.norm_eq_abs]
    _ = inner ℝ F F := (L2.inner_def F F).symm
    _ = ‖F‖ ^ 2 := real_inner_self_eq_norm_sq F

/-- Genuine continuity for every L2 function; no radiality, boundedness,
compact support or differentiability is assumed. -/
theorem continuous_translationError {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Continuous (AlphaZero.translationError f) := by
  letI : (lebesgue N).InnerRegularCompactLTTop := by
    unfold lebesgue
    infer_instance
  letI : IsLocallyFiniteMeasure (lebesgue N) := by
    unfold lebesgue
    infer_instance
  let F : Lp ℝ 2 (lebesgue N) := hf.toLp f
  let g : C(Space N, C(Space N, Space N)) :=
    (⟨(fun zx : Space N × Space N => zx.2 - zx.1),
      continuous_snd.sub continuous_fst⟩ : C(Space N × Space N, Space N)).curry
  have hgm (z : Space N) :
      MeasurePreserving (g z) (lebesgue N) (lebesgue N) := by
    change MeasurePreserving (fun x : Space N => x - z) (lebesgue N) (lebesgue N)
    exact measurePreserving_translate z
  let S : Space N → Lp ℝ 2 (lebesgue N) :=
    fun z => Lp.compMeasurePreserving (g z) (hgm z) F
  have hS : Continuous S :=
    (continuous_const : Continuous (fun _ : Space N => F)).compMeasurePreservingLp
      g.continuous hgm (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hF : (fun x => F x) =ᵐ[lebesgue N] f := hf.coeFn_toLp
  have hSae (z : Space N) : (fun x => S z x) =ᵐ[lebesgue N] translate z f := by
    calc
      (fun x => S z x) =ᵐ[lebesgue N] translate z (fun x => F x) :=
        Lp.coeFn_compMeasurePreserving F (hgm z)
      _ =ᵐ[lebesgue N] translate z f := translate_ae_eq z hF
  have heq (z : Space N) : AlphaZero.translationError f z = ‖F - S z‖ ^ 2 := by
    calc
      AlphaZero.translationError f z = massL2 (fun x => (F - S z) x) := by
        apply massL2_congr_ae
        filter_upwards [hF, hSae z, Lp.coeFn_sub F (S z)] with x hx hxz hsub
        change f x - translate z f x = (F - S z) x
        rw [hsub, Pi.sub_apply, hx, hxz]
      _ = ‖F - S z‖ ^ 2 := lp_massL2 (F - S z)
  have hc : Continuous (fun z : Space N => ‖F - S z‖ ^ 2) :=
    (continuous_const.sub hS).norm.pow 2
  exact hc.congr (fun z => (heq z).symm)

/-- The actual error tends to zero as the displacement tends to zero. -/
theorem tendsto_translationError_zero {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Tendsto (AlphaZero.translationError f) (𝓝 0) (𝓝 0) := by
  have hz : AlphaZero.translationError f 0 = 0 := by
    rw [AlphaZero.translationError_eq hf, AlphaZero.correlation_zero]
    ring
  simpa only [hz] using (continuous_translationError hf).tendsto (0 : Space N)

/-- Actual correlation is continuous for every L2 density or signed function. -/
theorem continuous_correlation {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Continuous (AlphaZero.correlation f) := by
  have hc : Continuous (fun z : Space N =>
      massL2 f - AlphaZero.translationError f z / 2) :=
    continuous_const.sub ((continuous_translationError hf).div_const 2)
  exact hc.congr (fun z => (AlphaZero.correlation_eq_error hf z).symm)

/-- This is the literal limit used after extraction in source Section 4. -/
theorem tendsto_correlation_zero {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Tendsto (AlphaZero.correlation f) (𝓝 0) (𝓝 (massL2 f)) := by
  simpa only [AlphaZero.correlation_zero] using
    (continuous_correlation hf).tendsto (0 : Space N)

end TfcTf000.CriticalProfile
