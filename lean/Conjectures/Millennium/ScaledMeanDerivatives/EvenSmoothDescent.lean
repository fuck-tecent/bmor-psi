import Conjectures.Millennium.ScaledMeanDerivatives.SmoothParameterIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Group.EvenFunction

/-!
# Descent of an even smooth curve through the square map

The regularized radial derivative is obtained from the integral Hadamard
formula, not from a convergent power series. Its iterates are the genuine
one-sided derivatives of `X ↦ f (sqrt X)`.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

namespace NavierStokes.EvenSmoothDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private theorem nat_lt_infty (n : ℕ) : (n : WithTop ℕ∞) < ∞ :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)

omit [CompleteSpace E] in
theorem contDiff_iteratedDeriv {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  simpa only [iteratedDeriv_eq_iterate] using hf.iterate_deriv n

omit [CompleteSpace E] in
theorem iteratedDeriv_iteratedDeriv (f : ℝ → E) (m n : ℕ) :
    iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

noncomputable def average (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in (0 : ℝ)..1, f (t * x)

omit [CompleteSpace E] in
theorem iteratedDeriv_scale {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x t : ℝ) :
    iteratedDeriv n (fun y => f (t * y)) x = t ^ n • iteratedDeriv n f (t * x) :=
  congrFun (iteratedDeriv_comp_const_smul (hf.of_le (nat_le_infty n)) t) x

omit [CompleteSpace E] in
theorem continuous_scaled_jet {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => iteratedDeriv n (fun x => f (z.2 * x)) z.1) := by
  simp_rw [iteratedDeriv_scale hf]
  exact (continuous_snd.pow n).smul
    ((hf.continuous_iteratedDeriv n (nat_le_infty n)).comp
      (continuous_snd.mul continuous_fst))

omit [CompleteSpace E] in
theorem measurable_scaled_jet {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    AEStronglyMeasurable (fun t => iteratedDeriv n (fun y => f (t * y)) x)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ((continuous_scaled_jet hf n).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable

omit [CompleteSpace E] in
theorem dominated_scaled_jet {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    SmoothParameterIntegral.LocallyDominatedDeriv (fun x t => f (t * x))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  intro n x
  have hc : IsCompact (Metric.closedBall x 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (continuous_scaled_jet hf n).continuousOn
  refine ⟨1, zero_lt_one, fun _ => C, integrable_const C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro y hy
  exact hC (y, t) ⟨Metric.ball_subset_closedBall hy, ht.1.le, ht.2⟩

omit [CompleteSpace E] in
theorem contDiff_average {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (average f) := by
  change ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f (t * x))
  have hs : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      ContDiff ℝ ∞ (fun x => f (t * x)) :=
    Filter.Eventually.of_forall fun t => hf.comp (contDiff_const.mul contDiff_id)
  simpa only [average, intervalIntegral.integral_of_le zero_le_one] using
    SmoothParameterIntegral.contDiff_integral_of_iteratedDeriv hs
      (measurable_scaled_jet hf) (dominated_scaled_jet hf)

omit [CompleteSpace E] in
theorem iteratedDeriv_average {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (average f) x =
      ∫ t in (0 : ℝ)..1, t ^ n • iteratedDeriv n f (t * x) := by
  change iteratedDeriv n (fun y => ∫ t in (0 : ℝ)..1, f (t * y)) x = _
  have hs : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      ContDiff ℝ ∞ (fun x => f (t * x)) :=
    Filter.Eventually.of_forall fun t => hf.comp (contDiff_const.mul contDiff_id)
  have h := SmoothParameterIntegral.iteratedDeriv_integral hs
    (measurable_scaled_jet hf) (dominated_scaled_jet hf) n x
  simp_rw [iteratedDeriv_scale hf] at h
  simpa only [average, intervalIntegral.integral_of_le zero_le_one] using h

end NavierStokes.EvenSmoothDescent
