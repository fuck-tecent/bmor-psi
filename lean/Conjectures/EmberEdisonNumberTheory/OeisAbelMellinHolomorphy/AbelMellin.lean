import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HalfPlane

/-!
# Mellin holomorphy from a finite limit at zero

This file packages the analytic input needed for the A055615 obstruction.

The function space is a complex-valued function of a real variable,
`f : ℝ → ℂ`, which is locally integrable on `Ioi 0`.  The endpoint assumption is
`Tendsto f (𝓝[>] 0) (𝓝 L)`, i.e. a finite right limit at zero.  The small Mellin
integral is taken over the exact interval `Ioc 0 1`; the complete Mellin
transform is Mathlib's integral over `Ioi 0`.

The main results are:

* `mellinOnZeroOne_differentiableOn_rightHalfPlane`: the integral on `Ioc 0 1`
  is holomorphic on `0 < s.re` under the finite-limit hypothesis.
* `mellin_differentiableOn_rightHalfPlane_of_tendsto_exp`: under the same
  hypothesis and an exponential `O(exp (-a * t))` bound at `+∞`, the complete
  Mellin transform is holomorphic on `0 < s.re`.

Both results use the parametric-integral theorem in
`Mathlib.Analysis.MellinTransform`; the local analytic estimate proved here is
that a finite right limit implies `f =O[𝓝[>] 0] (t ^ (-0))`.
-/

open MeasureTheory Set Filter Asymptotics TopologicalSpace
open Real
open Complex hiding exp log
open scoped Topology

namespace OEIS.A055615

noncomputable section

/-- The Mellin integral over the small-parameter interval `Ioc 0 1`. -/
def mellinOnZeroOne (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) • f t

/-- A finite right limit at zero gives the endpoint estimate required by the
Mellin differentiability theorem. -/
theorem isBigO_rpow_zero_of_tendsto {f : ℝ → ℂ} {L : ℂ}
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    f =O[𝓝[>] 0] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  simpa only [neg_zero, Real.rpow_zero] using hL.isBigO_one ℝ

/-- The integral on `Ioc 0 1` is the Mellin transform of the indicator-supported
function. -/
theorem mellinOnZeroOne_eq_mellin_indicator (f : ℝ → ℂ) :
    mellinOnZeroOne f = mellin (indicator (Ioc 0 1) f) := by
  funext s
  rw [mellinOnZeroOne, mellin]
  have hfun :
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • indicator (Ioc 0 1) f t) =
        indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) := by
    ext t
    by_cases ht : t ∈ Ioc 0 1 <;> simp [ht]
  rw [hfun, setIntegral_indicator measurableSet_Ioc]
  have hset : Ioi (0 : ℝ) ∩ Ioc 0 1 = Ioc 0 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    tauto
  rw [hset]

/-- The small Mellin integral is complex differentiable at every point of the
right half-plane when `f` is locally integrable on `(0, ∞)` and has a finite
right limit at zero. -/
theorem mellinOnZeroOne_differentiableAt_of_tendsto {f : ℝ → ℂ} {L : ℂ} {a : ℝ}
    (hfc : LocallyIntegrableOn f (Ioi 0)) (hL : Tendsto f (𝓝[>] 0) (𝓝 L))
    (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellinOnZeroOne f) s := by
  have hloc : LocallyIntegrableOn (indicator (Ioc 0 1) f) (Ioi 0) := by
    intro x hx
    rcases hfc x hx with ⟨U, hU, hU'⟩
    exact ⟨U, hU, hU'.indicator measurableSet_Ioc⟩
  have htop : indicator (Ioc 0 1) f =O[atTop] fun t : ℝ => exp (-a * t) := by
    have hzero : indicator (Ioc 0 1) f =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      simp [not_le_of_gt ht]
    exact hzero.trans_isBigO (isBigO_zero (fun t : ℝ => exp (-a * t)) atTop)
  have hbot : indicator (Ioc 0 1) f =O[𝓝[>] 0] fun t : ℝ => t ^ (-(0 : ℝ)) := by
    have heq : indicator (Ioc 0 1) f =ᶠ[𝓝[>] 0] f := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact indicator_of_mem ht f
    exact heq.trans_isBigO (isBigO_rpow_zero_of_tendsto hL)
  rw [mellinOnZeroOne_eq_mellin_indicator]
  exact mellin_differentiableAt_of_isBigO_rpow_exp ha hloc htop hbot hs

/-- The small Mellin integral is holomorphic on the right half-plane. -/
theorem mellinOnZeroOne_differentiableOn_rightHalfPlane {f : ℝ → ℂ} {L : ℂ} {a : ℝ}
    (hfc : LocallyIntegrableOn f (Ioi 0)) (hL : Tendsto f (𝓝[>] 0) (𝓝 L))
    (ha : 0 < a) :
    DifferentiableOn ℂ (mellinOnZeroOne f) {s : ℂ | 0 < s.re} := by
  intro s hs
  exact (mellinOnZeroOne_differentiableAt_of_tendsto hfc hL ha hs).differentiableWithinAt

/-- The small Mellin integral is analytic on the open right half-plane. -/
theorem mellinOnZeroOne_analyticOnNhd_rightHalfPlane {f : ℝ → ℂ} {L : ℂ} {a : ℝ}
    (hfc : LocallyIntegrableOn f (Ioi 0)) (hL : Tendsto f (𝓝[>] 0) (𝓝 L))
    (ha : 0 < a) :
    AnalyticOnNhd ℂ (mellinOnZeroOne f) {s : ℂ | 0 < s.re} :=
  (mellinOnZeroOne_differentiableOn_rightHalfPlane hfc hL ha).analyticOnNhd
    (Complex.isOpen_re_gt 0)

/-- The complete Mellin transform is complex differentiable at every point of
the right half-plane when `f` has a finite right limit at zero and exponential
decay at `+∞`. -/
theorem mellin_differentiableAt_of_tendsto_exp {f : ℝ → ℂ} {L : ℂ} {a : ℝ}
    (hfc : LocallyIntegrableOn f (Ioi 0)) (hL : Tendsto f (𝓝[>] 0) (𝓝 L))
    (ha : 0 < a) (htop : f =O[atTop] fun t : ℝ => exp (-a * t)) {s : ℂ}
    (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin f) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp ha hfc htop
    (isBigO_rpow_zero_of_tendsto hL) hs

/-- The complete Mellin transform is holomorphic on the right half-plane. -/
theorem mellin_differentiableOn_rightHalfPlane_of_tendsto_exp {f : ℝ → ℂ} {L : ℂ}
    {a : ℝ} (hfc : LocallyIntegrableOn f (Ioi 0))
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (ha : 0 < a)
    (htop : f =O[atTop] fun t : ℝ => exp (-a * t)) :
    DifferentiableOn ℂ (mellin f) {s : ℂ | 0 < s.re} := by
  intro s hs
  exact (mellin_differentiableAt_of_tendsto_exp hfc hL ha htop hs).differentiableWithinAt

/-- The complete Mellin transform is analytic on the open right half-plane. -/
theorem mellin_analyticOnNhd_rightHalfPlane_of_tendsto_exp {f : ℝ → ℂ} {L : ℂ}
    {a : ℝ} (hfc : LocallyIntegrableOn f (Ioi 0))
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (ha : 0 < a)
    (htop : f =O[atTop] fun t : ℝ => exp (-a * t)) :
    AnalyticOnNhd ℂ (mellin f) {s : ℂ | 0 < s.re} :=
  (mellin_differentiableOn_rightHalfPlane_of_tendsto_exp hfc hL ha htop).analyticOnNhd
    (Complex.isOpen_re_gt 0)

end

end OEIS.A055615
