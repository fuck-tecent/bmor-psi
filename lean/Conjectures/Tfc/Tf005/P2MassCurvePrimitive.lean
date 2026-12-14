import Conjectures.Tfc.Tf005.P2MassCurveHeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The genuine slope primitive on the closed mass interval

Integrable slopes have a continuous primitive through both endpoints.
FTC gives its actual derivative at each interior continuity point. These
are properties of curvePrimitive itself, not height or endpoint bounds
assumed for an interpolated density.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem curvePrimitive_zero (k : ℝ → ℝ) : curvePrimitive k 0 = 0 := by
  simp [curvePrimitive]

theorem curvePrimitive_continuousOn {k : ℝ → ℝ}
    (hi : IntegrableOn k (Ioo (0 : ℝ) 1)) :
    ContinuousOn (curvePrimitive k) (Icc (0 : ℝ) 1) := by
  have hIcc : IntegrableOn k (Icc (0 : ℝ) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact hi
  have hc := intervalIntegral.continuousOn_primitive hIcc
  have heq : (fun s : ℝ => ∫ a in Ioc (0 : ℝ) s, k a) = curvePrimitive k := by
    funext s
    exact integral_Ioc_eq_integral_Ioo
  rwa [heq] at hc

theorem curvePrimitive_hasDerivAt {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Ioo 0 1) (hc : ContinuousAt k s) :
    HasDerivAt (curvePrimitive k) (k s) s := by
  have hleft : IntegrableOn k (Ioo (0 : ℝ) s) :=
    hi.mono_set (fun a ha => ⟨ha.1, ha.2.trans hs.2⟩)
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr hleft
  apply (intervalIntegral.integral_hasDerivAt_right hint
    hk.stronglyMeasurable.stronglyMeasurableAtFilter hc).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs.1] with a ha
  rw [curvePrimitive, intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]

theorem curvePrimitive_nonnegative {k : ℝ → ℝ}
    (hnn : ∀ a ∈ Ioo (0 : ℝ) 1, 0 ≤ k a) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 ≤ curvePrimitive k s := by
  apply integral_nonneg_of_ae
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
  exact hnn a ⟨ha.1, ha.2.trans_le hs.2⟩

end TfcTf000.P2Mass
