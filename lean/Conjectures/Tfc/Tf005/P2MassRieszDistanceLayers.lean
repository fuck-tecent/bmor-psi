import Conjectures.Tfc.Tf005.P2MassProbabilityEnergy
import Mathlib

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual convergent distance-layer rows for the original Riesz kernel

The weight keeps the literal Gamma-normalized rieszConstant. Every positive
distance row is a genuine integrable improper real-power integral. The
singular origin is excluded in the pointwise statement and by an actual
product null-set proof in positive dimension. No integrability at distance
zero or layer-parameter Fubini/strictness conclusion is asserted here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def rieszDistanceWeight (N : ℕ) (alpha s : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * s ^ (alpha - (N : ℝ) - 1)

def rieszDistanceRow (N : ℕ) (alpha d s : ℝ) : ℝ :=
  if d < s then rieszDistanceWeight N alpha s else 0

theorem rieszDistanceWeight_pos {N : ℕ} {alpha s : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hs : 0 < s) :
    0 < rieszDistanceWeight N alpha s :=
  mul_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN))
    (Real.rpow_pos_of_pos hs _)

theorem rieszDistanceRow_eq_indicator (N : ℕ) (alpha d : ℝ) :
    rieszDistanceRow N alpha d = (Ioi d).indicator (rieszDistanceWeight N alpha) := rfl

theorem rieszDistanceRow_integrable {N : ℕ} {alpha d : ℝ}
    (haN : alpha < (N : ℝ)) (hd : 0 < d) :
    IntegrableOn (rieszDistanceRow N alpha d) (Ioi (0 : ℝ)) := by
  have hi : IntegrableOn (rieszDistanceWeight N alpha) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : alpha - (N : ℝ) - 1 < -1) hd).const_mul
      (rieszConstant N alpha * ((N : ℝ) - alpha))
  rw [rieszDistanceRow_eq_indicator]
  change Integrable ((Ioi d).indicator (rieszDistanceWeight N alpha))
    (volume.restrict (Ioi (0 : ℝ)))
  rw [integrable_indicator_iff measurableSet_Ioi]
  change Integrable (rieszDistanceWeight N alpha)
    ((volume.restrict (Ioi (0 : ℝ))).restrict (Ioi d))
  rw [Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hd.le)]
  exact hi

theorem integral_rieszDistanceRow {N : ℕ} {alpha d : ℝ}
    (haN : alpha < (N : ℝ)) (hd : 0 < d) :
    (∫ s in Ioi (0 : ℝ), rieszDistanceRow N alpha d s) =
      rieszConstant N alpha * d ^ (alpha - (N : ℝ)) := by
  rw [rieszDistanceRow_eq_indicator, integral_indicator measurableSet_Ioi]
  change (∫ s, rieszDistanceWeight N alpha s
    ∂((volume.restrict (Ioi (0 : ℝ))).restrict (Ioi d))) = _
  rw [Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hd.le)]
  unfold rieszDistanceWeight
  rw [integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : alpha - (N : ℝ) - 1 < -1) hd]
  rw [show alpha - (N : ℝ) - 1 + 1 = alpha - (N : ℝ) by ring]
  have hn : alpha - (N : ℝ) ≠ 0 := (sub_neg.mpr haN).ne
  field_simp [hn] <;> ring

theorem rieszKernel_eq_distance_row_integral {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    rieszKernel N alpha x = ∫ s in Ioi (0 : ℝ), rieszDistanceRow N alpha ‖x‖ s := by
  rw [integral_rieszDistanceRow haN (norm_pos_iff.mpr hx),
    rieszKernel_eq_of_ne_zero N alpha hx]

theorem rieszKernel_eq_distance_row_integral_ae {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (haN : alpha < (N : ℝ)) :
    ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)),
      rieszKernel N alpha (z.1 - z.2) =
        ∫ s in Ioi (0 : ℝ), rieszDistanceRow N alpha ‖z.1 - z.2‖ s := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hxy : ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)),
      z.1 - z.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet.compl).mpr
    exact Filter.Eventually.of_forall (fun x => by
      have h : ∀ᵐ y ∂lebesgue N, y ≠ x := by
        simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
      filter_upwards [h] with y hy
      exact fun hn => hy (sub_eq_zero.mp hn).symm)
  filter_upwards [hxy] with z hz
  exact rieszKernel_eq_distance_row_integral haN hz

end TfcTf000.P2Mass
