import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.TightConstants
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.GridIntegralG
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NormalEvent

section

noncomputable section

open MeasureTheory Set

namespace AquilaSpline
namespace FiniteWideG

theorem none_bound_G (ht : EndpointBoundsG) :
    spectralNoneG ≤ Fit.spectrumConstant * ((Mesh.fiveQ * Mesh.tickQ noneTickG : ℚ) : ℝ) := by
  rw [tight_spectralNone_node, Rat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul Mesh.five_power ht.none (tightNodeSize_nonneg ..)
      (le_trans (Real.rpow_nonneg (by norm_num) _) Mesh.five_power))
    Fit.spectrumConstant_pos.le

theorem one_bound_G (ht : EndpointBoundsG) :
    spectralOneG ≤ Fit.spectrumConstant * ((Mesh.fiveQ * (Mesh.tickQ oneTickG + oneErrQ_G) : ℚ) : ℝ) := by
  apply (tight_spectralOne_mesh 31).trans
  rw [Rat.cast_mul, Rat.cast_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ Fit.spectrumConstant_pos.le
  have hop : tightNodeOp 5 ≤ 2012 / 1000 := tight_op_bound (by norm_num) le_rfl
  have he : tightNodeOp 5 * 5 ^ 2 * ‖G2vec‖ * Mesh.hatLoss 31 ≤ (oneErrQ_G : ℝ) := by
    have hh := Mesh.hatLoss_cap
    have hb := G2vec_bound
    have hx := Mesh.hatLoss_nonneg 31
    unfold oneErrQ_G opQ_G curvQ_G hatLossQ_G
    push_cast
    gcongr <;> norm_num
  have hn : 0 ≤ tightOneNodes 31 5 := Mesh.hatSum_nonneg _ (fun j ↦ tightNodeSize_nonneg ..)
  have hl := Mesh.hatLoss_nonneg 31
  have ho : 0 ≤ tightNodeOp 5 := Real.sqrt_nonneg _
  apply mul_le_mul Mesh.five_power (add_le_add ht.one he) (by positivity)
  exact (Real.rpow_nonneg (by norm_num) _).trans Mesh.five_power

theorem two_bound_G (ht : EndpointBoundsG) :
    spectralTwoG ≤ Fit.spectrumConstant *
      ((tailQ_G + ((dyadicTotalTicksG + gridTotalTicksG : ℕ) : ℚ) / Mesh.costUnit : ℚ) : ℝ) :=
  mul_le_mul_of_nonneg_left (two_integral_bound_G ht) Fit.spectrumConstant_pos.le

theorem spectrum_budget_G (ht : EndpointBoundsG) :
    spectralNoneG + spectralOneG + spectralTwoG ≤ (globalQ_G : ℝ) := by
  let a := Mesh.fiveQ * Mesh.tickQ noneTickG
  let b := Mesh.fiveQ * (Mesh.tickQ oneTickG + oneErrQ_G)
  let c := tailQ_G + ((dyadicTotalTicksG + gridTotalTicksG : ℕ) : ℚ) / Mesh.costUnit
  have hc : 0 ≤ ((a + b + c : ℚ) : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  calc
    _ ≤ Fit.spectrumConstant * (a : ℝ) + Fit.spectrumConstant * (b : ℝ) +
          Fit.spectrumConstant * (c : ℝ) := by
      exact add_le_add (add_le_add (none_bound_G ht) (one_bound_G ht)) (two_bound_G ht)
    _ = Fit.spectrumConstant * ((a + b + c : ℚ) : ℝ) := by push_cast; ring
    _ ≤ (9475 / 100000 : ℝ) * ((a + b + c : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_right tight_spectrum_constant hc
    _ = (globalQ_G : ℝ) := by
      dsimp only [a, b, c, globalQ_G, cSpecQ_G]
      push_cast
      ring

theorem variation_checked_G (ht : EndpointBoundsG) :
    ∑' k, variation 1 profileG k ≤ (globalQ_G : ℝ) :=
  (tight_variation_le_spectrum_G HardFloor.fit_event_estimate).trans (spectrum_budget_G ht)

theorem variation_receipt_G (ht : EndpointBoundsG) :
    2 * (∑' k, variation 1 profileG k) < (997413938 / 1000000000 : ℝ) := by
  have h := variation_checked_G ht
  have hq : (((2 * globalQ_G) : ℚ) : ℝ) < ((997413938 / 1000000000 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr global_margin_G
  push_cast at hq
  linarith only [h, hq]

theorem variation_nonneg_G (k : ℕ) : 0 ≤ variation 1 profileG k := by
  exact MeasureTheory.setIntegral_nonneg (simplex_measurable k 1) (fun _ hu ↦ density_nonneg profileG hu)

end FiniteWideG
end AquilaSpline

end
end
