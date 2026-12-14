import Conjectures.Tfc.Route256.ReconstructedGround
namespace GroundTilt
open TfcRoute251 MeasureTheory Set
open scoped ENNReal
theorem bounded_center {u : X3 → ℝ} (hu : MemLp u ∞ volume)
    {f : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0)) (he : ∀ x : X3, x ≠ 0 → u x = f ‖x‖) : decFun 0 u := by
  have ht : eLpNorm u ∞ volume < ∞ := hu
  rw [eLpNorm_exponent_top hu.aestronglyMeasurable] at ht
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
  let g (r : ℝ) := if r ≤ 0 then (C:ℝ) else min (C:ℝ) (f r)
  refine ⟨g,?_,?_⟩
  · intro a ha b hb hab
    by_cases haz : a ≤ 0
    · by_cases hbz : b ≤ 0 <;> simp [g,haz,hbz]
    · have hbz : ¬ b ≤ 0 := by linarith
      simpa [g,haz,hbz] using min_le_min_left (C:ℝ) (hf (lt_of_not_ge haz) (lt_of_not_ge hbz) hab)
  · filter_upwards [hC,volume.ae_ne (0 : X3)] with x hx hxn
    have hpos := norm_pos_iff.mpr hxn
    have hle : u x ≤ C := (le_abs_self _).trans (show |u x| ≤ C from hx)
    simpa [g,sub_zero,not_le_of_gt hpos,←he x hxn,min_eq_right hle]
end GroundTilt
