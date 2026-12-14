import Mathlib
open MeasureTheory
namespace HardCap
theorem excess_identity {p u V : ℝ} (hp : p<2) (hV : 0≤V)
    (hu : u=min (V^(1/(2-p))) 1) : max (V-1) 0=V*|u|^p-|u|^2 := by
  have ha := sub_pos.mpr hp
  have hb := one_div_pos.mpr ha
  rcases le_total V 1 with h | h
  · have hs := Real.rpow_le_one hV h hb.le
    rw [min_eq_left hs] at hu
    have hn : 0≤u := hu ▸ Real.rpow_nonneg hV _
    rw [max_eq_right (sub_nonpos.mpr h),abs_of_nonneg hn]
    have he : u^(2-p)=V := by
      rw [hu,←Real.rpow_mul hV,one_div_mul_cancel ha.ne',Real.rpow_one]
    by_cases hz : u=0
    · have : V=0 := by simpa [hz,Real.zero_rpow ha.ne'] using he.symm
      simp [hz,this]
    · rw [←he,←Real.rpow_add (lt_of_le_of_ne hn (Ne.symm hz)),sub_add_cancel,Real.rpow_two,sub_self]
  · have hs := Real.one_le_rpow h hb.le
    rw [min_eq_right hs] at hu
    simp [hu,max_eq_left (sub_nonneg.mpr h)]
theorem integral_excess {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : p<2) {u V : X → ℝ} (hv : ∀ x, 0≤V x)
    (hu : ∀ x, u x=min ((V x)^(1/(2-p))) 1)
    (hD : Integrable (fun x => V x*|u x|^p) μ) (hA : Integrable (fun x => |u x|^2) μ) :
    (∫ x, max (V x-1) 0 ∂μ)=(∫ x, V x*|u x|^p ∂μ)-(∫ x, |u x|^2 ∂μ) := by
  simp_rw [excess_identity hp (hv _) (hu _)]
  exact integral_sub hD hA
end HardCap
