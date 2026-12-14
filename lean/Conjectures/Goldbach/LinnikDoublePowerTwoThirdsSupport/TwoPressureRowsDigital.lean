import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsTests
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoDirection

/- TwoPressureRowsDigital -/
section

/-! Detector estimates at every selected radius, using the upper semicircle
and its reflected directions. -/

namespace Lin2.Pressure

theorem angle_digital : ∀ t ∈ Grid.angles, Digital ((t.1:ℝ)/240) ((t.2:ℝ)/10000) := by
  have h : Grid.angles.all (fun t => decide (t.1 ≤ 240)) = true := by decide +kernel
  intro t ht
  have he : t.1 ≤ 240 := of_decide_eq_true (List.all_eq_true.mp h t ht)
  apply digital_of_tests (by positivity) _ (fun i => angle_tests i t ht)
  rw [div_le_one (by norm_num : (0:ℝ) < 240)]
  exact_mod_cast he

end Lin2.Pressure

end
