import Conjectures.Goldbach.Anon16Fermat5p13.A068

/- Adapted from Anon16Fermat5p11.Part077 by bangbangcow. -/
namespace F513Half.LocalTwo
open Polynomial F513Half.GoodTwo F513Half.Overlap F513BoundedPole
noncomputable section

theorem fiber_unit {w : Fiber} (hu : IsUnit w) : w = 1 := by
  have hn := natDegree_eq_zero_of_isUnit (hu.map QuadraticAlgebra.norm)
  obtain ⟨hr,hi⟩ := (fiberBounds w 0).mp hn.le
  have hi' : w.im = 0 := hi.resolve_right (by omega)
  have hd : w.re.natDegree = 0 := by
    rcases hr with h|h
    · rw [h,natDegree_zero]
    · omega
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd
  have hc' : c ≠ 0 := by
    intro e
    apply hu.ne_zero
    apply QuadraticAlgebra.ext
    · change w.re = 0
      rw [←hc,e,map_zero]
    · exact hi'
  have hone : c = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc'
  apply QuadraticAlgebra.ext
  · change w.re = 1
    rw [←hc,hone,map_one]
  · exact hi'

end
end F513Half.LocalTwo
