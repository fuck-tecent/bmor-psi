import Conjectures.Goldbach.Anon16Fermat5p7.Part067
import Conjectures.Goldbach.Anon16Fermat5p7.Part015

namespace F57Half.LocalTwo
open Polynomial F57Half.GoodTwo F57Half.Overlap F57BoundedPole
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

theorem fixed_red {k : Integral} {g : Fiber} (hkg : g ∣ red k) (hk0 : red k ≠ 0)
    (hd : k.norm.natDegree ≤ g.norm.natDegree) : red k = g := by
  let _ := ASDomain chartSeven
  have he := (residue_generator hkg hk0 hd).1
  obtain ⟨w,hw⟩ := hkg
  have hg : g ≠ 0 := fun h => hk0 (by rw [hw,h,zero_mul])
  have hu : IsUnit w := by
    have hh : red k ∣ g := Ideal.span_singleton_le_span_singleton.mp he.ge
    obtain ⟨v,hv⟩ := hh
    refine IsUnit.of_mul_eq_one v ?_
    apply mul_left_cancel₀ hg
    rw [←mul_assoc,←hw,←hv,mul_one]
  rw [hw,fiber_unit hu,mul_one]

theorem fixed_section {I : Ideal Integral} {g : Fiber} {k t e : Integral}
    {n : ℕ} (hn : 0 < n) (he : (I.map red)^11 = Ideal.span {g})
    (ht : t ∈ I^11) (heq : k = t + 2^n*e)
    (hk0 : red k ≠ 0) (hd : k.norm.natDegree ≤ g.norm.natDegree) : red k = g := by
  apply fixed_red _ hk0 hd
  have h2 : red 2 = 0 := RingHom.mem_ker.mp
    (by rw [redKer];exact Ideal.subset_span (Set.mem_singleton _))
  rw [heq,map_add,map_mul,map_pow,h2,zero_pow hn.ne',zero_mul,add_zero]
  apply Ideal.mem_span_singleton.mp
  rw [←he,←Ideal.map_pow]
  exact Ideal.mem_map_of_mem red ht

end
end F57Half.LocalTwo
