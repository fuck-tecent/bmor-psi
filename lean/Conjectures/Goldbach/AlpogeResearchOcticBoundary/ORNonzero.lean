import Conjectures.Goldbach.AlpogeResearchOcticBoundary.ORDirections

noncomputable section
namespace Goldbach.Octic.Boundary

open OAI.NumberTheory.Vojta.Unbounded.Four

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]
  {x y z : F} (δ : Flow F)

theorem separate_pair (a b c : K) (hx : Nonconstant x) (hz : z ≠ 0)
    (hc : c ≠ 0) (hn : z^8 ≠ algebraMap K F c)
    (e : z^8 = algebraMap K F a*x^8+algebraMap K F b*y^8+algebraMap K F c) :
    area δ x y ≠ 0 := by
  intro he
  have hz' : δ.D (y/x) = 0 := by
    rw [δ.D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      show x*δ.D y-y*δ.D x=0 from he,mul_zero]
  obtain ⟨r,hr⟩ := δ.kernel hz'
  have eq := ((eq_div_iff hx.ne_zero).mp hr).symm
  have hp : z^8 = algebraMap K F (a+b*r^8)*x^8+algebraMap K F c := by
    rw [e,eq,map_add,map_mul,map_pow]
    ring
  have ha : a+b*r^8 ≠ 0 := by
    intro h
    rw [h,map_zero,zero_mul,zero_add] at hp
    exact hn hp
  exact forbid_line δ ha hc hz hp (.inl hx)

theorem flow_change (hx : Nonconstant x) : area δ x 1 ≠ 0 := by
  rw [area,δ.D.map_one_eq_zero,mul_zero,one_mul,zero_sub,neg_ne_zero]
  exact fun h => hx (δ.kernel h)

theorem Shape.areas (h : Shape x y z) (nc : Nonconstant x ∨ Nonconstant y ∨ Nonconstant z)
    (D : Flow F) :
    area D x y ≠ 0 ∧ area D x z ≠ 0 ∧ area D x 1 ≠ 0 ∧ area D y z ≠ 0 ∧
    area D y 1 ≠ 0 ∧ area D z 1 ≠ 0 := by
  obtain ⟨hx,hy,hz⟩ := h.move D nc
  refine ⟨?_,?_,flow_change D hx,?_,flow_change D hy,flow_change D hz⟩
  · refine separate_pair D 1 1 (-1) hx h.hz (by simp) ?_ ?_
    · rw [map_neg,map_one]
      exact fun e => h.sum (by rw [h.eq,e,neg_add_cancel])
    rw [map_one,map_neg,map_one]
    linear_combination -h.eq
  · refine separate_pair D (-1) 1 1 hx h.hy one_ne_zero (by rw [map_one];exact h.ny) ?_
    rw [map_neg,map_one]
    linear_combination h.eq
  · refine separate_pair D (-1) 1 1 hy h.hx one_ne_zero (by rw [map_one];exact h.nx) ?_
    rw [map_neg,map_one]
    linear_combination h.eq

end Goldbach.Octic.Boundary
end
