import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OSBase
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part088DivisorTheory

noncomputable section
namespace Goldbach.Octic.Boundary

open OAI.NumberTheory.Vojta.Unbounded.Four

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]
  {x y z : F} (δ : Flow F)


include δ in
theorem forbid_line {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hy : y ≠ 0)
    (e : y^8 = algebraMap K F a * x^8 + algebraMap K F b)
    (nc : Nonconstant x ∨ Nonconstant y) : False := by
  have := functionFieldTheory
  have hx : Nonconstant x := by
    rcases nc with hx|hy'
    · exact hx
    rintro ⟨u,hu⟩
    apply pow_nc (by decide : 0 < 8) hy'
    exact ⟨a*u^8+b,by rw [map_add,map_mul,map_pow,hu,e]⟩
  exact no_line δ (by decide : 4 ≤ 8) hx hy ha hb e
    (fun h => pow_nc (by decide : 0 < 8) hx (δ.kernel h))

include δ in
theorem Shape.move (h : Shape x y z) (nc : Nonconstant x ∨ Nonconstant y ∨ Nonconstant z) :
    Nonconstant x ∧ Nonconstant y ∧ Nonconstant z := by
  have nx := h.nx
  have ny := h.ny
  have hs := h.sum
  have e := h.eq
  refine ⟨?_,?_,?_⟩
  · rintro ⟨u,hu⟩
    have hn : 1-u^8 ≠ 0 := sub_ne_zero.mpr (fun ht => nx (by
      rw [← hu,← map_pow,← ht,map_one]))
    have hh : Nonconstant z ∨ Nonconstant y :=
      (nc.resolve_left (fun t => t ⟨u,hu⟩)).symm
    refine forbid_line δ one_ne_zero hn h.hy ?_ hh
    rw [map_one,one_mul,map_sub,map_one,map_pow,hu]
    linear_combination e
  · rintro ⟨u,hu⟩
    have hn : 1-u^8 ≠ 0 := sub_ne_zero.mpr (fun ht => ny (by
      rw [← hu,← map_pow,← ht,map_one]))
    have hh : Nonconstant z ∨ Nonconstant x := by
      rcases nc with t|t|t
      · exact .inr t
      · exact (t ⟨u,hu⟩).elim
      exact .inl t
    refine forbid_line δ one_ne_zero hn h.hx ?_ hh
    rw [map_one,one_mul,map_sub,map_one,map_pow,hu]
    linear_combination e
  · rintro ⟨u,hu⟩
    have hn : u^8+1 ≠ 0 := fun ht => hs (by
      rw [e,← hu,← map_pow,← map_one (algebraMap K F),← map_add,ht,map_zero])
    have hh : Nonconstant x ∨ Nonconstant y := nc.imp_right fun q =>
      q.resolve_right (fun t => t ⟨u,hu⟩)
    refine forbid_line δ (neg_ne_zero.mpr one_ne_zero) hn h.hy ?_ hh
    rw [map_neg,map_one,map_add,map_pow,hu,map_one]
    linear_combination e

end Goldbach.Octic.Boundary
end
