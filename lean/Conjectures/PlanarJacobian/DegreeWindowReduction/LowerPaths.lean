import Conjectures.PlanarJacobian.DegreeWindowReduction.LowerEight

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {P Q : L k} {c α : k}

private theorem cap_three (cap : capped 2 (-7) 0 P) : ThreeChoices P := by
  have eq : shiftMap 3 0 P = P := by
    apply (shiftMap_spec 0 P).unique
    intro w
    obtain ⟨p,line,_⟩ := shiftMap_spec (N := 3) 0 P w
    exact ⟨p,line,by simpa using line⟩
  exact ⟨0,Or.inl (simple_of_cap (by rw [eq]; exact cap))⟩

private theorem last_three (h : UpperFour P 2 α) (ha : α ≠ 0)
    (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (β : k) (corner : AtCorner (shiftMap 3 β P) 56 16 3) :
    ThreeChoices P := by
  have p := h.shift (by decide : (3:ℤ)<4) (shiftMap_spec β P)
  have j : jac (shiftMap 3 β P) (shiftMap 3 β Q) = single (0,0) c := by
    rw [shiftMap_jac,hj,shiftMap_constant]
  rcases p.lower_step ha hc j corner (by decide) (by decide) with
    cap | ⟨bad,_⟩ | ⟨m,_,lt,le,_⟩
  · exact ⟨β,Or.inl (simple_of_cap cap)⟩
  · omega
  · omega

private theorem after_two (h : UpperFour P 2 α) (ha : α ≠ 0)
    (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (β : k) (corner : AtCorner (shiftMap 2 β P) 56 16 2) : Paths P := by
  have p := h.shift (by decide : (2:ℤ)<4) (shiftMap_spec β P)
  have j : jac (shiftMap 2 β P) (shiftMap 2 β Q) = single (0,0) c := by
    rw [shiftMap_jac,hj,shiftMap_constant]
  refine Or.inr ⟨β,?_⟩
  rcases p.lower_step ha hc j corner (by decide) (by decide) with
    cap | ⟨_,γ,s⟩ | ⟨m,γ,lt,le,next⟩
  · exact Or.inl (simple_of_cap cap)
  · exact Or.inr ⟨γ,Or.inr s⟩
  · rw [show m = 3 by omega] at next
    exact Or.inr (last_three p ha hc j γ next)

theorem UpperFour.paths (h : UpperFour P 2 α) (ha : α ≠ 0)
    (hc : c ≠ 0) (hj : jac P Q = single (0,0) c)
    (corner : AtCorner P 56 16 1) : Paths P := by
  rcases h.lower_step ha hc hj corner (by decide) (by decide) with
    cap | ⟨_,β,s⟩ | ⟨m,β,lt,le,next⟩
  · exact Or.inl (cap_three cap)
  · exact Or.inl ⟨β,Or.inr s⟩
  · rcases (show m=2 ∨ m=3 by omega) with rfl|rfl
    · exact after_two h ha hc hj β next
    · exact Or.inl (last_three h ha hc hj β next)

end DegreeWindow
