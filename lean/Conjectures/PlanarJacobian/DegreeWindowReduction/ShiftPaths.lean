import Conjectures.PlanarJacobian.DegreeWindowReduction.RightSide
import Conjectures.PlanarJacobian.DegreeWindowReduction.SlopeEnd

noncomputable section
namespace DegreeWindow
open LaurentAudit AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {F G : L k} {α c : k}

def ThreeChoices (F : L k) : Prop :=
  ∃ β : k, SimpleRows 3 F β ∨ SplitRows F 2 β

/-- Two short paths, two paths with the optional second-order shift,
and the direct second-order reduction. All tests use only the first polynomial. -/
def Paths (F : L k) : Prop :=
  ThreeChoices F ∨ ∃ β : k, SimpleRows 2 F β ∨ ThreeChoices (shiftMap 2 β F)

theorem finish_from_three (p : UpperFour F 2 α) (q : UpperFour G 3 α)
    (ha : α ≠ 0) (hc : c ≠ 0) (hj : jac F G = single (0,0) c)
    (r : ThreeChoices F) : Output k := by
  obtain ⟨β,hr⟩ := r
  obtain ⟨P,Q,s,t,h⟩ := shift_jac 3 β hj
  have uq := q.shift (by decide) t
  rcases hr with line | line
  · have hp := p.simple (by decide) s line
    exact final_shear ha hc hp (hp.right uq h) h
  · have hp := p.split s line
    exact final_shear ha hc hp (hp.right uq h) h

theorem finish_paths (p : UpperFour F 2 α) (q : UpperFour G 3 α)
    (ha : α ≠ 0) (hc : c ≠ 0) (hj : jac F G = single (0,0) c)
    (r : Paths F) : Output k := by
  rcases r with third | ⟨β,hr⟩
  · exact finish_from_three p q ha hc hj third
  have s := shiftMap_spec (N := 2) β F
  have t := shiftMap_spec (N := 2) β G
  have h : jac (shiftMap 2 β F) (shiftMap 2 β G) = single (0,0) c := by
    rw [shiftMap_jac, hj, shiftMap_constant]
  have uq := q.shift (by decide) t
  rcases hr with line | third
  · have hp := p.simple (by decide) s line
    exact final_shear ha hc hp (hp.right uq h) h
  · exact finish_from_three (p.shift (by decide) s) uq ha hc h third

end DegreeWindow
