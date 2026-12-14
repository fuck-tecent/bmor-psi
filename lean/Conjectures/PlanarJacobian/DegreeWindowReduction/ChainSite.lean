import Conjectures.PlanarJacobian.DegreeWindowReduction.CenterRow
import Conjectures.PlanarJacobian.DegreeWindowReduction.Chains

namespace DegreeWindow.Chain
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {s : State} {P Q : L k}

/-- Geometric record at the lower endpoint of a prior row. The two
multiplicities identify the common vertex in the current coordinates. -/
structure Site (s : State) (P Q : L k) : Prop where
  ell : 0 < s.ell
  height : 0 < s.b
  above : s.a < s.b*s.ell
  slope : 0 < s.y
  pair : ∃ c : k, c ≠ 0 ∧ jac P Q = single (0,0) c
  prior : ∃ (r t : ℤ) (p T : ℕ) (B E : k[X]),
    0 < r ∧ 0 < p ∧ r+t=T ∧
    r*((s.a:ℤ)+(1-(s.ell:ℤ))*s.b)+t*s.b=p ∧
    (r+t)*s.y=r*s.ell*((s.y:ℤ)-s.x) ∧
    RowAt r t P (2*p) B ∧ RowAt r t Q (3*p) E ∧
    B.rootMultiplicity 0=2*s.b ∧ E.rootMultiplicity 0=3*s.b ∧ StepOrder B s.steps

theorem Site.vertices (h : Site s P Q) :
    let x := (s.a:ℤ)+(1-(s.ell:ℤ))*s.b
    P.coeff (2*x,2*s.b) ≠ 0 ∧ Q.coeff (3*x,3*s.b) ≠ 0 := by
  obtain ⟨r,t,p,T,B,E,hr,_,_,hw,_,hp,hq,op,oq,_⟩ := h.prior
  dsimp only
  constructor
  · exact (hp.low_endpoint hr.ne' op (i := 2*((s.a:ℤ)+(1-(s.ell:ℤ))*s.b))
      (by push_cast; linear_combination 2*hw)).1
  · exact (hq.low_endpoint hr.ne' oq (i := 3*((s.a:ℤ)+(1-(s.ell:ℤ))*s.b))
      (by push_cast; linear_combination 3*hw)).1

end DegreeWindow.Chain
