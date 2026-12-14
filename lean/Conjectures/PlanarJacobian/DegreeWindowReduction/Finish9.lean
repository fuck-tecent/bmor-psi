import Conjectures.PlanarJacobian.DegreeWindowReduction.Shift9
import Conjectures.PlanarJacobian.DegreeWindowReduction.Slope9
import Conjectures.PlanarJacobian.DegreeWindowReduction.Laurent9

noncomputable section
namespace DegreeWindow
open LaurentAudit AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

theorem from_edge9 {P Q : Plane k} (s : Standard P Q 9 27) (e : Edge9 P Q) : False := by
  obtain ⟨c,hc,hj⟩ := rotated_bracket (P := P) (Q := Q) s.jacobian
  obtain ⟨β,α,ha,p,q⟩ := e.rows
  have h : jac (twice P β α) (twice Q β α) = single (0,0) c := by
    unfold twice
    rw [shiftMap_jac,shiftMap_jac,hj,shiftMap_constant,shiftMap_constant]
  have pf : AfterThree (twice P β α) 2 := p.after ha (shiftMap_spec α _)
  have qf : AfterThree (twice Q β α) 3 := q.after ha (shiftMap_spec α _)
  have hp := twice_height (P := P) (n := 18) β α (fun u hu => (s.left _ hu).1)
  have hq := twice_height (P := Q) (n := 27) β α (fun u hu => (s.right _ hu).1)
  have low := lowerLine9 pf.cap qf.cap pf.left qf.left pf.low qf.low hc h
  apply excludeLaurent9 hc h _ _ pf.right qf.right pf.left
  · intro u hu
    exact ⟨(pf.strip u hu).1,(pf.strip u hu).2,hp _ hu,low _ hu⟩
  · intro u hu
    exact ⟨(qf.strip u hu).1,(qf.strip u hu).2,hq _ hu⟩

end DegreeWindow
