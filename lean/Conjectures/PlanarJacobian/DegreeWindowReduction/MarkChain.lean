import Conjectures.PlanarJacobian.DegreeWindowReduction.StandardCut
import Conjectures.PlanarJacobian.DegreeWindowReduction.RecordEdges
import Conjectures.PlanarJacobian.DegreeWindowReduction.LowerEdge9
import Conjectures.PlanarJacobian.DegreeWindowReduction.LowerPaths
import Conjectures.PlanarJacobian.DegreeWindowReduction.ResidueFinish
import Conjectures.PlanarJacobian.DegreeWindowReduction.Rectangularize
import Conjectures.PlanarJacobian.DegreeWindowReduction.DegreeRoute

namespace DegreeWindow
open Chain MvPolynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

theorem mark_chain {P Q : Plane k} {a b : ℕ} (s : Standard P Q a b) :
    ∃ P' Q' : Plane k, Standard P' Q' a b ∧ MarkedChain P' Q' a b := by
  obtain ⟨F,G,t,corner⟩ := s.diagonal_center
  have record := t.record
  refine ⟨F,G,t,record.complete,?_,?_⟩
  · rintro rfl rfl _
    obtain ⟨α,ha,h⟩ := t.upper8_of_face record.upper8.1 record.upper8.2
    obtain ⟨c,hc,hj⟩ := rotated_bracket (P := F) (Q := G) t.jacobian
    exact record.edge8 (h.paths ha hc hj corner)
  · rintro rfl rfl _ _
    exact t.edge9 (record.edge9 (fun site => site.resolve.2 rfl)
      (record.lower9 t.jacobian corner))

/-- The original inverse substitution remains a witness for the degree
identity because the two occupied rectangles have identical dimensions. -/
theorem reduce_window {U V : Plane k} (hu : U.totalDegree = 72)
    (hv : V.totalDegree = 108) (hj : IsUnit (bracket U V)) (bad : ¬ invertiblePair U V) :
    Output k := by
  obtain ⟨P,Q,F,a,b,s,h0,h1,restore,_⟩ := normalize hu hv hj bad
  obtain ⟨P',Q',s',m⟩ := mark_chain s
  apply reduce_marked s' m F h0 h1
  rw [rectangle_degree P' (2*a) (2*b) s'.left s'.leftTop F h0 h1,
    ← rectangle_degree P (2*a) (2*b) s.left s.leftTop F h0 h1,restore,hu]

end DegreeWindow
