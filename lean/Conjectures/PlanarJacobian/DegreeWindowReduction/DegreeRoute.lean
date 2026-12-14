import Conjectures.PlanarJacobian.DegreeWindowReduction.Initial8
import Conjectures.PlanarJacobian.DegreeWindowReduction.Finish9

noncomputable section
namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- Conditions still needed from the geometric construction of a chain.
The arithmetic path alone does not identify the polynomial rows. -/
structure MarkedChain (P Q : Plane k) (a b : ℕ) : Prop where
  complete : Chain.Complete (Chain.start a b)
  first : a = 8 → b = 28 → Chain.Step (Chain.start 8 28) 1 0 7 → Edge8 P
  second : a = 9 → b = 27 → Chain.Step (Chain.start 9 27) 9 24 0 →
    Chain.Step (Chain.next (Chain.start 9 27) 0 3) 1 0 8 → Edge9 P Q

/-- Conditional reduction after rectangular normalization. -/
theorem reduce_marked {P Q : Plane k} {a b : ℕ} (s : Standard P Q a b)
    (m : MarkedChain P Q a b) (F : Fin 2 → Plane k)
    (h0 : 0 < (F 0).totalDegree) (h1 : 0 < (F 1).totalDegree)
    (deg : (bind₁ F P).totalDegree = 72) : Output k := by
  obtain ⟨_,_,cases'⟩ := classify_standard s m.complete F h0 h1 deg
  rcases cases' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact from_edge8 s (m.first rfl rfl (Chain.chain_8_28 m.complete))
  · obtain ⟨e₁,e₂⟩ := Chain.chain_9_27 m.complete
    exact (from_edge9 s (m.second rfl rfl e₁ e₂)).elim

end DegreeWindow
