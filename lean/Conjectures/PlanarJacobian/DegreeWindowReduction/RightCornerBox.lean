import Conjectures.PlanarJacobian.DegreeWindowReduction.Standard
import Mathlib.Tactic.Ring

namespace DegreeWindow
open MvPolynomial
variable {k : Type*} [Field k]

/-- A coordinatewise upper bound with an occupied common corner. -/
structure Box (P : MvPolynomial (Fin 2) k) (u v : ℕ) : Prop where
  bound : ∀ e ∈ P.support, e 0 ≤ u ∧ e 1 ≤ v
  corner : ∃ e ∈ P.support, e 0 = u ∧ e 1 = v

private theorem box_scale {u v w z r s : ℕ} (par : u*z = v*w)
    (dp : u*r+v*s = 72) (dq : w*r+z*s = 108) :
    ∃ a b : ℕ, u = 2*a ∧ v = 2*b ∧ w = 3*a ∧ z = 3*b := by
  have x : u*108 = w*72 := by
    calc
      u*108 = u*(w*r+z*s) := by rw [dq]
      _ = w*(u*r+v*s) := by rw [Nat.mul_add, ← Nat.mul_assoc u z, par]; ring
      _ = w*72 := by rw [dp]
  have y : v*108 = z*72 := by
    calc
      v*108 = v*(w*r+z*s) := by rw [dq]
      _ = z*(u*r+v*s) := by rw [Nat.mul_add, ← Nat.mul_assoc v w, ← par]; ring
      _ = z*72 := by rw [dp]
  exact ⟨u/2, v/2, by omega⟩

theorem Box.scale {P Q : MvPolynomial (Fin 2) k} {u v w z : ℕ}
    (p : Box P u v) (q : Box Q w z) (par : u*z = v*w)
    (F : Fin 2 → MvPolynomial (Fin 2) k)
    (h₀ : 0 < (F 0).totalDegree) (h₁ : 0 < (F 1).totalDegree)
    (dp : (bind₁ F P).totalDegree = 72) (dq : (bind₁ F Q).totalDegree = 108) :
    ∃ a b : ℕ, u = 2*a ∧ v = 2*b ∧ w = 3*a ∧ z = 3*b := by
  rw [rectangle_degree P u v p.bound p.corner F h₀ h₁] at dp
  rw [rectangle_degree Q w z q.bound q.corner F h₀ h₁] at dq
  exact box_scale par dp dq

end DegreeWindow
