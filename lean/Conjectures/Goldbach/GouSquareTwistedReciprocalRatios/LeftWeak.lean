import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Left
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.LeftDiagonal
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.LeftWeakCore

namespace GoldbachSquareRatios

theorem weak_bound (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ) (k l : ℕ) (a b : ℝ) (z : ℂ),
      2 ≤ U → 1 ≤ k → 1 ≤ l → |a| ≤ U → |b| ≤ U → η / 2 ≤ z.re →
      ‖integralError U k l a b z‖ ≤ C * U ^ (1 + ε) * (1 + |z.im|) ^ (2 : ℝ) :=
  weak_bound_of_inputs invZeta_bound diagonal_bound η ε hη hε

end GoldbachSquareRatios
