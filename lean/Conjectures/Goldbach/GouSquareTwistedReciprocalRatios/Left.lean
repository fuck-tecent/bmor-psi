import Main
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.LeftCore

namespace GoldbachSquareRatios

theorem invZeta_analytic : AnalyticOnNhd ℂ invZeta {s : ℂ | 1 / 2 < s.re} :=
  invZeta_analytic_of_RH riemannHypothesis

theorem invZeta_bound (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + d ≤ s.re →
      ‖invZeta s‖ ≤ C * (1 + |s.im|) ^ ε :=
  invZeta_bound_of_RH riemannHypothesis d ε hd hε

end GoldbachSquareRatios
