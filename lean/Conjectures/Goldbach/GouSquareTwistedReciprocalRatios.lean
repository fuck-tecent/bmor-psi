import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Assembly
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.LeftWeak
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.RightBoundary

theorem Conjectures.Goldbach.GouSquareTwistedReciprocalRatios : (by
  classical
  exact
    let Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1/2+a+(x:ℂ)*Complex.I)
    let D := fun (s : ℂ) => riemannZeta (1+s) / riemannZeta (2+2*s)
    let R := fun (η ω θ ν A B : ℝ) =>
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
        ∀ a b : ℂ, a.re=η → b.re=η → |a.im| ≤ U^θ → |b.im| ≤ U^θ →
        ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → (k:ℝ) ≤ U^ν → (l:ℝ) ≤ U^ν →
          let f := fun x : ℝ => ((l:ℂ)/k)^(2*Complex.I*(x:ℂ))/(Z a x * Z b (-x))
          IntervalIntegrable f MeasureTheory.volume 0 U ∧
          ‖(∫ x in (0:ℝ)..U, f x) - (if k=l then (U:ℂ)*D (a+b) else 0)‖ ≤
            C * U^(1-ω+ε) * ((k:ℝ)*l)^A * (1+|a.im|+|b.im|)^B
    ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∃ ω θ ν A B : ℝ, 0 < ω ∧ ω ≤ 1/2 ∧ 0 < θ ∧ 0 < ν ∧ 0 ≤ A ∧ 0 ≤ B ∧ R η ω θ ν A B) := by
  exact GoldbachSquareRatios.ofBounds GoldbachSquareRatios.invZeta_analytic
    GoldbachSquareRatios.weak_bound GouSquare.right_bound
