import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalTheorem

theorem Conjectures.Goldbach.GouRatiosLegendreChebyshev : (by
  classical
  exact
    let P := fun (p : ℕ) (z : ℂ) => (p : ℂ) ^ (-1 - z)
    let A := fun (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p then
      ((1 - P p (c + d)) * (1 - P p (b + c) - P p (a + d) + P p (c + d))) /
        ((1 - P p (b + c)) * (1 - P p (a + d))) else 1
    let iz := fun (s : ℂ) => if s = 1 then 0 else (riemannZeta s)⁻¹
    let Y := fun (a b c d : ℂ) => riemannZeta (1 + a + b) * riemannZeta (1 + c + d) *
      iz (1 + a + d) * iz (1 + b + c) * A a b c d
    let Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I)
    let G := fun (s : ℂ) => (Real.pi : ℂ) ^ (s-1/2) * Complex.Gamma ((1-s)/2) / Complex.Gamma (s/2)
    let R := fun (ω : ℝ) => ∀ ε : ℝ, 0 < ε → ∃ C Q₀ : ℝ, 0 < C ∧ 2 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ a b u v : ℂ, 1/Real.log Q ≤ a.re → a.re ≤ 1/16 →
        1/Real.log Q ≤ b.re → b.re ≤ 1/16 → max |a.im| |b.im| ≤ Q ^ (1/2 : ℝ) →
        let r := min (1/100) (min (a.re/2) (b.re/2))
        ‖u‖ ≤ r → ‖v‖ ≤ r →
        let f := fun x : ℝ => Z (a+u) x * Z (b+v) (-x) / (Z a x * Z b (-x))
        let g := fun x : ℝ => G (1/2+a+u+(x:ℂ)*Complex.I) * G (1/2+b+v-(x:ℂ)*Complex.I)
        IntervalIntegrable f MeasureTheory.volume 0 Q ∧
        ‖(∫ x in (0:ℝ)..Q, f x) - (Q:ℂ) * Y (a+u) (b+v) a b -
          Y (-b-v) (-a-u) a b * (∫ x in (0:ℝ)..Q, g x)‖ ≤ C * Q ^ (1-ω+ε)
    ∀ ω : ℝ, 0 < ω → ω ≤ 1/2 → R ω → RiemannHypothesis →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        |(∑ k ∈ Finset.Ioc (n^2) ((n+1)^2), (ArithmeticFunction.vonMangoldt k : ℝ)) -
          (2*(n:ℝ)+1)| ≤ C * (n:ℝ) ^ (1-ω/3+ε)) := by
  intro P A iz Y Z G R ω hω hω2 hR hRH ε hε
  exact GouLegendre.legendre_from_RC hω hω2 hR hRH hε
