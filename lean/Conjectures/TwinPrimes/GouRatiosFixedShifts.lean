import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Physical

theorem Conjectures.TwinPrimes.GouRatiosFixedShifts : (by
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
    let S := fun h : ℕ => (2 : ℝ) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    ∀ ω : ℝ, 0 < ω → ω ≤ 1/2 → R ω → RiemannHypothesis →
      ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |(∑ n ∈ Finset.range (⌊X⌋₊+1), (ArithmeticFunction.vonMangoldt n : ℝ) *
        (ArithmeticFunction.vonMangoldt (n+h) : ℝ)) - X * (if Even h then S h else 0)| ≤ C * X ^ (1-ω+ε)) := by
  intro P A iz Y Z G R S ω hω hω' hRC hRH h hh ε hε
  by_cases he : Even h
  · simp only [he, ite_true]
    exact GouFixed.Physical.even_shift hω hω' hRC hRH hh he hε
  · simp only [he, ite_false, mul_zero, sub_zero]
    exact GouFixed.odd_shift h he ω ε hω' hε
