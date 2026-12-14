import Conjectures.Goldbach.Anon13Eventual.ApQDefs

noncomputable section
namespace AP.Q
open Polynomial

/-- Remove every copy of the factor at the specified real point. -/
def restAt (p : ℝ[X]) (x : ℝ) : ℝ[X] := p /ₘ (X - C x) ^ p.rootMultiplicity x

theorem restAt_factor (p : ℝ[X]) (x : ℝ) :
    (X - C x) ^ p.rootMultiplicity x * restAt p x = p :=
  pow_mul_divByMonic_rootMultiplicity_eq p x

theorem restAt_ne {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) : (restAt p x).eval x ≠ 0 :=
  eval_divByMonic_pow_rootMultiplicity_ne_zero x hp

/-- A pole contributes the right sign of the product minus its left sign. -/
def ciAt (p q : ℝ[X]) (x : ℝ) : ℤ :=
  if q.rootMultiplicity x < p.rootMultiplicity x then
    let s := sg ((restAt p x).eval x * (restAt q x).eval x)
    s - (-1) ^ (p.rootMultiplicity x + q.rootMultiplicity x) * s
  else 0

/-- Twice the Cauchy index of the quotient with denominator p and numerator q. -/
def ci (p q : ℝ[X]) : ℤ := ∑ x ∈ p.roots.toFinset, ciAt p q x

theorem ciAt_zero_right (p : ℝ[X]) (x : ℝ) : ciAt p 0 x = 0 := by
  simp [ciAt, restAt, sg]

theorem ci_zero_left (p : ℝ[X]) : ci 0 p = 0 := by simp [ci]

theorem ci_zero_right (p : ℝ[X]) : ci p 0 = 0 := by simp [ci, ciAt_zero_right]

end AP.Q
