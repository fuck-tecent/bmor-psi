import Mathlib

/-!
Coordinates and tests for the two-cusp argument.
For a point (u,y,x), the bottom row is (u,uy) and the top row is
(xu,xuy-1/u). The coordinate u is kept away from zero on every seed.
-/
noncomputable section
open MeasureTheory Finset ComplexConjugate
namespace Dwork.Tau.Mean.Geom

abbrev Point := ℝ × ℝ × ℝ
abbrev Beta := ℝ × ℝ → ℂ

structure GoodBeta (β : Beta) : Prop where
  measurable : Measurable β
  bound : ∀ t, ‖β t‖ ≤ 1
  support : ∀ t, β t ≠ 0 → 1 / 8 ≤ t.1 ∧ t.1 ≤ 8 ∧ |t.2| ≤ 1000

def seed (T : ℝ) (φ : ℝ → ℂ) (β : Beta) (p : Point) : ℂ :=
  if 0 ≤ p.2.2 ∧ p.2.2 < 1 then
    φ p.2.2 * β (p.1 / Real.sqrt T, p.2.1)
  else 0

def J (β₁ β₂ : Beta) (v : ℝ) : ℂ :=
  ∫ u : ℝ, ∫ u' : ℝ, ∫ y : ℝ, β₁ (u,y) * conj (β₂ (u',y-v/(u*u')))

def f (M x : ℝ) : ℝ :=
  (max (5 - M * |x - (round x : ℝ)|) 0 -
    max (3 - M * |x - (round x : ℝ)|) 0) / 2 - 8 / M

def g (M x : ℝ) : ℝ := f M x + 8 / M
def fc (M x : ℝ) : ℂ := f M x

def units (c : ℕ) : Finset ℕ :=
  (range c).filter (fun d => Nat.Coprime d c)

def lam (M : ℝ) (c : ℤ) : ℝ :=
  ∑ d ∈ units c.natAbs, f M (-(d:ℝ)/(c:ℝ)) * f M ((d.gcdA c.natAbs:ℝ)/(c:ℝ))

def levels (R : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*R⌋₊).filter (fun r => R ≤ (r:ℝ) ∧ (r:ℝ) < 2*R)

end Dwork.Tau.Mean.Geom
