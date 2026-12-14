import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CorrDefs

open Finset
noncomputable section
namespace Slope

namespace Data
variable (p : Data)


def js : Finset ℕ := Icc 0 ⌊2*p.X^210⌋₊
def bin (u : ℕ) : ℕ := ⌊p.X^210 * p.X^10923 / (u:ℝ)⌋₊
def coeff (f u y s : ℕ) (h : ℤ) : ℤ :=
  h * (p.d u y + (p.b:ℤ)*y*p.res u (p.nth f u y) s)
def smooth (j y s t : ℕ) (h : ℤ) : ℂ :=
  e ((h:ℝ)*p.A*j/((p.b:ℝ)*y*p.a*s*t*p.X^210*p.X^10923))
def weight (j y s t : ℕ) (h : ℤ) : ℂ :=
  p.L s * wave p.D (s*t) h * p.smooth j y s t h
def phase (f u y s t : ℕ) (h : ℤ) : ℂ :=
  invPhase (p.b*y*s) (p.coeff f u y s h) t
def atom (f u y s t : ℕ) (h : ℤ) : ℂ :=
  p.weight (p.bin u) y s t h * p.phase f u y s t h
def outer (f u y t : ℕ) : ℂ := p.α (p.nth f u y) * star (p.α y) * star (p.L t)
def inner (f u y t : ℕ) (h : ℤ) : ℂ :=
  ∑ s ∈ (p.ss (p.nth f u y)).erase t, p.atom f u y s t h
def piece (f u y : ℕ) (h : ℤ) : ℂ :=
  ∑ t ∈ p.ss y, p.outer f u y t * p.inner f u y t h
def osc (f : ℕ) (h : ℤ) : ℂ :=
  ∑ y ∈ p.Y, ∑ u ∈ p.U, if p.valid f u y then p.piece f u y h else 0

end Data
end Slope
end
