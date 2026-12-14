import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.DataDefs

open Finset
noncomputable section
namespace Slope

namespace Data
variable (p : Data)

def mass (u m : ℕ) : ℝ :=
  ((p.D:ℝ)⁻¹ * ∑ i ∈ range p.D, ∑ j ∈ range p.D, ‖p.block u m (i+j)‖^2)

def second : ℝ := ∑ u ∈ p.U, ∑ m ∈ range (p.q u), p.mass u m

def corr (u n y : ℕ) : ℂ :=
  p.α n * star (p.α y) * tri p.D (fun k => p.line u n k * star (p.line u y k))

def diag : ℂ := ∑ u ∈ p.U, ∑ y ∈ p.ys u, p.corr u y y
def shifts : Finset ℕ := Icc 1 ⌊2 * p.X^77⌋₊
def nth (f u y : ℕ) : ℕ := y + p.q u * f
def valid (f u y : ℕ) : Prop := y ∈ p.ys u ∧ p.nth f u y ∈ p.ys u
instance decidableValid (f u y : ℕ) : Decidable (p.valid f u y) := by
  unfold valid
  infer_instance
def off : ℂ := ∑ f ∈ p.shifts, ∑ y ∈ p.Y, ∑ u ∈ p.U,
  if p.valid f u y then p.corr u (p.nth f u y) y else 0

end Data
end Slope
end
