import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.Elements

open Finset
noncomputable section
namespace Slope

def e (r : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * r)

def invPhase (m : ℕ) (c : ℤ) (t : ℕ) : ℂ :=
  e (((((c : ZMod m) * (t : ZMod m)⁻¹).val : ℕ) : ℝ) / m)

def freq (H : ℕ) : Finset ℤ := (Icc (-(H : ℤ)) (H : ℤ)).erase 0

def wave (D m : ℕ) (h : ℤ) : ℂ :=
  (∑ i ∈ range D, e (-(h : ℝ) * i / m)) ^ 2 / ((D : ℂ) * m)

def tri (D : ℕ) (F : ℕ → ℂ) : ℂ :=
  (D : ℂ)⁻¹ * ∑ i ∈ range D, ∑ j ∈ range D, F (i+j)

def hit (s r k : ℕ) : ℂ := if Nat.ModEq s k r then 1 else 0

def center (s r k : ℕ) : ℂ := hit s r k - (s : ℂ)⁻¹

end Slope
end
