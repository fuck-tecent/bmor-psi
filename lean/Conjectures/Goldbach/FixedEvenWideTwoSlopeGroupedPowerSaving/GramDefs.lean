import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.OscDefs

open Finset
noncomputable section
namespace Slope

namespace Data
variable (p : Data)


def gram (f : ℕ) (h : ℤ) : ℝ :=
  ∑ y ∈ p.Y, ∑ u ∈ p.U, if p.valid f u y then
    ∑ t ∈ p.ss y, ‖p.inner f u y t h‖^2 else 0

def rows (f y s r : ℕ) : Finset ℕ :=
  p.U.filter (fun u => p.valid f u y ∧ ¬s ∣ p.nth f u y ∧ ¬r ∣ p.nth f u y)
def cols (y s r : ℕ) : Finset ℕ := ((p.ss y).erase s).erase r

def cross (f y s r : ℕ) (h : ℤ) : ℂ :=
  ∑ u ∈ p.rows f y s r, ∑ t ∈ p.cols y s r,
    p.atom f u y s t h * star (p.atom f u y r t h)

def subcross (f j y s r : ℕ) (h : ℤ) : ℂ :=
  ∑ u ∈ (p.rows f y s r).filter (fun u => p.bin u = j), ∑ t ∈ p.cols y s r,
    p.atom f u y s t h * star (p.atom f u y r t h)

def z (h : ℤ) (s r : ℕ) : ℤ := -h * ((r:ℤ)-s) * p.A

end Data
end Slope
end
