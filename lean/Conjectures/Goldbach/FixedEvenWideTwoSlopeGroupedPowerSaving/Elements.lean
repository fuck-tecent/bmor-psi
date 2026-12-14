import Mathlib

/-! Parameters and finite moments for the two-slope estimate.
The auxiliary real parameter X is the 60000th root of the original x. -/

open Finset
noncomputable section
namespace Slope

def dy (Y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*Y⌋₊).filter fun n => Y < (n : ℝ)

def vec (k : ℕ) (A : Finset ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ => A)

def den {k : ℕ} (z : Fin k → ℕ) : ℕ := ∏ i, z i

def num {k : ℕ} (z : Fin k → ℕ) : ℕ :=
  ∑ i, ∏ j ∈ univ.erase i, z j

def diff {k : ℕ} (z w : Fin k → ℕ) : ℤ :=
  (num z : ℤ) * den w - (num w : ℤ) * den z

def hits (k : ℕ) (A : Finset ℕ) (d : ℕ) (c : ℤ) : ℝ :=
  ∑ z ∈ vec k A, ∑ w ∈ vec k A, if (d : ℤ) ∣ c * diff z w then (1 : ℝ) else 0

def energy (k : ℕ) (A : Finset ℕ) {d : ℕ} (f : ℕ → ZMod d) : ℝ :=
  ∑ z ∈ vec k A, ∑ w ∈ vec k A,
    if (∑ i, f (z i)) = ∑ i, f (w i) then (1 : ℝ) else 0

def exactCount (k : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ z ∈ vec k A, ∑ w ∈ vec k A, if diff z w = 0 then (1 : ℝ) else 0

end Slope
end
