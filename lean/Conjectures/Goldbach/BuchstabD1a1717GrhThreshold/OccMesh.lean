import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccCore

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Mesh.lean.
The last cut has moved to one third.
-/

/-! Upper sums of the logarithmic density. An extra mesh width in the
last coordinate accounts for both ends of the product interval. -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OC.Grid

variable {d : ℕ}

def step (n : ℕ) : ℝ := 1/n
def cells (d n : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ => range n

def left (n : ℕ) (i : Fin d → ℕ) (j : Fin d) : ℝ := (i j:ℝ) / n
def right (n : ℕ) (i : Fin d → ℕ) (j : Fin d) : ℝ := ((i j:ℝ)+1) / n
def remLo (n : ℕ) (i : Fin d → ℕ) := lastExp (right n i) - step n
def remHi (n : ℕ) (i : Fin d → ℕ) := lastExp (left n i) + step n
def rect (n : ℕ) (i : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j => Set.Ico (left n i j) (right n i j)

def keep (g : Fin (d+1) → ℕ) (n : ℕ) (i : Fin d → ℕ) : Prop :=
  (∀ j : Fin d, 0.08 ≤ left n i j ∧ edge (g j.castSucc) ≤ right n i j ∧
    left n i j ≤ edge (g j.castSucc + 1)) ∧
  0.08 ≤ remLo n i ∧ edge (g (Fin.last d)) ≤ remHi n i ∧
    remLo n i ≤ edge (g (Fin.last d)+1)

def active (g : Fin (d+1) → ℕ) (n : ℕ) := (cells d n).filter (keep g n)
def value (n : ℕ) (i : Fin d → ℕ) :=
  (∏ j, 1 / left n i j) * (1 / remLo n i)
def fee (n : ℕ) (i : Fin d → ℕ) :=
  (∏ j, (right n i j - left n i j) / left n i j) * (1 / remLo n i)
def total (g : Fin (d+1) → ℕ) (n : ℕ) := ∑ i ∈ active g n, fee n i
def approx (g : Fin (d+1) → ℕ) (n : ℕ) (t : Fin d → ℝ) :=
  ∑ i ∈ active g n, (rect n i).indicator (fun _ => value n i) t

end OC.Grid
end
