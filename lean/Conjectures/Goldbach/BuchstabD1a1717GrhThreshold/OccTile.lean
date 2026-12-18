import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHigh
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccSlice

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Tile.lean.
The last cut has moved to one third.
-/

/-! The fine geometric partition used before applying the upper bound sieve. -/
open Finset
open scoped Classical
noncomputable section
namespace OC.Tile
variable {r : ℕ}

def index (p : ℕ) : ℕ := Nat.log 2 (p^1000000)
def indices (r k : ℕ) := Fintype.piFinset (fun _ : Fin r => range (k*1000000+1))
def row (j L t : ℕ) : Finset ℕ :=
  (primes L (edge j) (edge (j+1))).filter fun p => index p = t
def bottom (T : Finset ℕ) := if h : T.Nonempty then T.min' h - 1 else 0
def top (T : Finset ℕ) := if h : T.Nonempty then T.max' h else 0
def tile (g : Fin r → ℕ) (L : ℕ) (t : Fin r → ℕ) : EXBrick.Brick r :=
  ⟨fun i => bottom (row (g i) L (t i)), fun i => top (row (g i) L (t i))⟩

def retained (g : Fin r → ℕ) (L n : ℕ) :=
  (shell g L).filter fun q =>
    (L:ℝ)^(1-Grid.step n/2) ≤ (val q:ℝ) ∧ (L:ℝ)^(0.7:ℝ) ≤ (L-val q:ℕ)
def good (g : Fin r → ℕ) (k L n : ℕ) :=
  (indices r k).filter fun t => ∃ q ∈ retained g L n, q ∈ (tile g L t).points L
structure Fine (b : EXBrick.Brick r) (H : ℕ) : Prop where
  ge : ∀ j, (H:ℝ)^(0.08:ℝ) ≤ b.lo j
  ord : ∀ j, b.lo j ≤ b.hi j
  ratio : ∀ j, (b.hi j:ℝ) ≤ 1.000002 * (b.lo j:ℝ)
  le : ∀ j, b.hi j ≤ H
def outer (g : Fin r → ℕ) (L n : ℕ) :=
  window g L 0 0.00002 n ∪ window g L 0.9989 1.0001 n

end OC.Tile
end
