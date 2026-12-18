import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTile

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileBill.lean.
The last cut has moved to one third.
-/

open Finset WangSieve
open scoped Classical
noncomputable section
namespace OC.Tile
variable {r : ℕ}

def PerBrick (k L r : ℕ) : Prop :=
  ∀ b : EXBrick.Brick r, b.Valid (2^k) →
    ((b.candidates L).card:ℝ) ≤ (6.778 + (if b.Central (2^k) L then 0 else 2.222)) *
      EXBrick.brPrice L * ((b.points L).card:ℝ) + Wang2.Pack.save (2^k) 30

def charge (g : Fin r → ℕ) (L n : ℕ) :=
  EXBrick.brPrice L * (6.778 * ((window g L 0 1.0001 n).card:ℝ) +
    2.222 * ((outer g L n).card:ℝ))

end OC.Tile
end
