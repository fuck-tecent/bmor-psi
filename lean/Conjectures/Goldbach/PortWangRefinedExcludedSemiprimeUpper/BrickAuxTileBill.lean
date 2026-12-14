import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTile

/- BrickAuxTileBill -/
section

open Finset WangSieve
open scoped Classical
noncomputable section
namespace EXBrick.Tile
variable {r : ℕ}

def PerBrick (k L r : ℕ) : Prop :=
  ∀ b : Brick r, b.Valid (2^k) →
    ((b.candidates L).card:ℝ) ≤ (6.778 + (if b.Central (2^k) L then 0 else 2.222)) *
      brPrice L * ((b.points L).card:ℝ) + Wang2.Pack.save (2^k) 30

def charge (g : Fin r → ℕ) (L n : ℕ) :=
  brPrice L * (6.778 * ((window g L 0 1.0001 n).card:ℝ) +
    2.222 * ((outer g L n).card:ℝ))

end EXBrick.Tile
end

end
