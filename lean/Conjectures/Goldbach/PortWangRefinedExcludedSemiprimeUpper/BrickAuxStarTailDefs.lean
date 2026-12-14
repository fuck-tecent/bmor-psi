import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarLong

/- BrickAuxStarTailDefs -/
section

/-! Geometric cells for summing the cost of odd rejected sets of size
at least seven. Based on WeakChenLi2026S2SieveLower.TailSum and TailGrid,
Goldbach-Proofs (Apache-2.0). -/
open Wang2.Tail
noncomputable section
namespace EXBrick.Star

def major (b m : ℝ) :=
  1.072 * m^5 / 120 * charge (width (3*0.03794-2*b) b) / (0.65081 - 4.5*b)

def edge (i : ℕ) := (0.03794:ℝ) * (1.01:ℝ)^i

def cell (i : ℕ) := 0.01001 * major (edge (i+1)) (1.654 - i/101)

end EXBrick.Star
end

end
