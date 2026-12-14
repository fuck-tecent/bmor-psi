import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarGrid

/- BrickAuxStarCost -/
section

/-! Coordinates use millionths. A rate of y denotes the ratio y/800. -/
namespace EXBrick.Star
def capOK (u y : ℕ) : Bool :=
  decide (800 * (3*u) ≤ 2*y*(u+56910)+800*341460)

def Tri.L (lo : ℕ → ℕ) (i j : ℕ) : ℕ :=
  max 113820 (594900 - lo (i+1) - lo (j+1))
def Tri.U (lo : ℕ → ℕ) (i j : ℕ) : ℕ := 594900 - lo i - lo j
def Tri.skip (lo : ℕ → ℕ) (i j y : ℕ) : Bool :=
  decide (U lo i j ≤ 113820) || decide (2 * (L lo i j + 56910) ≥ 9 * lo (j+1)) ||
    decide ((2400+y) * lo (j+1) < 800 * L lo i j)

def Five.L (lo : ℕ → ℕ) (i j k l : ℕ) : ℕ :=
  max 113820 (594900 - lo (i+1) - lo (j+1) - lo (k+1) - lo (l+1))
def Five.U (lo : ℕ → ℕ) (i j k l : ℕ) : ℕ :=
  594900 - lo i - lo j - lo k - lo l
def Five.skip (lo : ℕ → ℕ) (i j k l y : ℕ) : Bool :=
  decide (U lo i j k l ≤ 113820) ||
    decide (2 * (L lo i j k l + 56910) ≥ 9 * lo (l+1)) ||
    decide ((2400+y) * lo (l+1) < 800 * L lo i j k l)

end EXBrick.Star

end
