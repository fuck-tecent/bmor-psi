import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxCore
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise

/- BrickAuxBrick -/
section

open Finset Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight assess)
open scoped Classical
noncomputable section
namespace EXBrick

variable {r : ℕ}

def segment (L u v : ℕ) : Finset ℕ :=
  (Ioc u v).filter fun p => p.Prime ∧ L.Coprime p

structure Brick (r : ℕ) where
  lo : Fin r → ℕ
  hi : Fin r → ℕ

namespace Brick

def side (b : Brick r) (L : ℕ) (j : Fin r) := segment L (b.lo j) (b.hi j)
def points (b : Brick r) (L : ℕ) := Fintype.piFinset (b.side L)

structure Valid (b : Brick r) (H : ℕ) : Prop where
  ge : ∀ j, (H:ℝ)^(0.08:ℝ) ≤ b.lo j
  ord : ∀ j, b.lo j ≤ b.hi j
  twice : ∀ j, b.hi j ≤ 2*b.lo j
  le : ∀ j, b.hi j ≤ H
  size : val b.hi ≤ 2*H

structure Central (b : Brick r) (H L : ℕ) : Prop where
  bot : H ≤ 400000*val b.lo
  top : 1000*val b.hi ≤ 999*L

def candidates (b : Brick r) (L : ℕ) :=
  (b.points L).filter fun q => val q < L ∧ (L-val q).Prime ∧ (L:ℝ)^(0.7:ℝ) ≤ (L-val q:ℕ)

def err (b : Brick r) (L d : ℕ) := ∑ q ∈ b.points L, hbKernel L d (val q)

def bill (b : Brick r) (H L : ℕ) (w : Weight) := assess H w (b.err L)

end Brick
end EXBrick
end

end
