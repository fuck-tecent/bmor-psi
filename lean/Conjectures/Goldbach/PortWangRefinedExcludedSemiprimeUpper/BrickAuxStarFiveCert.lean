import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock0
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock1
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock2
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock3
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock4
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock5
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock6
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock7
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock8
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock9
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveBlock10
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveTotal

/- BrickAuxStarFiveCert -/
section

/-! Certified sum of the rounded contributions of size 5. -/
namespace EXBrick.Star.Five

theorem bound : Estimate 5 ((21720542175:ℝ)/10^12) := by
  have hp : Piece (testRow mesh) 0 48 21720542175 :=
    (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join block0 block1) block2) block3) block4) block5) block6) block7) block8) block9) block10)
  obtain ⟨_,H,h⟩ := hp
  intro P Fs x w F hm hf
  exact total grid H (Ledger.done (f:=row mesh H) h) (by decide) hm hf

end EXBrick.Star.Five

end
