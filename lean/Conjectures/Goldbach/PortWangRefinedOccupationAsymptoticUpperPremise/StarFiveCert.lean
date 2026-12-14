import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock0
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock1
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock2
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock3
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock4
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock5
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock6
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock7
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock8
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock9
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveBlock10
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarFiveTotal

/-! Certified sum of the rounded contributions of size 5. -/
namespace OC.Star.Five

theorem bound : Estimate 5 ((21720542175:ℝ)/10^12) := by
  have hp : Piece (testRow mesh) 0 48 21720542175 :=
    (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join (Piece.join block0 block1) block2) block3) block4) block5) block6) block7) block8) block9) block10)
  obtain ⟨_,H,h⟩ := hp
  intro P Fs x w F hm hf
  exact total grid H (Ledger.done (f:=row mesh H) h) (by decide) hm hf

end OC.Star.Five
