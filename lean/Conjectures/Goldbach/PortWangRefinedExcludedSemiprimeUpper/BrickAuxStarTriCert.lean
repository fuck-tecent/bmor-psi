import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriBlock0
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriBlock1
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriTotal

/- BrickAuxStarTriCert -/
section

/-! Certified sum of the rounded contributions of size 3. -/
namespace EXBrick.Star.Tri

theorem bound : Estimate 3 ((21038572304:ℝ)/10^12) := by
  have hp : Piece (testRow mesh) 0 161 21038572304 :=
    (Piece.join block0 block1)
  obtain ⟨_,H,h⟩ := hp
  intro P Fs x w F hm hf
  have hrow : (fun i => testRow mesh i (H i)) = row mesh H := rfl
  rw [hrow] at h
  exact total grid H (Ledger.done h) (by decide) hm hf

end EXBrick.Star.Tri

end
