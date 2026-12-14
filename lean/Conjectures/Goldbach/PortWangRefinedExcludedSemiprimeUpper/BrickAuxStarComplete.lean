import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarPack
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarSum
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTail
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarOne
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriCert
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveCert
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHighReady

/- BrickAuxStarComplete -/
section

/-! Price the odd stopping sets and allocate all the surviving terms. -/
open Filter
namespace EXBrick.Star

theorem fee_bound {η : ℝ} (hη : 0 < η) (hη' : η < 1/10^10) :
    ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L → EXBrick.High.FeeOK k L η pass :=
  fee_ok (a := 0.0018) (b := ((21038572304:ℝ)/10^12)) (c := ((21720542175:ℝ)/10^12))
    (d := 0.00687) (by norm_num) one_estimate Tri.bound Five.bound long_estimate hη hη'

theorem feasible : EXBrick.High.Feasible := by
  intro η hη hη'
  filter_upwards [fee_bound hη hη'] with k hk L s ν hn hn'
  exact ⟨pass, can_pack ν (by linarith) (by linarith), hk L s⟩

end EXBrick.Star

end
