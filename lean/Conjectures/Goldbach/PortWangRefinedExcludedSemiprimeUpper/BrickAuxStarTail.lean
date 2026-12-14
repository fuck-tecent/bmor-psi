import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTailGrid
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTailCert

/- BrickAuxStarTail -/
section

/-! Uniform cost of all rejected odd sets containing at least seven elements. -/

namespace EXBrick.Star

theorem long_estimate_fine : LongEstimate 0.0068607622 := by
  intro P Fs x w F hm h
  exact (grid_sum hm h).trans grid_cert_fine

theorem long_estimate : LongEstimate 0.00687 := by
  intro P Fs x w F hm h
  exact (grid_sum hm h).trans grid_cert

end EXBrick.Star

end
