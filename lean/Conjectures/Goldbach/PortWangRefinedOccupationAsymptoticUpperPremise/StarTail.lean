import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarTailGrid
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarTailCert

/-! Uniform cost of all rejected odd sets containing at least seven elements. -/

namespace OC.Star

theorem long_estimate_fine : LongEstimate 0.0068607622 := by
  intro P Fs x w F hm h
  exact (grid_sum hm h).trans grid_cert_fine

theorem long_estimate : LongEstimate 0.00687 := by
  intro P Fs x w F hm h
  exact (grid_sum hm h).trans grid_cert

end OC.Star
