import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallConvex

namespace Fdf

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem smallNumE (r : ℕ) (hr : 32 ≤ r) (hR : r ≤ 33) :
    smallRFast r = true := by
  interval_cases r <;> decide +kernel

end Fdf
