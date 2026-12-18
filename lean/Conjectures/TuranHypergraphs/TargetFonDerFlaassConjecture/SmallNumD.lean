import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallConvex

namespace Fdf

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem smallNumD (r : ℕ) (hr : 30 ≤ r) (hR : r ≤ 31) :
    smallRFast r = true := by
  interval_cases r <;> decide +kernel

end Fdf
