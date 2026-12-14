import Conjectures.Erdos.P838.Extract
import Conjectures.Erdos.P838.GeoSpliceCount

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Erdos838

theorem splice_estimate : Contract.Splice := by
  intro P A B s hP ha hb hsep hgap p hp q hq
  exact rooted_product_log_le hP ha hb hsep hp hq hgap

theorem extraction : Extraction := Contract.extraction splice_estimate

theorem reduce_to_restriction (hR : Restriction) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => Real.log (f n : ℝ) / Real.log (n : ℝ) ^ 2)
      atTop (𝓝 c) :=
  convergence (fun _ h => numConvex_le_prodCount_add_one h.inj) extraction hR

end Erdos838
