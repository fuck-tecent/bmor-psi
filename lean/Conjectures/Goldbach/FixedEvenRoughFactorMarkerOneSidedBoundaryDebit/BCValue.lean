import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BCFaces
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BSResult

open Finset Filter
open scoped Topology
namespace Marker
open Debit

theorem exact_value : value = MarkerConst.total := by
  have hb : 0 ≤ β := by norm_num [β]
  have hu : β < 1 := by norm_num [β]
  have hr : 0 ≤ ρ := by norm_num [ρ,ν]
  have hs : ρ < 1 := by norm_num [ρ,ν]
  unfold value main MarkerConst.total MarkerConst.entry
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [block_eq k 0 hb hu,block_eq k 1 hb hu,block_eq k 2 hb hu,
    block_eq k 2 hr hs,block_eq k 3 hb hu]
  rfl

theorem model_constant : Tendsto Boundary.model atTop (𝓝 MarkerConst.total) :=
  exact_value ▸ model_limit

end Marker
