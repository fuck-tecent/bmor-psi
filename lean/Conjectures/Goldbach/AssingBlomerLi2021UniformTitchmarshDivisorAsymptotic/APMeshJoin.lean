import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshBi
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshHB
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTile
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshSharp
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshMedium
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshLarge
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTriRaw
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTriLog
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTriPiece
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTriKer
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTriPay

/-! Close all boxes of the fourth-order identity and restore sharp endpoints. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

theorem smooth : SmoothPay := by
  have h := tri_pay (tri_ker (tri_piece (tri_log tri_raw)))
  filter_upwards [h, bi_pay, edge, von_of_boxes all_boxes, medium, large] with
    x ht hb he hv hm hl
  intro Q c b a p hQ r hr
  refine hv (he p hQ r) ?_
  intro ι _ l u w hg
  by_cases hh : ∃ i, Medium x (u i)
  · exact hm (hb p hQ hr) l u w hg hh
  · exact hl (ht p hQ r) l u w hg hh

theorem projected_bound : ProjectedBound := sharp_of_smooth smooth


end TDAP.Mesh
end
