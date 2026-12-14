import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshBi
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshHB
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshTile
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshSharp
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshMedium
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshLarge
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshTriRaw
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshTriLog
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshTriPiece
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshTriKer
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.MeshTriPay

/-! Close all boxes of the fourth-order identity and restore sharp endpoints. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace ABL.Mesh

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


end ABL.Mesh
end
