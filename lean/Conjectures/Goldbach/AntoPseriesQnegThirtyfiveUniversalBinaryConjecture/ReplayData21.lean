import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds21 : Block := [[1, 2, 3], [3, 4, 6], [2, 3, 8], [4, 6, 6], [2, 5, 8], [3, 7, 7], [0, 3, 3], [5, 7, 7], [3, 6, 11], [4, 7, 9], [1, 2, 12], [0, 5, 8], [0, 7, 9], [0, 9, 11], [6, 7, 11], [7, 8, 10], [4, 6, 12], [9, 9, 9], [3, 9], [4, 11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result21 : Totals := ⟨413, 0, 48173687149987705244573, 600686834947447186829⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells21 : check seeds21 result21 := by decide +kernel

end Disc35.ReplayData
