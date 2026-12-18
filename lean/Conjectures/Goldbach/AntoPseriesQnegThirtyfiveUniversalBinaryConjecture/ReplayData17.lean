import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds17 : Block := [[1, 1, 3], [3, 5, 5], [5, 5, 5], [2, 6, 6], [3, 3, 10], [2, 6, 8], [1, 4, 10], [4, 4, 11], [2, 6, 11], [0, 4, 7], [0, 3, 9], [5, 6, 11], [0, 0, 12], [5, 7, 11], [0, 10, 10], [0, 7, 12], [3, 12], [3, 3], [4, 5], [7, 7], [2, 10], [2, 12]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result17 : Totals := ⟨444, 72728451611113530569797, 98817533975786081773569, 563706345081170032867⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells17 : check seeds17 result17 := by decide +kernel

end Disc35.ReplayData
