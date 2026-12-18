import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds01 : Block := [[2, 2, 2], [1, 1, 8], [2, 3, 10], [1, 2, 10], [1, 3, 10], [0, 2, 5], [3, 7, 9], [2, 7, 10], [1, 7, 11], [0, 4, 9], [0, 5, 9], [1, 10, 10], [6, 8, 10], [6, 9, 9], [6, 10, 10], [0, 1], [0, 2], [0, 3], [4, 4], [2, 7], [6, 9], [7, 11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result01 : Totals := ⟨327, 0, 14043996432616655947581, 165333202328456328231⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells01 : check seeds01 result01 := by decide +kernel

end Disc35.ReplayData
