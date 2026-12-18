import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds13 : Block := [[4, 4, 4], [4, 4, 6], [2, 5, 6], [2, 2, 10], [1, 5, 6], [2, 4, 11], [0, 1, 5], [2, 8, 8], [1, 7, 8], [0, 5, 6], [0, 6, 6], [3, 9, 9], [6, 7, 9], [0, 10, 11], [7, 7, 9], [0, 9, 12], [4, 5, 12], [5, 12], [0, 6], [1, 8], [4, 10], [3, 4, 7], [3, 6, 6]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result13 : Totals := ⟨601, 77476527008727413984242, 92257527877891500754101, 179489545691415498701⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells13 : check seeds13 result13 := by decide +kernel

end Disc35.ReplayData
