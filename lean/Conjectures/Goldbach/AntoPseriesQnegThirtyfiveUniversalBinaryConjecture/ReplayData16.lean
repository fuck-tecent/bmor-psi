import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds16 : Block := [[3, 4, 5], [3, 3, 7], [1, 1, 7], [1, 2, 8], [2, 6, 7], [2, 7, 7], [0, 2, 4], [1, 5, 11], [1, 6, 9], [0, 2, 9], [3, 7, 11], [0, 5, 10], [5, 7, 10], [0, 8, 11], [2, 11, 11], [1, 7, 12], [3, 6, 12], [8, 8, 11], [0, 5], [3, 7], [8, 9], [9, 11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result16 : Totals := ⟨407, 0, 64317715393701850712152, 278936516929173255283⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells16 : check seeds16 result16 := by decide +kernel

end Disc35.ReplayData
