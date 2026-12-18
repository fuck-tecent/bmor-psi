import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds05 : Block := [[2, 3, 3], [1, 1, 6], [2, 3, 9], [2, 4, 9], [1, 3, 9], [1, 4, 9], [0, 3, 4], [1, 5, 10], [2, 8, 9], [1, 8, 11], [3, 8, 11], [0, 7, 7], [4, 8, 11], [5, 8, 11], [6, 9, 10], [2, 8, 12], [10, 12], [8, 8], [0, 11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result05 : Totals := ⟨347, 66696014704258462866065, 134869052316693141229876, 307163816976462205367⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells05 : check seeds05 result05 := by decide +kernel

end Disc35.ReplayData
