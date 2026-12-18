import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds14 : Block := [[1, 2, 2], [4, 5, 5], [2, 4, 7], [1, 4, 6], [1, 4, 7], [1, 6, 6], [0, 0, 6], [4, 5, 10], [0, 0, 9], [2, 7, 11], [4, 8, 9], [7, 7, 7], [0, 7, 11], [3, 3, 12], [0, 5, 12], [5, 10, 10], [7, 9, 11], [2, 13], [7, 9], [8, 11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result14 : Totals := ⟨366, 68945352170434700708602, 50361912576435273102144, 327445299968888595629⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells14 : check seeds14 result14 := by decide +kernel

end Disc35.ReplayData
