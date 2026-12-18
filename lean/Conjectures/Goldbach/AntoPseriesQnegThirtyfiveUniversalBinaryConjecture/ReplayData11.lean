import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds11 : Block := [[3, 3, 5], [2, 4, 6], [3, 5, 7], [1, 1, 9], [1, 1, 10], [4, 5, 9], [1, 5, 8], [6, 6, 7], [0, 1, 8], [3, 7, 10], [2, 9, 9], [2, 9, 10], [0, 1, 12], [0, 8, 8], [0, 6, 12], [8, 8, 8], [8, 9, 9], [1, 3], [1, 5], [4, 7], [9, 9], [10, 11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result11 : Totals := ⟨436, 0, 24723540181044852802338, 261800535464496716692⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells11 : check seeds11 result11 := by decide +kernel

end Disc35.ReplayData
