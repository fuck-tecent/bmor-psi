import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds06 : Block := [[2, 2, 4], [3, 3, 9], [0, 1, 2], [0, 0, 4], [5, 5, 8], [0, 1, 6], [3, 6, 10], [5, 7, 8], [0, 2, 11], [0, 3, 10], [0, 4, 10], [0, 2, 12], [5, 9, 10], [4, 10, 10], [0, 0, 13], [0, 0], [1, 1], [1, 2], [0, 4], [2, 6], [3, 8], [6, 10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result06 : Totals := ⟨289, 0, 10479505615634143801644, 253740348723780460570⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells06 : check seeds06 result06 := by decide +kernel

end Disc35.ReplayData
