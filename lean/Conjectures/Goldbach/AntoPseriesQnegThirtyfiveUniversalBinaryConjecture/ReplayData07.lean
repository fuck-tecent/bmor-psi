import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds07 : Block := [[1, 1, 1], [0, 0, 2], [1, 2, 11], [1, 3, 11], [1, 4, 11], [3, 5, 11], [1, 6, 11], [6, 6, 8], [5, 6, 10], [3, 8, 10], [6, 8, 8], [6, 8, 9], [3, 4, 12], [3, 5, 12], [6, 9, 11], [4, 11, 11], [5, 5], [0, 8], [3, 10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result07 : Totals := ⟨238, 0, 70728155083819342434461, 772099421258472786715⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells07 : check seeds07 result07 := by decide +kernel

end Disc35.ReplayData
