import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds12 : Block := [[2, 2, 5], [2, 3, 7], [2, 2, 9], [2, 2, 11], [5, 5, 7], [5, 6, 7], [4, 7, 7], [0, 3, 5], [5, 6, 9], [1, 6, 10], [0, 3, 11], [0, 6, 7], [1, 4, 12], [0, 9, 9], [0, 9, 10], [4, 4, 12], [3, 7, 12], [5, 11, 11], [0, 9], [1, 11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result12 : Totals := ⟨437, 0, 26410978937406613041783, 704660564578459908296⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells12 : check seeds12 result12 := by decide +kernel

end Disc35.ReplayData
