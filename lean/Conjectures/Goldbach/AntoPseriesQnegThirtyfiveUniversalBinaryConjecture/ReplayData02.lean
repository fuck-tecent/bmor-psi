import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds02 : Block := [[2, 2, 3], [3, 4, 8], [3, 5, 8], [4, 4, 9], [0, 1, 4], [4, 4, 10], [5, 5, 9], [0, 3, 7], [1, 8, 8], [0, 4, 8], [0, 5, 11], [2, 9, 11], [0, 8, 10], [7, 8, 8], [2, 7, 12], [0, 1, 13], [8, 12], [5, 6], [7, 8], [10, 10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result02 : Totals := ⟨382, 72719791925501741238142, 98247602217160434386424, 257670598755114966382⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells02 : check seeds02 result02 := by decide +kernel

end Disc35.ReplayData
