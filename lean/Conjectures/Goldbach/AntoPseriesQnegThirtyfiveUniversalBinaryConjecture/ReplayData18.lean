import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds18 : Block := [[2, 4, 4], [1, 3, 3], [1, 2, 6], [2, 5, 7], [4, 5, 8], [1, 5, 7], [2, 6, 9], [4, 6, 9], [0, 1, 9], [5, 5, 10], [2, 8, 11], [5, 8, 8], [0, 6, 11], [6, 7, 10], [2, 5, 12], [2, 6, 12], [5, 10, 11], [6, 12], [3, 5], [6, 7], [1, 10], [1, 12]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result18 : Totals := ⟨382, 76610099181289547005136, 118669384276820378819503, 386767755405801104627⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells18 : check seeds18 result18 := by decide +kernel

end Disc35.ReplayData
