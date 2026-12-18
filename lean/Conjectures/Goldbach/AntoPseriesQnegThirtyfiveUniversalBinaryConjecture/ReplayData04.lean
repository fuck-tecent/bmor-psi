import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds04 : Block := [[3, 3, 4], [2, 2, 8], [2, 4, 8], [1, 2, 9], [2, 4, 10], [2, 7, 8], [4, 7, 8], [0, 2, 8], [0, 1, 11], [0, 5, 7], [1, 9, 10], [0, 6, 8], [0, 3, 12], [5, 9, 9], [3, 11, 11], [8, 8, 10], [2, 2], [2, 4], [6, 6], [1, 9], [2, 11], [3, 5, 6]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result04 : Totals := ⟨473, 0, 33354718459799182314669, 177934609199602960506⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells04 : check seeds04 result04 := by decide +kernel

end Disc35.ReplayData
