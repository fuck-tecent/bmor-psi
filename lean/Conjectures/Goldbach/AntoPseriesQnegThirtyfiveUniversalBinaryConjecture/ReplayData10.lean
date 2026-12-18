import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds10 : Block := [[1, 1, 2], [1, 2, 5], [1, 2, 7], [3, 4, 9], [3, 3, 11], [0, 0, 5], [6, 6, 6], [0, 0, 8], [4, 5, 11], [1, 7, 10], [1, 1, 12], [0, 7, 8], [4, 9, 9], [2, 10, 11], [0, 11, 11], [6, 8, 11], [1, 9, 12], [1, 13], [4, 8], [7, 10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result10 : Totals := ⟨334, 63521620138235417648107, 100982714133062761499781, 543042865190850194163⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells10 : check seeds10 result10 := by decide +kernel

end Disc35.ReplayData
