import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds09 : Block := [[3, 4, 4], [1, 3, 4], [1, 3, 6], [3, 6, 7], [0, 1, 3], [0, 2, 3], [3, 5, 10], [0, 1, 7], [3, 8, 8], [1, 8, 9], [5, 5, 11], [1, 9, 11], [5, 8, 9], [3, 9, 11], [4, 9, 11], [5, 9, 11], [0, 10, 12], [9, 12], [0, 7], [2, 9], [3, 11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result09 : Totals := ⟨365, 69299844210164229280970, 151399106861446943388822, 267806092051665947692⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells09 : check seeds09 result09 := by decide +kernel

end Disc35.ReplayData
