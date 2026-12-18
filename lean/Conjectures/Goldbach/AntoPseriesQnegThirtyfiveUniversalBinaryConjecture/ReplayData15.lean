import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds15 : Block := [[2, 3, 5], [1, 1, 5], [4, 4, 7], [1, 3, 7], [1, 3, 8], [2, 5, 9], [2, 5, 11], [0, 0, 7], [0, 3, 6], [0, 1, 10], [4, 6, 11], [0, 6, 9], [3, 9, 10], [4, 9, 10], [0, 8, 9], [1, 8, 12], [7, 9, 10], [0, 13], [3, 6], [5, 8], [8, 10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result15 : Totals := ⟨363, 55799464055062847715905, 64831142446078024396917, 318987617932405070509⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells15 : check seeds15 result15 := by decide +kernel

end Disc35.ReplayData
