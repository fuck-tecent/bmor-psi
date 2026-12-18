import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds03 : Block := [[3, 3, 3], [0, 0, 0], [1, 5, 5], [1, 1, 11], [3, 4, 11], [1, 6, 7], [0, 4, 4], [0, 4, 6], [4, 8, 8], [2, 8, 10], [1, 3, 12], [4, 8, 10], [2, 10, 10], [7, 8, 9], [7, 7, 10], [4, 12], [2, 3], [2, 5], [5, 7], [0, 10], [0, 12]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result03 : Totals := ⟨372, 76583773091084401402487, 64861955995290163566367, 254422088442773947478⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells03 : check seeds03 result03 := by decide +kernel

end Disc35.ReplayData
