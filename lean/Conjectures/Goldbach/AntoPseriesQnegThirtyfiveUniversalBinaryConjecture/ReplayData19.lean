import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds19 : Block := [[2, 2, 6], [2, 2, 7], [4, 5, 6], [5, 5, 6], [5, 6, 6], [1, 4, 8], [3, 6, 9], [0, 2, 6], [0, 5, 5], [6, 7, 7], [5, 7, 9], [2, 2, 12], [7, 7, 8], [0, 7, 10], [3, 10, 10], [7, 9, 9], [5, 5, 12], [1, 4], [4, 6], [6, 8], [9, 10], [3, 3, 8]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result19 : Totals := ⟨529, 0, 19409680685098605702132, 600634563934009132213⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells19 : check seeds19 result19 := by decide +kernel

end Disc35.ReplayData
