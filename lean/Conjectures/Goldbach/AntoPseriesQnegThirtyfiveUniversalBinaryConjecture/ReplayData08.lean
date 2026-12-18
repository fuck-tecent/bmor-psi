import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds08 : Block := [[2, 3, 4], [2, 5, 5], [1, 4, 5], [0, 1, 1], [0, 2, 2], [4, 6, 8], [1, 6, 8], [5, 6, 8], [0, 4, 5], [0, 3, 8], [0, 2, 10], [4, 7, 11], [2, 3, 12], [2, 4, 12], [1, 6, 12], [0, 8, 12], [6, 10, 11], [11, 11], [5, 9], [6, 11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result08 : Totals := ⟨327, 157540523279041416785333, 218162826542373726513780, 385396930334015529801⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells08 : check seeds08 result08 := by decide +kernel

end Disc35.ReplayData
