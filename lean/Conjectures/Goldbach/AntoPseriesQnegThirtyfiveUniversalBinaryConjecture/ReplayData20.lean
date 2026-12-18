import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds20 : Block := [[3, 3, 6], [1, 2, 4], [0, 0, 1], [2, 3, 11], [3, 5, 9], [2, 5, 10], [2, 6, 10], [0, 0, 11], [4, 6, 10], [4, 7, 10], [0, 4, 11], [1, 10, 11], [0, 4, 12], [1, 5, 12], [8, 8, 9], [7, 10, 10], [3, 4], [1, 7], [4, 9], [5, 11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result20 : Totals := ⟨337, 0, 39971120491931193136748, 356266451135361720161⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells20 : check seeds20 result20 := by decide +kernel

end Disc35.ReplayData
