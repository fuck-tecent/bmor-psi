import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds22 : Block := [[4, 4, 5], [2, 4, 5], [1, 4, 4], [4, 4, 8], [0, 0, 3], [3, 6, 8], [1, 5, 9], [1, 7, 7], [0, 2, 7], [3, 8, 9], [6, 7, 8], [1, 9, 9], [6, 6, 10], [5, 8, 10], [1, 11, 11], [7, 7, 11], [8, 9, 10], [11, 12]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result22 : Totals := ⟨422, 64802387201823018833360, 110961624785960990463274, 200959077113496925201⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells22 : check seeds22 result22 := by decide +kernel

end Disc35.ReplayData
