import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

namespace Disc35.ReplayData
open Cover Source

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seeds23 : Block := [[1, 1, 4], [2, 3, 6], [1, 3, 5], [4, 5, 7], [4, 6, 7], [3, 4, 10], [3, 7, 8], [2, 7, 9], [0, 0, 10], [1, 7, 9], [1, 8, 10], [6, 6, 9], [0, 6, 10], [6, 6, 11], [3, 10, 11], [4, 10, 11], [7, 8, 11], [7, 12], [1, 6], [2, 8], [5, 10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result23 : Totals := ⟨393, 75209612502548128221287, 139983174195285478764299, 425394840699324308766⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cells23 : check seeds23 result23 := by decide +kernel

end Disc35.ReplayData
