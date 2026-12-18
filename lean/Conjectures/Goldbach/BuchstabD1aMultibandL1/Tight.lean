import Conjectures.Goldbach.BuchstabD1aMultibandL1.P0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.P1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.P2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.P3
import Conjectures.Goldbach.BuchstabD1aMultibandL1.P4
import Conjectures.Goldbach.BuchstabD1aMultibandL1.P5
import Conjectures.Goldbach.BuchstabD1aMultibandL1.P6
import Conjectures.Goldbach.BuchstabD1aMultibandL1.P7
namespace PM.Grid
private theorem combineRows {r : Mesh} {s n m a b : ℕ} (ha : rows r s n = a) (hb : rows r (s+n) m = b) :
    rows r s (n+m) = a+b := by rw [rows_split,ha,hb]
theorem tightAA_total : tightAA.total = 1765907365028 :=
  (total_rows tightAA).trans (combineRows (s:=0) (n:=64) (m:=64) (combineRows (s:=0) (n:=32) (m:=32) (combineRows (s:=0) (n:=16) (m:=16) tightAA_0 tightAA_16) (combineRows (s:=32) (n:=16) (m:=16) tightAA_32 tightAA_48)) (combineRows (s:=64) (n:=32) (m:=32) (combineRows (s:=64) (n:=16) (m:=16) tightAA_64 tightAA_80) (combineRows (s:=96) (n:=16) (m:=16) tightAA_96 tightAA_112)))
theorem tightAC_total : tightAC.total = 746140155343 :=
  (total_rows tightAC).trans (combineRows (s:=0) (n:=64) (m:=64) (combineRows (s:=0) (n:=32) (m:=32) (combineRows (s:=0) (n:=16) (m:=16) tightAC_0 tightAC_16) (combineRows (s:=32) (n:=16) (m:=16) tightAC_32 tightAC_48)) (combineRows (s:=64) (n:=32) (m:=32) (combineRows (s:=64) (n:=16) (m:=16) tightAC_64 tightAC_80) (combineRows (s:=96) (n:=16) (m:=16) tightAC_96 tightAC_112)))
end PM.Grid
