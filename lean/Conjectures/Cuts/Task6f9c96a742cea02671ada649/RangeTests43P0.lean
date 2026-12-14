import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells31P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms43P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows43
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P5
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P4

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P43
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 42 237568 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At2 : PLift (load2 2 20 = reload 42 237568 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 42 237568 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 42 237568 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 42 237568 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At6 : PLift (load2 6 20 = reload 42 237568 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At7 : PLift (load2 7 20 = reload 42 237568 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At9 : PLift (load2 9 20 = reload 42 237568 raw2 9 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At11 : PLift (load2 11 20 = reload 42 237568 raw2 11 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0 ∧ bill2C7.val≠0 ∧ bill2C8.val≠0 ∧ bill2C9.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 42 237568 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At2 : PLift (load3 2 20 = reload 42 237568 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At4 : PLift (load3 4 20 = reload 42 237568 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At6 : PLift (load3 6 20 = reload 42 237568 Half3B0.raw 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At7 : PLift (load3 7 20 = reload 42 237568 Half3B0.raw 7 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0 ∧ bill3C3.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 42 237568 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R1 : {v : Nat // v=operate false 42 237568 20 1 load3 load4 route7R1} :=
  ⟨value7R1,by decide +kernel⟩
end Astra.P43

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P43
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan43 Q43.g := by
  refine ⟨?_,rfl,Q43.valid,Q43.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 58 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 42 237568 (shard 237568 0 (series plan43 Q43.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=58) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 42 237568 (shard 237568 0 (series plan43 Q43.g 1)) ∧
    fee1 0 = size 42 237568 (shard 237568 0 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 237568 0 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 58 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 42 237568 (shard 237568 1 (series plan43 Q43.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=58) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 42 237568 (shard 237568 1 (series plan43 Q43.g 1)) ∧
    fee1 1 = size 42 237568 (shard 237568 1 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 237568 1 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 58 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 42 237568 (shard 237568 2 (series plan43 Q43.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=58) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 42 237568 (shard 237568 2 (series plan43 Q43.g 1)) ∧
    fee1 2 = size 42 237568 (shard 237568 2 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 237568 2 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 58 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 42 237568 (shard 237568 3 (series plan43 Q43.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=58) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 42 237568 (shard 237568 3 (series plan43 Q43.g 1)) ∧
    fee1 3 = size 42 237568 (shard 237568 3 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 237568 3 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 58 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 42 237568 (shard 237568 4 (series plan43 Q43.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=58) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 42 237568 (shard 237568 4 (series plan43 Q43.g 1)) ∧
    fee1 4 = size 42 237568 (shard 237568 4 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 237568 4 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 58 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 42 237568 (shard 237568 5 (series plan43 Q43.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=58) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 42 237568 (shard 237568 5 (series plan43 Q43.g 1)) ∧
    fee1 5 = size 42 237568 (shard 237568 5 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 237568 5 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 58 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 42 237568 (shard 237568 6 (series plan43 Q43.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=58) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 42 237568 (shard 237568 6 (series plan43 Q43.g 1)) ∧
    fee1 6 = size 42 237568 (shard 237568 6 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 237568 6 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 58 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 42 237568 (shard 237568 7 (series plan43 Q43.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=58) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 42 237568 (shard 237568 7 (series plan43 Q43.g 1)) ∧
    fee1 7 = size 42 237568 (shard 237568 7 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 237568 7 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 58 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 42 237568 (shard 237568 8 (series plan43 Q43.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=58) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 42 237568 (shard 237568 8 (series plan43 Q43.g 1)) ∧
    fee1 8 = size 42 237568 (shard 237568 8 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 237568 8 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 58 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 42 237568 (shard 237568 9 (series plan43 Q43.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=58) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 42 237568 (shard 237568 9 (series plan43 Q43.g 1)) ∧
    fee1 9 = size 42 237568 (shard 237568 9 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 237568 9 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 58 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 42 237568 (shard 237568 10 (series plan43 Q43.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=58) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 42 237568 (shard 237568 10 (series plan43 Q43.g 1)) ∧
    fee1 10 = size 42 237568 (shard 237568 10 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 237568 10 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved10.trans h.1,h.2⟩

theorem onPage11 : source 11 = panel 58 11 plate11 := rfl
theorem atomPage11 : source 11 20 = plate 20 42 237568 (shard 237568 11 (series plan43 Q43.g 1)) :=
  (congrFun onPage11 20).trans (sourceBlock aligns (n:=58) (i:=11) plate11)
theorem rootPage11 : load1 11 20 = plate 20 42 237568 (shard 237568 11 (series plan43 Q43.g 1)) ∧
    fee1 11 = size 42 237568 (shard 237568 11 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root11.val) (x:=source 11 20) (f:=(shard 237568 11 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 11)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 11) key11
    atomPage11 root11.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved11.trans h.1,h.2⟩

theorem onPage12 : source 12 = panel 58 12 plate12 := rfl
theorem atomPage12 : source 12 20 = plate 20 42 237568 (shard 237568 12 (series plan43 Q43.g 1)) :=
  (congrFun onPage12 20).trans (sourceBlock aligns (n:=58) (i:=12) plate12)
theorem rootPage12 : load1 12 20 = plate 20 42 237568 (shard 237568 12 (series plan43 Q43.g 1)) ∧
    fee1 12 = size 42 237568 (shard 237568 12 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root12.val) (x:=source 12 20) (f:=(shard 237568 12 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 12)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 12) key12
    atomPage12 root12.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved12.trans h.1,h.2⟩

theorem onPage13 : source 13 = panel 58 13 plate13 := rfl
theorem atomPage13 : source 13 20 = plate 20 42 237568 (shard 237568 13 (series plan43 Q43.g 1)) :=
  (congrFun onPage13 20).trans (sourceBlock aligns (n:=58) (i:=13) plate13)
theorem rootPage13 : load1 13 20 = plate 20 42 237568 (shard 237568 13 (series plan43 Q43.g 1)) ∧
    fee1 13 = size 42 237568 (shard 237568 13 (series plan43 Q43.g 1)) := by
  have h := inventory_item (z:=root13.val) (x:=source 13 20) (f:=(shard 237568 13 (series plan43 Q43.g 1))) (m:=237568) (h:=42) (fee:=fee1 13)
    (by decide) (by unfold Room; decide) (oneBound aligns 237568 13) key13
    atomPage13 root13.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved13.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 42 237568 17 (series plan43 Q43.g 1) load1 fee1 := by
  intro i hi
  interval_cases i
  · exact rootPage0
  · exact rootPage1
  · exact rootPage2
  · exact rootPage3
  · exact rootPage4
  · exact rootPage5
  · exact rootPage6
  · exact rootPage7
  · exact rootPage8
  · exact rootPage9
  · exact rootPage10
  · exact rootPage11
  · exact rootPage12
  · exact rootPage13
  · have h := inventoryOutside aligns (m:=237568) (i:=14) (by decide)
    exact ⟨(past 14 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=237568) (i:=15) (by decide)
    exact ⟨(past 15 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=237568) (i:=16) (by decide)
    exact ⟨(past 16 (by decide)).trans h.1,h.2⟩
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P43
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 42 237568 10 (series plan43 Q43.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan43 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
  · intro i lt
    interval_cases i
    · exact price0.down
    · exact price1.down
    · exact price2.down
    · exact price3.down
    · exact price4.down
    · exact price5.down
    · exact price6.down
    · exact price7.down
    · exact price8.down
    · exact price9.down
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P43
noncomputable def pass2R0 : PLift (z2R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R1 : PLift (z2R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R2 : PLift (z2R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R3 : PLift (z2R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R4 : PLift (z2R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R5 : PLift (z2R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R6 : PLift (z2R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R7 : PLift (z2R7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R8 : PLift (z2R8.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R9 : PLift (z2R9.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R10 : PLift (z2R10.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R11 : PLift (z2R11.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R12 : PLift (z2R12.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R13 : PLift (z2R13.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R14 : PLift (z2R14.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R15 : PLift (z2R15.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R16 : PLift (z2R16.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P43
namespace Astra.P43
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 42 237568 17 3394722 3833714 14 (series plan43 Q43.g 1) (series plan43 Q43.g 1) raw2 := by
  refine stage (same:=true) (x:=load1) (y:=load1) (a:=fee1) (b:=fee1)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (inventoryShort baseReady (by decide))
    (inventoryShort baseReady (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route2R0) z2R0.property pass2R0.down
    · exact accepted (r:=route2R1) z2R1.property pass2R1.down
    · exact accepted (r:=route2R2) z2R2.property pass2R2.down
    · exact accepted (r:=route2R3) z2R3.property pass2R3.down
    · exact accepted (r:=route2R4) z2R4.property pass2R4.down
    · exact accepted (r:=route2R5) z2R5.property pass2R5.down
    · exact accepted (r:=route2R6) z2R6.property pass2R6.down
    · exact accepted (r:=route2R7) z2R7.property pass2R7.down
    · exact accepted (r:=route2R8) z2R8.property pass2R8.down
    · exact accepted (r:=route2R9) z2R9.property pass2R9.down
    · exact accepted (r:=route2R10) z2R10.property pass2R10.down
    · exact accepted (r:=route2R11) z2R11.property pass2R11.down
    · exact accepted (r:=route2R12) z2R12.property pass2R12.down
    · exact accepted (r:=route2R13) z2R13.property pass2R13.down
    · exact accepted (r:=route2R14) z2R14.property pass2R14.down
    · exact accepted (r:=route2R15) z2R15.property pass2R15.down
    · exact accepted (r:=route2R16) z2R16.property pass2R16.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 42 237568 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At8 : PLift (load2 8 20 = reload 42 237568 raw2 8 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At10 : PLift (load2 10 20 = reload 42 237568 raw2 10 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At12 : PLift (load2 12 20 = reload 42 237568 raw2 12 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At13 : PLift (load2 13 20 = reload 42 237568 raw2 13 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<14, load2 i 20 = reload 42 237568 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact joined2At2.down
  · exact joined2At3.down
  · exact joined2At4.down
  · exact joined2At5.down
  · exact joined2At6.down
  · exact joined2At7.down
  · exact branchStamp2At8.down
  · exact joined2At9.down
  · exact branchStamp2At10.down
  · exact joined2At11.down
  · exact branchStamp2At12.down
  · exact branchStamp2At13.down
theorem available2 : Inventory 42 237568 14 (series plan43 Q43.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 42 237568 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P43
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 42 237568 10 (series plan43 Q43.g 2) book2 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=0) (by decide) bill2C0.property ok2.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=1) (by decide) bill2C1.property ok2.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=2) (by decide) bill2C2.property ok2.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=3) (by decide) bill2C3.property ok2.down.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=4) (by decide) bill2C4.property ok2.down.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=5) (by decide) bill2C5.property ok2.down.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=6) (by decide) bill2C6.property ok2.down.2.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=7) (by decide) bill2C7.property ok2.down.2.2.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=8) (by decide) bill2C8.property ok2.down.2.2.2.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=9) (by decide) bill2C9.property ok2.down.2.2.2.2.2.2.2.2.2
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P43.Half3B1
noncomputable def ok0 : PLift (stored0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok1 : PLift (stored1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (stored2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (stored3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok4 : PLift (stored4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok5 : PLift (stored5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok6 : PLift (stored6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok7 : PLift (stored7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok8 : PLift (stored8.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok9 : PLift (stored9.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok10 : PLift (stored10.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok11 : PLift (stored11.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok12 : PLift (stored12.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok13 : PLift (stored13.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P43.Half3B1
namespace Astra.P43.Half3B0
noncomputable def ok0 : PLift (z3R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok1 : PLift (z3R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (z3R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (z3R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok4 : PLift (z3R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok5 : PLift (z3R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok6 : PLift (z3R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok7 : PLift (z3R7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok8 : PLift (stored8.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok9 : PLift (stored9.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok10 : PLift (stored10.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok11 : PLift (stored11.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok12 : PLift (stored12.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok13 : PLift (stored13.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P43.Half3B0
namespace Astra.P43
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 42 237568 14 2677648 3116641 8
    (partField 237568 8 false (series plan43 Q43.g 1)) (series plan43 Q43.g 2) Half3B0.raw := by
  have l : Inventory 42 237568 14 (series plan43 Q43.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 42 237568 14 (series plan43 Q43.g 2) load2 fee2 := inventoryShort available2 (by decide)
  refine flexible (same:=false) (by decide) (by decide) (by unfold Room; decide) (by decide)
    (by decide) (by decide) (by intro e; cases e) (parts (by decide) l 8 false) r ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact Or.inl (acceptEarlier (by decide) (accepted (r:=route3R0) z3R0.property Half3B0.ok0.down))
    · exact Or.inl (acceptEarlier (by decide) (accepted (r:=route3R1) z3R1.property Half3B0.ok1.down))
    · exact Or.inl (acceptEarlier (by decide) (accepted (r:=route3R2) z3R2.property Half3B0.ok2.down))
    · exact Or.inl (acceptEarlier (by decide) (accepted (r:=route3R3) z3R3.property Half3B0.ok3.down))
    · exact Or.inl (acceptEarlier (by decide) (accepted (r:=route3R4) z3R4.property Half3B0.ok4.down))
    · exact Or.inl (acceptEarlier (by decide) (accepted (r:=route3R5) z3R5.property Half3B0.ok5.down))
    · exact Or.inl (acceptEarlier (by decide) (accepted (r:=route3R6) z3R6.property Half3B0.ok6.down))
    · exact Or.inl (acceptEarlier (by decide) (accepted (r:=route3R7) z3R7.property Half3B0.ok7.down))
    · exact onlyPrice (v:=Half3B0.raw 8) (s:=8) (e:=9)
        (fun j hj => (cost_part (cut:=8) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 8 initialValues)) (ys:=book2) (h:=42) (s:=8) Half3B0.stored8.property)
    · exact onlyPrice (v:=Half3B0.raw 9) (s:=9) (e:=10)
        (fun j hj => (cost_part (cut:=8) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 8 initialValues)) (ys:=book2) (h:=42) (s:=9) Half3B0.stored9.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg11) Half3B0.stored11.property Half3B0.ok11.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg12) Half3B0.stored12.property Half3B0.ok12.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg13) Half3B0.stored13.property Half3B0.ok13.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 42 237568 14 2677648 3116641 0
    (partField 237568 8 true (series plan43 Q43.g 1)) (series plan43 Q43.g 2) Half3B1.raw := by
  have l : Inventory 42 237568 14 (series plan43 Q43.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 42 237568 14 (series plan43 Q43.g 2) load2 fee2 := inventoryShort available2 (by decide)
  refine flexible (same:=false) (by decide) (by decide) (by unfold Room; decide) (by decide)
    (by decide) (by decide) (by intro e; cases e) (parts (by decide) l 8 true) r ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg0) Half3B1.stored0.property Half3B1.ok0.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg1) Half3B1.stored1.property Half3B1.ok1.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg2) Half3B1.stored2.property Half3B1.ok2.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg3) Half3B1.stored3.property Half3B1.ok3.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg4) Half3B1.stored4.property Half3B1.ok4.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg5) Half3B1.stored5.property Half3B1.ok5.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg6) Half3B1.stored6.property Half3B1.ok6.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg7) Half3B1.stored7.property Half3B1.ok7.down))
    · exact onlyPrice (v:=Half3B1.raw 8) (s:=8) (e:=9)
        (fun j hj => (cost_part (cut:=8) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 8 initialValues)) (ys:=book2) (h:=42) (s:=8) Half3B1.stored8.property)
    · exact onlyPrice (v:=Half3B1.raw 9) (s:=9) (e:=10)
        (fun j hj => (cost_part (cut:=8) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 8 initialValues)) (ys:=book2) (h:=42) (s:=9) Half3B1.stored9.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg11) Half3B1.stored11.property Half3B1.ok11.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg12) Half3B1.stored12.property Half3B1.ok12.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg13) Half3B1.stored13.property Half3B1.ok13.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 42 237568 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 42 237568 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At5 : PLift (load3 5 20 = reload 42 237568 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<8, load3 i 20 = reload 42 237568 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact joined3At2.down
  · exact branchStamp3At3.down
  · exact joined3At4.down
  · exact branchStamp3At5.down
  · exact joined3At6.down
  · exact joined3At7.down
theorem available3 : Inventory 42 237568 8 (series plan43 Q43.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 42 237568 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P43
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 42 237568 4 (series plan43 Q43.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=3) (by decide) bill3C3.property ok3.down.2.2.2
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P43
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R6 : PLift (z5R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R7 : PLift (z5R7.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P43
namespace Astra.P43
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 42 237568 8 1243500 1682495 0 (series plan43 Q43.g 2) (series plan43 Q43.g 3) raw5 := by
  refine flexible (same:=false) (x:=load2) (y:=load3) (a:=fee2) (b:=fee3)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available2 (by decide))
    (inventoryShort available3 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact onlyPrice (v:=raw5 0) (s:=0) (e:=1)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=42) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=42) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=42) (s:=2) z5R2.property)
    · exact onlyPrice (v:=raw5 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=42) (s:=3) z5R3.property)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
    · exact Or.inl (accepted (r:=route5R6) z5R6.property pass5R6.down)
    · exact Or.inl (accepted (r:=route5R7) z5R7.property pass5R7.down)
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P43
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R4 : PLift (z6R4.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P43
namespace Astra.P43
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 42 237568 5 526426 965422 0 (series plan43 Q43.g 3) (series plan43 Q43.g 3) raw6 := by
  refine flexible (same:=true) (x:=load3) (y:=load3) (a:=fee3) (b:=fee3)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (inventoryShort available3 (by decide))
    (inventoryShort available3 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact onlyPrice (v:=raw6 0) (s:=0) (e:=1)
        (fun j hj => known3 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book3) (ys:=book3) (h:=42) (s:=0) z6R0.property)
    · exact Or.inl (accepted (r:=route6R1) z6R1.property pass6R1.down)
    · exact Or.inl (accepted (r:=route6R2) z6R2.property pass6R2.down)
    · exact Or.inl (accepted (r:=route6R3) z6R3.property pass6R3.down)
    · exact Or.inl (accepted (r:=route6R4) z6R4.property pass6R4.down)
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P43
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R8 : PLift (z4R8.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R9 : PLift (z4R9.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R10 : PLift (z4R10.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P43
namespace Astra.P43
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 42 237568 11 1960574 2399568 2 (series plan43 Q43.g 2) (series plan43 Q43.g 2) raw4 := by
  refine flexible (same:=true) (x:=load2) (y:=load2) (a:=fee2) (b:=fee2)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (inventoryShort available2 (by decide))
    (inventoryShort available2 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact Or.inl (accepted (r:=route4R0) z4R0.property pass4R0.down)
    · exact Or.inl (accepted (r:=route4R1) z4R1.property pass4R1.down)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=42) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=42) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=42) (s:=4) z4R4.property)
    · exact onlyPrice (v:=raw4 5) (s:=5) (e:=6)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=42) (s:=5) z4R5.property)
    · exact onlyPrice (v:=raw4 6) (s:=6) (e:=7)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=42) (s:=6) z4R6.property)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)
    · exact Or.inl (accepted (r:=route4R8) z4R8.property pass4R8.down)
    · exact Or.inl (accepted (r:=route4R9) z4R9.property pass4R9.down)
    · exact Or.inl (accepted (r:=route4R10) z4R10.property pass4R10.down)

theorem available4 : Inventory 42 237568 2 (series plan43 Q43.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P43
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass7R1 : PLift (z7R1.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P43
namespace Astra.P43
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 42 237568 2 0 248349 0 (series plan43 Q43.g 3) (series plan43 Q43.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
    · exact accepted (r:=route7R1) z7R1.property pass7R1.down
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P43
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<14, heads 42 237568 20 237568 (load1 i 20)=initialValues i := by
  intro i hi
  interval_cases i
  · exact price0.down
  · exact price1.down
  · exact price2.down
  · exact price3.down
  · exact price4.down
  · exact price5.down
  · exact price6.down
  · exact price7.down
  · exact price8.down
  · exact price9.down
  · exact price10.down
  · exact price11.down
  · exact price12.down
  · exact price13.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response1 : Responds 42 717073 4828869 5267860 (series plan43 Q43.g 1) (steps 1) := by
  refine initialRows (n:=14) (m:=237568) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan43 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 22*(717073+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 42 1434146 4828868 5267860 (series plan43 Q43.g 2) (steps 2) := by
  have bits : ∀ s : Fin 17, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4828868) (e:=5267860) (b:=1434146) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 42 2151219 4828867 5267860 (series plan43 Q43.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 14, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 14, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 42 (partField 237568 8 false (series plan43 Q43.g 1)) (series plan43 Q43.g 2)) (a:=4828867) (e:=5267860) (b:=2151219) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 42 (partField 237568 8 true (series plan43 Q43.g 1)) (series plan43 Q43.g 2)) (a:=4828867) (e:=5267860) (b:=2151219) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 237568 8 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=4828867) (e:=5267860) (b:=2151219) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=4828867) (e:=5267860) (b:=2151219) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 42 2868292 4828866 5267860 (series plan43 Q43.g 4) (steps 4) := by
  have bits : ∀ s : Fin 11, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4828866) (e:=5267860) (b:=2868292) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 42 3585365 4828865 5267860 (series plan43 Q43.g 5) (steps 5) := by
  have bits : ∀ s : Fin 8, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4828865) (e:=5267860) (b:=3585365) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 42 4302438 4828864 5267860 (series plan43 Q43.g 6) (steps 6) := by
  have bits : ∀ s : Fin 5, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4828864) (e:=5267860) (b:=4302438) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 42 5019511 4828863 5267860 (series plan43 Q43.g 7) (steps 7) := by
  have bits : ∀ s : Fin 2, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4828863) (e:=5267860) (b:=5019511) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 42 (k*717073) (4828870-k) 5267860 (series plan43 Q43.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P43
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨42,22,295,Q43.budget a,boundary⟩
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P43
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425787977957650980, 425766060106036020⟩ ⟨-732443998500967200, 732398971702862520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732443998500967200, 732398971702862520⟩ ⟨-1154485644437826540, 1154398515437977320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 5066069 90223 96 0x57d8000010368000011328004004004004000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154485644437826540, 1154398515437977320⟩ ⟨-1610879399241193620, 1610727109347255480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 5156292 66926 96 0x40000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0017e40017fa001 ⟨-1610879399241193620, 1610727109347255480⟩ ⟨-2026334970401244300, 2026114295994650820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 5223218 44642 93 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001166400 ⟨-2026334970401244300, 2026114295994650820⟩ ⟨-2339763641920267500, 2339471774848965540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 4828870 5267860) :=
  ⟨finishTrace ⟨-425787977957650980, 425766060106036020⟩ (by decide +kernel)
    (Trail.add (Trail.add c0t0.down c0t1.down) (Trail.add c0t2.down (Trail.add c0t3.down c0t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 3) steps 1 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425777786336211960, 425755195131394800⟩ ⟨-732450323837848560, 732403978375006140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 3) steps 1 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732450323837848560, 732403978375006140⟩ ⟨-1154509199545474920, 1154420627930740380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 3) steps 1 5066069 84667 96 0x11324004004004004004000012d900115a4004004004000010d34004000015f20014084004000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154509199545474920, 1154420627930740380⟩ ⟨-1579129894026466740, 1578983994553977900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 3) steps 1 5150736 59460 96 0x130930800130f30f00103d40040000126d4004000010724004000012b34004000010ab40040000134934800146900156540040000124000136836700137036f00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001036400400 ⟨-1579129894026466740, 1578983994553977900⟩ ⟨-1940515332497229600, 1940304842416937220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 3) steps 1 5210196 52640 96 0x24b0013120012db40040000125a25900125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d60013204004000011664004000012af2ae4004000013dc0013e53e40013ec0015ec0013fd3fc001404 ⟨-1940515332497229600, 1940304842416937220⟩ ⟨-2303153698308941520, 2302872175799772360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 3) steps 1 5262836 5024 24 0x100100100200400901202404808f11e00123f23f00118218218218200124724700124b ⟨-2303153698308941520, 2302872175799772360⟩ ⟨-2339814731321999820, 2339522846582250840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 3) steps 1 4828870 5267860) :=
  ⟨finishTrace ⟨-425777786336211960, 425755195131394800⟩ (by decide +kernel)
    (Trail.add (Trail.add c1t0.down (Trail.add c1t1.down c1t2.down)) (Trail.add c1t3.down (Trail.add c1t4.down c1t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 9) steps 2 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425784458783658240, 425762056188678300⟩ ⟨-732443040077846580, 732397747062898140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 9) steps 2 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732443040077846580, 732397747062898140⟩ ⟨-1154496184451718780, 1154407325600899020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 9) steps 2 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154496184451718780, 1154407325600899020⟩ ⟨-1622696528204490900, 1622544169421455980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 9) steps 2 5158335 66265 96 0x16640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0017e4001 ⟨-1622696528204490900, 1622544169421455980⟩ ⟨-2035646788644018480, 2035415561727497880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 9) steps 2 5224600 43260 91 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001 ⟨-2035646788644018480, 2035415561727497880⟩ ⟨-2339771800654657740, 2339481814254983160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 9) steps 2 4828870 5267860) :=
  ⟨finishTrace ⟨-425784458783658240, 425762056188678300⟩ (by decide +kernel)
    (Trail.add (Trail.add c2t0.down c2t1.down) (Trail.add c2t2.down (Trail.add c2t3.down c2t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 27) steps 3 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425795753131364280, 425773247104886100⟩ ⟨-732460018730030640, 732413883335782200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 27) steps 3 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732460018730030640, 732413883335782200⟩ ⟨-1154512569834929760, 1154423966323377960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 27) steps 3 5066069 79240 96 0x4000012d900115a4004004004000010d34004000015f20014084004000016160014554004000012e440040040040000166700133900167c0015264004000012048000016c000123f80000137100117b80040040000138b0011fc4004004004000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154512569834929760, 1154423966323377960⟩ ⟨-1548714017877810840, 1548574823255177340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 27) steps 3 5145309 63332 96 0x61e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf00137036f00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001036400400001132400400400400400 ⟨-1548714017877810840, 1548574823255177340⟩ ⟨-1930385319744913500, 1930178358390116520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 27) steps 3 5208641 54195 96 0x24b0013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc001404001611001 ⟨-1930385319744913500, 1930178358390116520⟩ ⟨-2303145255224536800, 2302862105935155240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 27) steps 3 5262836 5024 21 0x100100100200400901202404808f11e00147e00130430400124724700124b ⟨-2303145255224536800, 2302862105935155240⟩ ⟨-2339784876050107920, 2339494719365485500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 27) steps 3 4828870 5267860) :=
  ⟨finishTrace ⟨-425795753131364280, 425773247104886100⟩ (by decide +kernel)
    (Trail.add (Trail.add c3t0.down (Trail.add c3t1.down c3t2.down)) (Trail.add c3t3.down (Trail.add c3t4.down c3t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 38) steps 4 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425778291752207100, 425755475433233820⟩ ⟨-732444343976398200, 732398350017388740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 38) steps 4 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732444343976398200, 732398350017388740⟩ ⟨-1154491816689012900, 1154403313141249080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 38) steps 4 5066069 88818 96 0x8000010364004000011324004004004008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154491816689012900, 1154403313141249080⟩ ⟨-1602761401339222320, 1602614770617101640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 38) steps 4 5154887 64909 96 0x4000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000013e43e400129c0013f23f20013fd3fd00157d ⟨-1602761401339222320, 1602614770617101640⟩ ⟨-2003500693224533580, 2003284839471268920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 38) steps 4 5219796 48063 96 0x100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d400 ⟨-2003500693224533580, 2003284839471268920⟩ ⟨-2339767229108738520, 2339475683005408500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 38) steps 4 5267859 1 1 0x1 ⟨-2339767229108738520, 2339475683005408500⟩ ⟨-2339774702989482360, 2339483822742070200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 38) steps 4 4828870 5267860) :=
  ⟨finishTrace ⟨-425778291752207100, 425755475433233820⟩ (by decide +kernel)
    (Trail.add (Trail.add c4t0.down (Trail.add c4t1.down c4t2.down)) (Trail.add c4t3.down (Trail.add c4t4.down c4t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 28) steps 5 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425787097219190700, 425763731264095560⟩ ⟨-732438961810699080, 732393558533056140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 28) steps 5 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732438961810699080, 732393558533056140⟩ ⟨-1154501792213012880, 1154412895027091280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 28) steps 5 5066069 90223 96 0x57d4004000010364004000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154501792213012880, 1154412895027091280⟩ ⟨-1610885068047067680, 1610735021733470220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 28) steps 5 5156292 61491 96 0x13e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd001 ⟨-1610885068047067680, 1610735021733470220⟩ ⟨-1990213730550343200, 1989994942148462760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 28) steps 5 5217783 50072 96 0x400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc ⟨-1990213730550343200, 1989994942148462760⟩ ⟨-2339719912604080440, 2339425911113958240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t5 := traceStep (rowOf 28) steps 5 5267855 5 4 0x1001001002 ⟨-2339719912604080440, 2339425911113958240⟩ ⟨-2339755000908973200, 2339463645032375820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 28) steps 5 4828870 5267860) :=
  ⟨finishTrace ⟨-425787097219190700, 425763731264095560⟩ (by decide +kernel)
    (Trail.add (Trail.add c5t0.down (Trail.add c5t1.down c5t2.down)) (Trail.add c5t3.down (Trail.add c5t4.down c5t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 41) steps 6 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425792583010241160, 425771176233538800⟩ ⟨-732443790624932820, 732397497184240020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 41) steps 6 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732443790624932820, 732397497184240020⟩ ⟨-1154490380335278000, 1154401806573364440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 41) steps 6 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154490380335278000, 1154401806573364440⟩ ⟨-1622700595107744600, 1622546912572779480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 41) steps 6 5158335 66266 96 0x116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1622700595107744600, 1622546912572779480⟩ ⟨-2035650100876406700, 2035422942113528940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 41) steps 6 5224601 43259 90 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400 ⟨-2035650100876406700, 2035422942113528940⟩ ⟨-2339756465992735440, 2339462824526270520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 41) steps 6 4828870 5267860) :=
  ⟨finishTrace ⟨-425792583010241160, 425771176233538800⟩ (by decide +kernel)
    (Trail.add (Trail.add c6t0.down c6t1.down) (Trail.add c6t2.down (Trail.add c6t3.down c6t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 37) steps 7 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425787368854926960, 425763864991236660⟩ ⟨-732438884377535160, 732393466560296100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 37) steps 7 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732438884377535160, 732393466560296100⟩ ⟨-1154505133039423200, 1154415908195431980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 37) steps 7 5066069 85691 96 0x4000011324004004004004004000012d900115a4004004004000010d34004000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154505133039423200, 1154415908195431980⟩ ⟨-1584925411241034660, 1584779689188586800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 37) steps 7 5151760 63023 96 0x5ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001036400 ⟨-1584925411241034660, 1584779689188586800⟩ ⟨-1970491523429110080, 1970277783873983640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 37) steps 7 5214783 51352 96 0x30430400124724700124b24b0013120012db40040000125a25900125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec001 ⟨-1970491523429110080, 1970277783873983640⟩ ⟨-2327188059360931200, 2326900665466013700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t5 := traceStep (rowOf 37) steps 7 5266135 1725 15 0x100100100200400901202404808f11e00123f23f001 ⟨-2327188059360931200, 2326900665466013700⟩ ⟨-2339797652546484060, 2339503803181791120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 37) steps 7 4828870 5267860) :=
  ⟨finishTrace ⟨-425787368854926960, 425763864991236660⟩ (by decide +kernel)
    (Trail.add (Trail.add c7t0.down (Trail.add c7t1.down c7t2.down)) (Trail.add c7t3.down (Trail.add c7t4.down c7t5.down)))⟩
end
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P43
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 25) steps 8 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425788969357787280, 425766668175518460⟩ ⟨-732445767970985460, 732400776543040080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 25) steps 8 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732445767970985460, 732400776543040080⟩ ⟨-1154494922358742440, 1154409106207497420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 25) steps 8 5066069 90224 96 0x157d8000010368000011328008004004000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154494922358742440, 1154409106207497420⟩ ⟨-1610881381506290880, 1610734384353821580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 25) steps 8 5156293 66925 96 0x40000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0013f23f20017fa ⟨-1610881381506290880, 1610734384353821580⟩ ⟨-2026326561651539700, 2026104875872945980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 25) steps 8 5223218 44642 93 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001166400 ⟨-2026326561651539700, 2026104875872945980⟩ ⟨-2339752283427383160, 2339457150740658480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 25) steps 8 4828870 5267860) :=
  ⟨finishTrace ⟨-425788969357787280, 425766668175518460⟩ (by decide +kernel)
    (Trail.add (Trail.add c8t0.down c8t1.down) (Trail.add c8t2.down (Trail.add c8t3.down c8t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 32) steps 9 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425780511807842520, 425758236996233820⟩ ⟨-732439228058696760, 732395066519634840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 32) steps 9 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732439228058696760, 732395066519634840⟩ ⟨-1154507821338781980, 1154415204869598000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 32) steps 9 5066069 85691 96 0x4000011324004004004008000012d900115a4004004004000010d34004000015f20014088000016160014558000012e440040080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154507821338781980, 1154415204869598000⟩ ⟨-1584923063452292760, 1584779373195973500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 32) steps 9 5151760 66023 96 0x13e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0013f23f20013fd3fd00157d800001036400 ⟨-1584923063452292760, 1584779373195973500⟩ ⟨-1990213929297090840, 1989995127745767240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 32) steps 9 5217783 50072 96 0x400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc ⟨-1990213929297090840, 1989995127745767240⟩ ⟨-2339724813967272900, 2339425821006826860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 32) steps 9 5267855 5 4 0x1001001002 ⟨-2339724813967272900, 2339425821006826860⟩ ⟨-2339756678662410420, 2339467364847201960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 32) steps 9 4828870 5267860) :=
  ⟨finishTrace ⟨-425780511807842520, 425758236996233820⟩ (by decide +kernel)
    (Trail.add (Trail.add c9t0.down (Trail.add c9t1.down c9t2.down)) (Trail.add c9t3.down (Trail.add c9t4.down c9t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t0 := traceStep (rowOf 10) steps 10 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425787932902747380, 425765919706887900⟩ ⟨-732445946639567160, 732400433152430700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t1 := traceStep (rowOf 10) steps 10 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732445946639567160, 732400433152430700⟩ ⟨-1154502191031351540, 1154414247089090820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t2 := traceStep (rowOf 10) steps 10 5066069 90223 96 0x57d4004000010368000011324004008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154502191031351540, 1154414247089090820⟩ ⟨-1610887120136147280, 1610736686205690960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t3 := traceStep (rowOf 10) steps 10 5156292 62480 96 0x13dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d70017520013b33b200127a00177f0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd001 ⟨-1610887120136147280, 1610736686205690960⟩ ⟨-1996746583992346620, 1996528541891343180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t4 := traceStep (rowOf 10) steps 10 5218772 49086 96 0x100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d400400 ⟨-1996746583992346620, 1996528541891343180⟩ ⟨-2339742589541457660, 2339450793549297120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t5 := traceStep (rowOf 10) steps 10 5267858 2 2 0x1001 ⟨-2339742589541457660, 2339450793549297120⟩ ⟨-2339757515178004740, 2339464991058114780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done10 : PLift (Completed (rowOf 10) steps 10 4828870 5267860) :=
  ⟨finishTrace ⟨-425787932902747380, 425765919706887900⟩ (by decide +kernel)
    (Trail.add (Trail.add c10t0.down (Trail.add c10t1.down c10t2.down)) (Trail.add c10t3.down (Trail.add c10t4.down c10t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t0 := traceStep (rowOf 30) steps 11 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425787405445799460, 425765154969716940⟩ ⟨-732434108647452960, 732389695431310560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t1 := traceStep (rowOf 30) steps 11 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732434108647452960, 732389695431310560⟩ ⟨-1154497467658781820, 1154408042843599320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t2 := traceStep (rowOf 30) steps 11 5066069 90224 96 0x157d4004000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154497467658781820, 1154408042843599320⟩ ⟨-1610887287665106780, 1610737914876615000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t3 := traceStep (rowOf 30) steps 11 5156293 68307 96 0x16640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e40017fa ⟨-1610887287665106780, 1610737914876615000⟩ ⟨-2035634674692565800, 2035407022330084620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t4 := traceStep (rowOf 30) steps 11 5224600 43260 91 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001 ⟨-2035634674692565800, 2035407022330084620⟩ ⟨-2339753616701557980, 2339461293866523540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done11 : PLift (Completed (rowOf 30) steps 11 4828870 5267860) :=
  ⟨finishTrace ⟨-425787405445799460, 425765154969716940⟩ (by decide +kernel)
    (Trail.add (Trail.add c11t0.down c11t1.down) (Trail.add c11t2.down (Trail.add c11t3.down c11t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t0 := traceStep (rowOf 4) steps 12 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425789004450463080, 425766536957272980⟩ ⟨-732448899380627520, 732403406670298020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t1 := traceStep (rowOf 4) steps 12 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732448899380627520, 732403406670298020⟩ ⟨-1154492082856455840, 1154400977111948580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t2 := traceStep (rowOf 4) steps 12 5066069 84666 96 0x1324004004004004004000012d900115a4004004004000010d34004000015f20014084004000016160014554004000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154492082856455840, 1154400977111948580⟩ ⟨-1579121249089067460, 1578976550283890100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t3 := traceStep (rowOf 4) steps 12 5150735 64049 96 0x15ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001036400400001 ⟨-1579121249089067460, 1578976550283890100⟩ ⟨-1970485868614829580, 1970274165894780480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t4 := traceStep (rowOf 4) steps 12 5214784 52932 96 0x8f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec ⟨-1970485868614829580, 1970274165894780480⟩ ⟨-2338735657593023640, 2338439232874373580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t5 := traceStep (rowOf 4) steps 12 5267716 144 9 0x1001001002004009012024048 ⟨-2338735657593023640, 2338439232874373580⟩ ⟨-2339786491634227860, 2339490385447346880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done12 : PLift (Completed (rowOf 4) steps 12 4828870 5267860) :=
  ⟨finishTrace ⟨-425789004450463080, 425766536957272980⟩ (by decide +kernel)
    (Trail.add (Trail.add c12t0.down (Trail.add c12t1.down c12t2.down)) (Trail.add c12t3.down (Trail.add c12t4.down c12t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t0 := traceStep (rowOf 12) steps 13 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425785202742923100, 425762522310199200⟩ ⟨-732453695740707780, 732407267054594880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t1 := traceStep (rowOf 12) steps 13 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732453695740707780, 732407267054594880⟩ ⟨-1154504864115876420, 1154417107446693720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t2 := traceStep (rowOf 12) steps 13 5066069 90224 96 0x157d8000010368000011328008004004000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154504864115876420, 1154417107446693720⟩ ⟨-1610886344960548740, 1610734230477258180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t3 := traceStep (rowOf 12) steps 13 5156293 67949 96 0x40040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0017e40017fa ⟨-1610886344960548740, 1610734230477258180⟩ ⟨-2033224423373368680, 2033001253118740380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t4 := traceStep (rowOf 12) steps 13 5224242 43618 92 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001166 ⟨-2033224423373368680, 2033001253118740380⟩ ⟨-2339771703834012840, 2339474316545059680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done13 : PLift (Completed (rowOf 12) steps 13 4828870 5267860) :=
  ⟨finishTrace ⟨-425785202742923100, 425762522310199200⟩ (by decide +kernel)
    (Trail.add (Trail.add c13t0.down c13t1.down) (Trail.add c13t2.down (Trail.add c13t3.down c13t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t0 := traceStep (rowOf 36) steps 14 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425787935193020820, 425765076289467600⟩ ⟨-732443640547586940, 732398526423020520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t1 := traceStep (rowOf 36) steps 14 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732443640547586940, 732398526423020520⟩ ⟨-1154505602073200160, 1154417715597300000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t2 := traceStep (rowOf 36) steps 14 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154505602073200160, 1154417715597300000⟩ ⟨-1622697767420746800, 1622543967946699980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t3 := traceStep (rowOf 36) steps 14 5158335 66266 96 0x116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1622697767420746800, 1622543967946699980⟩ ⟨-2035659050591056800, 2035429796309992320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t4 := traceStep (rowOf 36) steps 14 5224601 43259 90 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400 ⟨-2035659050591056800, 2035429796309992320⟩ ⟨-2339756970629955240, 2339462375460110880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done14 : PLift (Completed (rowOf 36) steps 14 4828870 5267860) :=
  ⟨finishTrace ⟨-425787935193020820, 425765076289467600⟩ (by decide +kernel)
    (Trail.add (Trail.add c14t0.down c14t1.down) (Trail.add c14t2.down (Trail.add c14t3.down c14t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t0 := traceStep (rowOf 22) steps 15 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425790231208504680, 425767710988785060⟩ ⟨-732441863472849180, 732397250589841620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t1 := traceStep (rowOf 22) steps 15 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732441863472849180, 732397250589841620⟩ ⟨-1154486636665347300, 1154397452241888960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t2 := traceStep (rowOf 22) steps 15 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154486636665347300, 1154397452241888960⟩ ⟨-1622698816341946980, 1622540090196365340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t3 := traceStep (rowOf 22) steps 15 5158335 66265 96 0x16640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d70017520013b33b200127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1622698816341946980, 1622540090196365340⟩ ⟨-2035642021150238760, 2035418281224223980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t4 := traceStep (rowOf 22) steps 15 5224600 43260 91 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001 ⟨-2035642021150238760, 2035418281224223980⟩ ⟨-2339763840460504920, 2339475453726702480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done15 : PLift (Completed (rowOf 22) steps 15 4828870 5267860) :=
  ⟨finishTrace ⟨-425790231208504680, 425767710988785060⟩ (by decide +kernel)
    (Trail.add (Trail.add c15t0.down c15t1.down) (Trail.add c15t2.down (Trail.add c15t3.down c15t4.down)))⟩
end
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P43
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t0 := traceStep (rowOf 23) steps 16 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425785744561407720, 425763173623082400⟩ ⟨-732444167349811980, 732398766185492280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t1 := traceStep (rowOf 23) steps 16 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732444167349811980, 732398766185492280⟩ ⟨-1154501351511348540, 1154411860727136060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t2 := traceStep (rowOf 23) steps 16 5066069 87794 96 0x4000010364004000011324004004004008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154501351511348540, 1154411860727136060⟩ ⟨-1596918167451364800, 1596770587019427540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t3 := traceStep (rowOf 23) steps 16 5153863 60921 96 0x15ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab40040000134934800146900156540040000124000136836700137036f00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400 ⟨-1596918167451364800, 1596770587019427540⟩ ⟨-1970496205143792480, 1970279390443384440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t4 := traceStep (rowOf 23) steps 16 5214784 52932 96 0x8f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec ⟨-1970496205143792480, 1970279390443384440⟩ ⟨-2338730858722525680, 2338441142159595060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t5 := traceStep (rowOf 23) steps 16 5267716 144 9 0x1001001002004009012024048 ⟨-2338730858722525680, 2338441142159595060⟩ ⟨-2339789280392126640, 2339492714041245420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done16 : PLift (Completed (rowOf 23) steps 16 4828870 5267860) :=
  ⟨finishTrace ⟨-425785744561407720, 425763173623082400⟩ (by decide +kernel)
    (Trail.add (Trail.add c16t0.down (Trail.add c16t1.down c16t2.down)) (Trail.add c16t3.down (Trail.add c16t4.down c16t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t0 := traceStep (rowOf 26) steps 17 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425791082385176340, 425767544041198380⟩ ⟨-732457058529400260, 732409945558339440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t1 := traceStep (rowOf 26) steps 17 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732457058529400260, 732409945558339440⟩ ⟨-1154501203754284680, 1154410212920445600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t2 := traceStep (rowOf 26) steps 17 5066069 91245 96 0x3fd00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154501203754284680, 1154410212920445600⟩ ⟨-1616782305443156460, 1616629799187910080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t3 := traceStep (rowOf 26) steps 17 5157314 67286 96 0x16640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e40013fd ⟨-1616782305443156460, 1616629799187910080⟩ ⟨-2035646495586413220, 2035425821195344200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t4 := traceStep (rowOf 26) steps 17 5224600 43260 91 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001 ⟨-2035646495586413220, 2035425821195344200⟩ ⟨-2339761697942054400, 2339468350725589440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done17 : PLift (Completed (rowOf 26) steps 17 4828870 5267860) :=
  ⟨finishTrace ⟨-425791082385176340, 425767544041198380⟩ (by decide +kernel)
    (Trail.add (Trail.add c17t0.down c17t1.down) (Trail.add c17t2.down (Trail.add c17t3.down c17t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t0 := traceStep (rowOf 35) steps 18 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425796381128954220, 425774088048991080⟩ ⟨-732444330243946740, 732398902017098820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t1 := traceStep (rowOf 35) steps 18 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732444330243946740, 732398902017098820⟩ ⟨-1154487589616572260, 1154400081875798100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t2 := traceStep (rowOf 35) steps 18 5066069 86769 96 0x364004000011324004004004004004000012d900115a4004008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154487589616572260, 1154400081875798100⟩ ⟨-1591043907881127840, 1590894684392612760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t3 := traceStep (rowOf 35) steps 18 5152838 59407 96 0x3fc00140400130930800130f30f00103d40040000126d4004000010724004000012b34004000010ab40040000134934800146900156540040000124000136836700137036f00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001 ⟨-1591043907881127840, 1590894684392612760⟩ ⟨-1953807279297041700, 1953593882268430920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t4 := traceStep (rowOf 35) steps 18 5212245 53891 96 0x130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec0015ec0013fd ⟨-1953807279297041700, 1953593882268430920⟩ ⟨-2327149714382235960, 2326857925535551380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t5 := traceStep (rowOf 35) steps 18 5266136 1724 13 0x100100100200400901202404808f11e00147e ⟨-2327149714382235960, 2326857925535551380⟩ ⟨-2339756359615462200, 2339462169431467080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done18 : PLift (Completed (rowOf 35) steps 18 4828870 5267860) :=
  ⟨finishTrace ⟨-425796381128954220, 425774088048991080⟩ (by decide +kernel)
    (Trail.add (Trail.add c18t0.down (Trail.add c18t1.down c18t2.down)) (Trail.add c18t3.down (Trail.add c18t4.down c18t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t0 := traceStep (rowOf 19) steps 19 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425784408255950520, 425762628297375600⟩ ⟨-732435050013710820, 732389478294033000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t1 := traceStep (rowOf 19) steps 19 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732435050013710820, 732389478294033000⟩ ⟨-1154484269000855100, 1154396242086740940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t2 := traceStep (rowOf 19) steps 19 5066069 86769 96 0x364004000011324004004004008000012d900115a4004004004000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154484269000855100, 1154396242086740940⟩ ⟨-1591050142762056480, 1590901082690546760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t3 := traceStep (rowOf 19) steps 19 5152838 62950 96 0x3ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001 ⟨-1591050142762056480, 1590901082690546760⟩ ⟨-1977076725112688220, 1976861300106929880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t4 := traceStep (rowOf 19) steps 19 5215788 52000 96 0x4808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e4001 ⟨-1977076725112688220, 1976861300106929880⟩ ⟨-2339257506485500020, 2338965173700470700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t5 := traceStep (rowOf 19) steps 19 5267788 72 8 0x1001001002004009012024 ⟨-2339257506485500020, 2338965173700470700⟩ ⟨-2339782736795135940, 2339494343362315020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done19 : PLift (Completed (rowOf 19) steps 19 4828870 5267860) :=
  ⟨finishTrace ⟨-425784408255950520, 425762628297375600⟩ (by decide +kernel)
    (Trail.add (Trail.add c19t0.down (Trail.add c19t1.down c19t2.down)) (Trail.add c19t3.down (Trail.add c19t4.down c19t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t0 := traceStep (rowOf 14) steps 20 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425788662826929780, 425765627450427180⟩ ⟨-732443974961673660, 732397309185642660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t1 := traceStep (rowOf 14) steps 20 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732443974961673660, 732397309185642660⟩ ⟨-1154500603003659660, 1154410441983276240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t2 := traceStep (rowOf 14) steps 20 5066069 91245 96 0x3fd00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154500603003659660, 1154410441983276240⟩ ⟨-1616783123246727240, 1616629237219199280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t3 := traceStep (rowOf 14) steps 20 5157314 66928 96 0x40040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0017e40013fd ⟨-1616783123246727240, 1616629237219199280⟩ ⟨-2033229658868782080, 2033001951034948740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t4 := traceStep (rowOf 14) steps 20 5224242 43618 92 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001166 ⟨-2033229658868782080, 2033001951034948740⟩ ⟨-2339758676974180140, 2339468756944466700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done20 : PLift (Completed (rowOf 14) steps 20 4828870 5267860) :=
  ⟨finishTrace ⟨-425788662826929780, 425765627450427180⟩ (by decide +kernel)
    (Trail.add (Trail.add c20t0.down c20t1.down) (Trail.add c20t2.down (Trail.add c20t3.down c20t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t0 := traceStep (rowOf 42) steps 21 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425801266792088460, 425779322539571280⟩ ⟨-732441445157417940, 732395605129196400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t1 := traceStep (rowOf 42) steps 21 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732441445157417940, 732395605129196400⟩ ⟨-1154521554111830940, 1154430386642099700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t2 := traceStep (rowOf 42) steps 21 5066069 82312 96 0x4004004004000012d900115a4004004004000010d34004000015f20014084004000016160014554004000012e440040040040000166700133900167c0015268000012044004000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154521554111830940, 1154430386642099700⟩ ⟨-1565828044018481460, 1565685361041270840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t3 := traceStep (rowOf 42) steps 21 5148381 59477 96 0x30f00103d40040000126d4004000010724004000012b34004000010ab40040000134934800146900156540040000124000136836700137036f00149d0012510013b54004000013263264004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001036400400001132400400 ⟨-1565828044018481460, 1565685361041270840⟩ ⟨-1925300732408436600, 1925094607480352700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t4 := traceStep (rowOf 42) steps 21 5207858 53604 96 0x12db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec0012f62f60013fd3fc00140400130930800130f ⟨-1925300732408436600, 1925094607480352700⟩ ⟨-2293155621799618380, 2292874095841481040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t5 := traceStep (rowOf 42) steps 21 5261462 6398 22 0x100100100200400901202404808f11e00147e00130430400148e001496001312 ⟨-2293155621799618380, 2292874095841481040⟩ ⟨-2339776122350309160, 2339489125015629720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done21 : PLift (Completed (rowOf 42) steps 21 4828870 5267860) :=
  ⟨finishTrace ⟨-425801266792088460, 425779322539571280⟩ (by decide +kernel)
    (Trail.add (Trail.add c21t0.down (Trail.add c21t1.down c21t2.down)) (Trail.add c21t3.down (Trail.add c21t4.down c21t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t0 := traceStep (rowOf 40) steps 22 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425792287361259420, 425769896943015660⟩ ⟨-732440542797077940, 732395988158842560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t1 := traceStep (rowOf 40) steps 22 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732440542797077940, 732395988158842560⟩ ⟨-1154488708866892140, 1154400252173335860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t2 := traceStep (rowOf 40) steps 22 5066069 91245 96 0x3fd00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154488708866892140, 1154400252173335860⟩ ⟨-1616764362518067420, 1616615651264810280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t3 := traceStep (rowOf 40) steps 22 5157314 64879 96 0x55d4004000013dc0013e53e40013ec0012f62f60013fd3fc00140400130930800161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0013f23f20013fd ⟨-1616764362518067420, 1616615651264810280⟩ ⟨-2019455284892340960, 2019233205469855200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t4 := traceStep (rowOf 40) steps 22 5222193 45649 96 0x1202404808f11e00123f23f00130430400124724700124b24b0013120012db20020020020000125a25900125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001166400400001 ⟨-2019455284892340960, 2019233205469855200⟩ ⟨-2339601584685786120, 2339315036191987140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t5 := traceStep (rowOf 40) steps 22 5267842 18 6 0x1001001002004009 ⟨-2339601584685786120, 2339315036191987140⟩ ⟨-2339736561248891280, 2339442800311872360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done22 : PLift (Completed (rowOf 40) steps 22 4828870 5267860) :=
  ⟨finishTrace ⟨-425792287361259420, 425769896943015660⟩ (by decide +kernel)
    (Trail.add (Trail.add c22t0.down (Trail.add c22t1.down c22t2.down)) (Trail.add c22t3.down (Trail.add c22t4.down c22t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t0 := traceStep (rowOf 34) steps 23 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-425795289431421000, 425772643469446980⟩ ⟨-732451186183897320, 732405493811105940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t1 := traceStep (rowOf 34) steps 23 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-732451186183897320, 732405493811105940⟩ ⟨-1154506609998666960, 1154419568240522640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t2 := traceStep (rowOf 34) steps 23 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1154506609998666960, 1154419568240522640⟩ ⟨-1622704388756777340, 1622552300791971780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t3 := traceStep (rowOf 34) steps 23 5158335 66266 96 0x116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1622704388756777340, 1622552300791971780⟩ ⟨-2035664005515699720, 2035439131088805540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t4 := traceStep (rowOf 34) steps 23 5224601 43259 91 0x100100100200400901202404808f11e00123f23f00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400 ⟨-2035664005515699720, 2035439131088805540⟩ ⟨-2339788540158922860, 2339498982984620100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done23 : PLift (Completed (rowOf 34) steps 23 4828870 5267860) :=
  ⟨finishTrace ⟨-425795289431421000, 425772643469446980⟩ (by decide +kernel)
    (Trail.add (Trail.add c23t0.down c23t1.down) (Trail.add c23t2.down (Trail.add c23t3.down c23t4.down)))⟩
end
end Astra.P43
end
