import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms5P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows5
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells5P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells5P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells5P3

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P5
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 4 2842624 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 4 2842624 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 4 2842624 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 4 2842624 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At6 : PLift (load2 6 20 = reload 4 2842624 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At7 : PLift (load2 7 20 = reload 4 2842624 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At9 : PLift (load2 9 20 = reload 4 2842624 raw2 9 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At10 : PLift (load2 10 20 = reload 4 2842624 raw2 10 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0 ∧ bill2C7.val≠0 ∧ bill2C8.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 4 2842624 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At2 : PLift (load3 2 20 = reload 4 2842624 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At4 : PLift (load3 4 20 = reload 4 2842624 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 4 2842624 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At6 : PLift (load3 6 20 = reload 4 2842624 Half3B0.raw 6 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 4 2842624 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P5

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P5
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan5 Q5.g := by
  refine ⟨?_,rfl,Q5.valid,Q5.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 694 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 4 2842624 (shard 2842624 0 (series plan5 Q5.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=694) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 4 2842624 (shard 2842624 0 (series plan5 Q5.g 1)) ∧
    fee1 0 = size 4 2842624 (shard 2842624 0 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 2842624 0 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 694 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 4 2842624 (shard 2842624 1 (series plan5 Q5.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=694) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 4 2842624 (shard 2842624 1 (series plan5 Q5.g 1)) ∧
    fee1 1 = size 4 2842624 (shard 2842624 1 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 2842624 1 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 694 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 4 2842624 (shard 2842624 2 (series plan5 Q5.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=694) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 4 2842624 (shard 2842624 2 (series plan5 Q5.g 1)) ∧
    fee1 2 = size 4 2842624 (shard 2842624 2 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 2842624 2 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 694 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 4 2842624 (shard 2842624 3 (series plan5 Q5.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=694) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 4 2842624 (shard 2842624 3 (series plan5 Q5.g 1)) ∧
    fee1 3 = size 4 2842624 (shard 2842624 3 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 2842624 3 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 694 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 4 2842624 (shard 2842624 4 (series plan5 Q5.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=694) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 4 2842624 (shard 2842624 4 (series plan5 Q5.g 1)) ∧
    fee1 4 = size 4 2842624 (shard 2842624 4 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 2842624 4 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 694 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 4 2842624 (shard 2842624 5 (series plan5 Q5.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=694) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 4 2842624 (shard 2842624 5 (series plan5 Q5.g 1)) ∧
    fee1 5 = size 4 2842624 (shard 2842624 5 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 2842624 5 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 694 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 4 2842624 (shard 2842624 6 (series plan5 Q5.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=694) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 4 2842624 (shard 2842624 6 (series plan5 Q5.g 1)) ∧
    fee1 6 = size 4 2842624 (shard 2842624 6 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 2842624 6 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 694 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 4 2842624 (shard 2842624 7 (series plan5 Q5.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=694) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 4 2842624 (shard 2842624 7 (series plan5 Q5.g 1)) ∧
    fee1 7 = size 4 2842624 (shard 2842624 7 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 2842624 7 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 694 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 4 2842624 (shard 2842624 8 (series plan5 Q5.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=694) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 4 2842624 (shard 2842624 8 (series plan5 Q5.g 1)) ∧
    fee1 8 = size 4 2842624 (shard 2842624 8 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 2842624 8 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 694 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 4 2842624 (shard 2842624 9 (series plan5 Q5.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=694) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 4 2842624 (shard 2842624 9 (series plan5 Q5.g 1)) ∧
    fee1 9 = size 4 2842624 (shard 2842624 9 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 2842624 9 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 694 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 4 2842624 (shard 2842624 10 (series plan5 Q5.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=694) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 4 2842624 (shard 2842624 10 (series plan5 Q5.g 1)) ∧
    fee1 10 = size 4 2842624 (shard 2842624 10 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 2842624 10 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved10.trans h.1,h.2⟩

theorem onPage11 : source 11 = panel 694 11 plate11 := rfl
theorem atomPage11 : source 11 20 = plate 20 4 2842624 (shard 2842624 11 (series plan5 Q5.g 1)) :=
  (congrFun onPage11 20).trans (sourceBlock aligns (n:=694) (i:=11) plate11)
theorem rootPage11 : load1 11 20 = plate 20 4 2842624 (shard 2842624 11 (series plan5 Q5.g 1)) ∧
    fee1 11 = size 4 2842624 (shard 2842624 11 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root11.val) (x:=source 11 20) (f:=(shard 2842624 11 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 11)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 11) key11
    atomPage11 root11.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved11.trans h.1,h.2⟩

theorem onPage12 : source 12 = panel 694 12 plate12 := rfl
theorem atomPage12 : source 12 20 = plate 20 4 2842624 (shard 2842624 12 (series plan5 Q5.g 1)) :=
  (congrFun onPage12 20).trans (sourceBlock aligns (n:=694) (i:=12) plate12)
theorem rootPage12 : load1 12 20 = plate 20 4 2842624 (shard 2842624 12 (series plan5 Q5.g 1)) ∧
    fee1 12 = size 4 2842624 (shard 2842624 12 (series plan5 Q5.g 1)) := by
  have h := inventory_item (z:=root12.val) (x:=source 12 20) (f:=(shard 2842624 12 (series plan5 Q5.g 1))) (m:=2842624) (h:=4) (fee:=fee1 12)
    (by decide) (by unfold Room; decide) (oneBound aligns 2842624 12) key12
    atomPage12 root12.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved12.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 4 2842624 15 (series plan5 Q5.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=2842624) (i:=13) (by decide)
    exact ⟨(past 13 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=2842624) (i:=14) (by decide)
    exact ⟨(past 14 (by decide)).trans h.1,h.2⟩
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P5
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 4 2842624 9 (series plan5 Q5.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan5 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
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
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P5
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
end Astra.P5
namespace Astra.P5
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 4 2842624 15 37341962 42170836 13 (series plan5 Q5.g 1) (series plan5 Q5.g 1) raw2 := by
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 4 2842624 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At2 : PLift (load2 2 20 = reload 4 2842624 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At8 : PLift (load2 8 20 = reload 4 2842624 raw2 8 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At11 : PLift (load2 11 20 = reload 4 2842624 raw2 11 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At12 : PLift (load2 12 20 = reload 4 2842624 raw2 12 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<13, load2 i 20 = reload 4 2842624 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact branchStamp2At2.down
  · exact joined2At3.down
  · exact joined2At4.down
  · exact joined2At5.down
  · exact joined2At6.down
  · exact joined2At7.down
  · exact branchStamp2At8.down
  · exact joined2At9.down
  · exact joined2At10.down
  · exact branchStamp2At11.down
  · exact branchStamp2At12.down
theorem available2 : Inventory 4 2842624 13 (series plan5 Q5.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 4 2842624 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P5
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 4 2842624 9 (series plan5 Q5.g 2) book2 := by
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
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=8) (by decide) bill2C8.property ok2.down.2.2.2.2.2.2.2.2
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P5.Half3B1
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
end Astra.P5.Half3B1
namespace Astra.P5.Half3B0
noncomputable def ok0 : PLift (z3R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok1 : PLift (z3R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (z3R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (z3R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok4 : PLift (z3R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok5 : PLift (z3R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok6 : PLift (z3R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok7 : PLift (stored7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok8 : PLift (stored8.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok9 : PLift (stored9.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok10 : PLift (stored10.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok11 : PLift (stored11.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok12 : PLift (stored12.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P5.Half3B0
namespace Astra.P5
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 4 2842624 13 29454153 34283028 7
    (partField 2842624 7 false (series plan5 Q5.g 1)) (series plan5 Q5.g 2) Half3B0.raw := by
  have l : Inventory 4 2842624 13 (series plan5 Q5.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 4 2842624 13 (series plan5 Q5.g 2) load2 fee2 := inventoryShort available2 (by decide)
  refine flexible (same:=false) (by decide) (by decide) (by unfold Room; decide) (by decide)
    (by decide) (by decide) (by intro e; cases e) (parts (by decide) l 7 false) r ?_ ?_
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
    · exact onlyPrice (v:=Half3B0.raw 7) (s:=7) (e:=8)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=4) (s:=7) Half3B0.stored7.property)
    · exact onlyPrice (v:=Half3B0.raw 8) (s:=8) (e:=9)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=4) (s:=8) Half3B0.stored8.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg11) Half3B0.stored11.property Half3B0.ok11.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg12) Half3B0.stored12.property Half3B0.ok12.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 4 2842624 13 29454153 34283028 0
    (partField 2842624 7 true (series plan5 Q5.g 1)) (series plan5 Q5.g 2) Half3B1.raw := by
  have l : Inventory 4 2842624 13 (series plan5 Q5.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 4 2842624 13 (series plan5 Q5.g 2) load2 fee2 := inventoryShort available2 (by decide)
  refine flexible (same:=false) (by decide) (by decide) (by unfold Room; decide) (by decide)
    (by decide) (by decide) (by intro e; cases e) (parts (by decide) l 7 true) r ?_ ?_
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
    · exact onlyPrice (v:=Half3B1.raw 7) (s:=7) (e:=8)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=4) (s:=7) Half3B1.stored7.property)
    · exact onlyPrice (v:=Half3B1.raw 8) (s:=8) (e:=9)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=4) (s:=8) Half3B1.stored8.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg11) Half3B1.stored11.property Half3B1.ok11.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg12) Half3B1.stored12.property Half3B1.ok12.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 4 2842624 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 4 2842624 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<7, load3 i 20 = reload 4 2842624 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact joined3At2.down
  · exact branchStamp3At3.down
  · exact joined3At4.down
  · exact joined3At5.down
  · exact joined3At6.down
theorem available3 : Inventory 4 2842624 7 (series plan5 Q5.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 4 2842624 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P5
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 4 2842624 3 (series plan5 Q5.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P5
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R6 : PLift (z5R6.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P5
namespace Astra.P5
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 4 2842624 7 13678535 18507412 0 (series plan5 Q5.g 2) (series plan5 Q5.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=4) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=4) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=4) (s:=2) z5R2.property)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
    · exact Or.inl (accepted (r:=route5R6) z5R6.property pass5R6.down)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P5
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P5
namespace Astra.P5
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 4 2842624 4 5790726 10619604 0 (series plan5 Q5.g 3) (series plan5 Q5.g 3) raw6 := by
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
        (balanceID (xs:=book3) (ys:=book3) (h:=4) (s:=0) z6R0.property)
    · exact Or.inl (accepted (r:=route6R1) z6R1.property pass6R1.down)
    · exact Or.inl (accepted (r:=route6R2) z6R2.property pass6R2.down)
    · exact Or.inl (accepted (r:=route6R3) z6R3.property pass6R3.down)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P5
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
end Astra.P5
namespace Astra.P5
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 4 2842624 10 21566344 26395220 1 (series plan5 Q5.g 2) (series plan5 Q5.g 2) raw4 := by
  refine flexible (same:=true) (x:=load2) (y:=load2) (a:=fee2) (b:=fee2)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (inventoryShort available2 (by decide))
    (inventoryShort available2 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact Or.inl (accepted (r:=route4R0) z4R0.property pass4R0.down)
    · exact onlyPrice (v:=raw4 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=4) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=4) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=4) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=4) (s:=4) z4R4.property)
    · exact onlyPrice (v:=raw4 5) (s:=5) (e:=6)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=4) (s:=5) z4R5.property)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)
    · exact Or.inl (accepted (r:=route4R8) z4R8.property pass4R8.down)
    · exact Or.inl (accepted (r:=route4R9) z4R9.property pass4R9.down)

theorem available4 : Inventory 4 2842624 1 (series plan5 Q5.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P5
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P5
namespace Astra.P5
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 4 2842624 1 0 2731796 0 (series plan5 Q5.g 3) (series plan5 Q5.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P5
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<13, heads 4 2842624 20 2842624 (load1 i 20)=initialValues i := by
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response1 : Responds 4 7887808 53117579 57946452 (series plan5 Q5.g 1) (steps 1) := by
  refine initialRows (n:=13) (m:=2842624) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan5 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 2*(7887808+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 4 15775616 53117578 57946452 (series plan5 Q5.g 2) (steps 2) := by
  have bits : ∀ s : Fin 15, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=53117578) (e:=57946452) (b:=15775616) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 4 23663424 53117577 57946452 (series plan5 Q5.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 13, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 13, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 4 (partField 2842624 7 false (series plan5 Q5.g 1)) (series plan5 Q5.g 2)) (a:=53117577) (e:=57946452) (b:=23663424) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 4 (partField 2842624 7 true (series plan5 Q5.g 1)) (series plan5 Q5.g 2)) (a:=53117577) (e:=57946452) (b:=23663424) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 2842624 7 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=53117577) (e:=57946452) (b:=23663424) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=53117577) (e:=57946452) (b:=23663424) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 4 31551232 53117576 57946452 (series plan5 Q5.g 4) (steps 4) := by
  have bits : ∀ s : Fin 10, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=53117576) (e:=57946452) (b:=31551232) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 4 39439040 53117575 57946452 (series plan5 Q5.g 5) (steps 5) := by
  have bits : ∀ s : Fin 7, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=53117575) (e:=57946452) (b:=39439040) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 4 47326848 53117574 57946452 (series plan5 Q5.g 6) (steps 6) := by
  have bits : ∀ s : Fin 4, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=53117574) (e:=57946452) (b:=47326848) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 4 55214656 53117573 57946452 (series plan5 Q5.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=53117573) (e:=57946452) (b:=55214656) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 4 (k*7887808) (53117580-k) 57946452 (series plan5 Q5.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P5
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨4,2,223,Q5.budget a,boundary⟩
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P5
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 53117580 129574 78 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000010a1800800800800800800800800800800800800800800800800800800800800001183800800800800800800800800800400200100080040020010008004002001001 ⟨-49815465709169761020, 49815207141295630860⟩ ⟨-52547583642460943820, 52547309211739680240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 53247154 130832 68 0x80080000173d8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000017b480080080080080080080080080080080080080080080080080080000101c800800800800800800 ⟨-52547583642460943820, 52547309211739680240⟩ ⟨-55379317365179954160, 55379023941848087880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 53377986 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-55379317365179954160, 55379023941848087880⟩ ⟨-58333427461080865380, 58333108212217705020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 53509058 130258 65 0x8008008008008008008008008008000014d1800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-58333427461080865380, 58333108212217705020⟩ ⟨-61461728530732338480, 61461392575880188920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 53639316 130569 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001608800800800800800800800800800800800800800800800800800800800800800 ⟨-61461728530732338480, 61461392575880188920⟩ ⟨-64732451592238292520, 64732089044535004260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 53769885 130456 66 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000016b98008008008008008008008008008008008008008000016dd800800800 ⟨-64732451592238292520, 64732089044535004260⟩ ⟨-68118768196758415500, 68118371794446128400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t6 := traceStep (rowOf 1) steps 0 53900341 130648 67 0x80080080080080080080080080080080080080080080080080080080080080080080080000153980080080080080080080080080080080080080000111d800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-68118768196758415500, 68118371794446128400⟩ ⟨-71672266981815425520, 71671840158402230880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t7 := traceStep (rowOf 1) steps 0 54030989 129650 66 0x80080080080080080080080080000133b800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001735800800800800800800800800800800800800800800800 ⟨-71672266981815425520, 71671840158402230880⟩ ⟨-75337315509891674400, 75336878755784763180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t8 := traceStep (rowOf 1) steps 0 54160639 131012 67 0x80080080080080080080080080080080080000112880080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000169a800800800800800800800800800800800800800800800 ⟨-75337315509891674400, 75336878755784763180⟩ ⟨-79184250009217022460, 79183768353147579240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t9 := traceStep (rowOf 1) steps 0 54291651 129618 66 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080000130580080080080080080080080080080080000174b800800800800800800800800800800800800800800800800800800800800800800 ⟨-79184250009217022460, 79183768353147579240⟩ ⟨-83136203363632684860, 83135680664149533420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t10 := traceStep (rowOf 1) steps 0 54421269 130539 69 0x80080080080080080000100b800800800800800800800800800800800800800800800800800800800800800001554800800800800800800800800800800001089800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-83136203363632684860, 83135680664149533420⟩ ⟨-87280188839495809500, 87279626097728756160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t11 := traceStep (rowOf 1) steps 0 54551808 129728 65 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000012bf800800800800 ⟨-87280188839495809500, 87279626097728756160⟩ ⟨-91528747644081923700, 91528152168751481400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t12 := traceStep (rowOf 1) steps 0 54681536 130252 66 0x8008008008008008000015208008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000017aa ⟨-91528747644081923700, 91528152168751481400⟩ ⟨-96023638909260770400, 96023007598530734820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t13 := traceStep (rowOf 1) steps 0 54811788 130907 68 0x8008008008008008008008008008008008008008008008008008008008008008008008008000015da8008008008008008008008008008008008008008008008008000017db8008008008008008008008000011a3800800800800800800800800800800800800 ⟨-96023638909260770400, 96023007598530734820⟩ ⟨-100701053069007770820, 100700370203991414360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t14 := traceStep (rowOf 1) steps 0 54942695 129435 68 0x80080080080080080080080080080080080000150d800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001444800800800800800800800800001047800 ⟨-100701053069007770820, 100700370203991414360⟩ ⟨-105473021506931048040, 105472314337596591420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t15 := traceStep (rowOf 1) steps 0 55072130 130909 69 0x8008008008008000010c980080080080080080080080080080080080080080080080080080080080080080080000150d800800800800800800800800800800800800800800800800800800800800800800800001184800800800800800800800800800800800800 ⟨-105473021506931048040, 105472314337596591420⟩ ⟨-110504686999697870880, 110503916846972592720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t16 := traceStep (rowOf 1) steps 0 55203039 130976 70 0x8008008008008008008008008008008008008008008008008000012188008008008008008008000015738008008008008008008008008008008008008008000013638008008008008008008008008008008008008008008008008008008008008008000014ae800800 ⟨-110504686999697870880, 110503916846972592720⟩ ⟨-115674494768923311480, 115673646611003877480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t17 := traceStep (rowOf 1) steps 0 55334015 130169 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001478800800800800800800800800800800800800800800800800800800 ⟨-115674494768923311480, 115673646611003877480⟩ ⟨-121029279126912776760, 121028382953275289940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t18 := traceStep (rowOf 1) steps 0 55464184 130291 70 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000100680080080080080080080080080080080080080000148280080080080080080000120b80080080080080080080080080080080080080000165c800800 ⟨-121029279126912776760, 121028382953275289940⟩ ⟨-126589752698491352760, 126588777876262698780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t19 := traceStep (rowOf 1) steps 0 55594475 130354 67 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001329800800800800800800800800800800800800800800800800800800001207800800800800800800800800800800800800800800800800 ⟨-126589752698491352760, 126588777876262698780⟩ ⟨-132402913508700032520, 132401890478326608720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t20 := traceStep (rowOf 1) steps 0 55724829 129691 70 0x80080080080080000148b80080080080080080080080080080080080080080080080080080080080080080000121180080080080080080080080080080080080080080080080080000155a80080080080080080080080080080080000171480080080080080000178c ⟨-132402913508700032520, 132401890478326608720⟩ ⟨-138370969124798085480, 138369853658180739000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t21 := traceStep (rowOf 1) steps 0 55854520 130283 69 0x8008008008008008008008008000017568008008008008008008008008008008008008008008000016008008008008008008008008008008000012b98008008008008008008008008008008008008008008008000014d8800800800800800800800800800800800 ⟨-138370969124798085480, 138369853658180739000⟩ ⟨-144568779410445799080, 144567590378218848960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t22 := traceStep (rowOf 1) steps 0 55984803 129719 68 0x8008008008008008008008008008008008008008008008008008008008008000011d280080080080080080080080080080080080080080080080080080080080000121f8008008008008008008008008008000016c3800800800800800800800800800800800 ⟨-144568779410445799080, 144567590378218848960⟩ ⟨-150950545004332858260, 150949283228311366680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t23 := traceStep (rowOf 1) steps 0 56114522 130603 73 0x80080080000124d8008008008008008008008008000010bb8008008008008008008008008008008008008008000015ec80080080080000104f8008008008008008008008008008008008008008008008008008008008008008008008000017018008008008000015e1800800800 ⟨-150950545004332858260, 150949283228311366680⟩ ⟨-157588954715946315240, 157587598108420258380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t24 := traceStep (rowOf 1) steps 0 56245125 129077 70 0x8008008008008008008008008008008008000016788008008008008008008008000013758008008008000017638008008008008008008008000010ac800800800800800800800800800800800800800800800800800800001634800800800800800800800800800800 ⟨-157588954715946315240, 157587598108420258380⟩ ⟨-164308445100345607320, 164307016132478072700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t25 := traceStep (rowOf 1) steps 0 56374202 130800 69 0x8008008008008008008008000014658008008008008008008008008008008008008008008008000013028008008008008008008008000017af8008008008008008008008008008008008008008008008000017d6800800800800800800800800800800800800800 ⟨-164308445100345607320, 164307016132478072700⟩ ⟨-171334723699311584580, 171333134544868635780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t26 := traceStep (rowOf 1) steps 0 56505002 129235 69 0x8008008008008008008008008008008008008008008008008008008008008008008000017628008008000016e3800800800800800800800800800800800800800800800800800800800800800800800001123800800800800800800800800800800800800001167 ⟨-171334723699311584580, 171333134544868635780⟩ ⟨-178491535738242848940, 178489831089949495200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t27 := traceStep (rowOf 1) steps 0 56634237 129683 70 0x16d68008008008008008008008008008000017c5800800800800800800800800800800001468800800800800800800800800800800800800800800800800800800001259800800800800800800800800800800800001532800800800800800800800800800800800 ⟨-178491535738242848940, 178489831089949495200⟩ ⟨-185979482201429262780, 185977682705379864180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t28 := traceStep (rowOf 1) steps 0 56763920 129081 72 0x80080080080080080080000134d80080080000127880080080080080080080080080080000134e8008008008008008008008008008000014c18008008008008008008008008008008008008008008008008000015a18008008008008008008008008008000014be800800800 ⟨-185979482201429262780, 185977682705379864180⟩ ⟨-193622446563894545820, 193620503300652971340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t29 := traceStep (rowOf 1) steps 0 56893001 129374 75 0x8000011848008008000010ce800800800800800800800800800800800800800800800800001549800800800800800800800800800800800800800800800800800800800001282800800800001547800800800800800800001093800800800800800800800800800800001160800800800 ⟨-193622446563894545820, 193620503300652971340⟩ ⟨-201440394646634784900, 201438354247964137920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t30 := traceStep (rowOf 1) steps 0 57022375 130660 76 0x80080080000104880080080080080080080080080000108a8008008008008008000013628008008008008008008008008008008008008008008008008008000010d28008008000012ed80080080080080080080080080000139d8008008008008008008008008000012cd800800800800800 ⟨-201440394646634784900, 201438354247964137920⟩ ⟨-209493479518985915400, 209491281197230514580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t31 := traceStep (rowOf 1) steps 0 57153035 130928 71 0x8008008000012a48008008008008008008008008008008000012bb8008008008008008008008008008008008008008000014f58008008008008008008008008008008000015b3800800800800800800800800800800800800800800001764800800800800800800800800 ⟨-209493479518985915400, 209491281197230514580⟩ ⟨-217797522427331526960, 217795157663043077460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t32 := traceStep (rowOf 1) steps 0 57283963 130714 76 0x80080080080000127f8008008008008000015aa80080080080080080080080080080000132c80080080080080000112f8008008008008008008008000017bb8008008008008008008008008008000014378008008008008000012c8800800800800800800800800001354800800800800800 ⟨-217797522427331526960, 217795157663043077460⟩ ⟨-226293602972383472400, 226291055853947035980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t33 := traceStep (rowOf 1) steps 0 57414677 129395 72 0x8008008000013ed80080000146480080080080080080080080080080080080000143980080000126b80080080080080080080080080080080080080080080000176f800800800800800800800800800800800800001309800800800800800800800800800800800800800800 ⟨-226293602972383472400, 226291055853947035980⟩ ⟨-234938375245806254820, 234935620509629271540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t34 := traceStep (rowOf 1) steps 0 57544072 129180 74 0x8000013d380080080080080080080080080080080080080080080080000160e8008008008000013178008000016538008008008000017908008008008008008008008008008008008008008008008000012398008008008008008008008008008008008000013c98008000017b7800 ⟨-234938375245806254820, 234935620509629271540⟩ ⟨-243715751910276104760, 243712800985227167580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t35 := traceStep (rowOf 1) steps 0 57673252 131040 74 0x8008008008008008000010a880080080080080080080080080080080000179f80080080080080080080080000140b8008008008000016a8800800800800800800800800800800800800800800800800800800800800800800001506800800800800001293800800001546800800800 ⟨-243715751910276104760, 243712800985227167580⟩ ⟨-252796805165543318820, 252793599935862382740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t36 := traceStep (rowOf 1) steps 0 57804292 129344 77 0x8008008000012658008008008008008008008000012278008008008008008000012768008008008008008000011d08008008008000017778008008008008008008008008008008008008008000013bc8008008008008008000014118008008008008008000012e480080080080000163d800800 ⟨-252796805165543318820, 252793599935862382740⟩ ⟨-261953425348654851000, 261950003711161867080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t37 := traceStep (rowOf 1) steps 0 57933636 12816 17 0x100100100200500a01402704e800800800001172800800800 ⟨-261953425348654851000, 261950003711161867080⟩ ⟨-262868029804931887980, 262864625472082380180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 53117580 57946452) :=
  ⟨finishTrace ⟨-49815465709169761020, 49815207141295630860⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add (Trail.add c0t0.down c0t1.down) (Trail.add c0t2.down c0t3.down)) (Trail.add (Trail.add c0t4.down c0t5.down) (Trail.add c0t6.down (Trail.add c0t7.down c0t8.down)))) (Trail.add (Trail.add (Trail.add c0t9.down c0t10.down) (Trail.add c0t11.down (Trail.add c0t12.down c0t13.down))) (Trail.add (Trail.add c0t14.down c0t15.down) (Trail.add c0t16.down (Trail.add c0t17.down c0t18.down))))) (Trail.add (Trail.add (Trail.add (Trail.add c0t19.down c0t20.down) (Trail.add c0t21.down c0t22.down)) (Trail.add (Trail.add c0t23.down c0t24.down) (Trail.add c0t25.down (Trail.add c0t26.down c0t27.down)))) (Trail.add (Trail.add (Trail.add c0t28.down c0t29.down) (Trail.add c0t30.down (Trail.add c0t31.down c0t32.down))) (Trail.add (Trail.add c0t33.down c0t34.down) (Trail.add c0t35.down (Trail.add c0t36.down c0t37.down))))))⟩
end
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P5
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 2) steps 1 53117580 129574 78 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000010a1800800800800800800800800800800800800800800800800800800800800001183800800800800800800800800800400200100080040020010008004002001001 ⟨-49815589732888234080, 49815328376351467860⟩ ⟨-52547541411976280880, 52547274271844740920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 2) steps 1 53247154 130832 68 0x80080000173d8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000017b480080080080080080080080080080080080080080080080080080000101c800800800800800800 ⟨-52547541411976280880, 52547274271844740920⟩ ⟨-55379206558123767900, 55378914322997174700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 2) steps 1 53377986 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-55379206558123767900, 55378914322997174700⟩ ⟨-58333444599858125880, 58333134722514908760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 2) steps 1 53509058 130258 65 0x8008008008008008008008008008000014d1800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-58333444599858125880, 58333134722514908760⟩ ⟨-61461758364345408720, 61461404702073957000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 2) steps 1 53639316 130569 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001608800800800800800800800800800800800800800800800800800800800800800 ⟨-61461758364345408720, 61461404702073957000⟩ ⟨-64732454207606374980, 64732087301302977360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 2) steps 1 53769885 130456 66 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000016b98008008008008008008008008008008008008008000016dd800800800 ⟨-64732454207606374980, 64732087301302977360⟩ ⟨-68118860600380761360, 68118480905031833220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t6 := traceStep (rowOf 2) steps 1 53900341 130648 67 0x80080080080080080080080080080080080080080080080080080080080080080080080000153980080080080080080080080080080080080080000111d800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-68118860600380761360, 68118480905031833220⟩ ⟨-71672298747589672860, 71671877506663660800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t7 := traceStep (rowOf 2) steps 1 54030989 129650 66 0x80080080080080080080080080000133b800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001735800800800800800800800800800800800800800800800 ⟨-71672298747589672860, 71671877506663660800⟩ ⟨-75337199123989918080, 75336745263750308520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t8 := traceStep (rowOf 2) steps 1 54160639 131012 67 0x80080080080080080080080080080080080000112880080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000169a800800800800800800800800800800800800800800800 ⟨-75337199123989918080, 75336745263750308520⟩ ⟨-79184166306560685300, 79183668962392835820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t9 := traceStep (rowOf 2) steps 1 54291651 129618 66 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080000130580080080080080080080080080080080000174b800800800800800800800800800800800800800800800800800800800800800800 ⟨-79184166306560685300, 79183668962392835820⟩ ⟨-83136334658656721820, 83135818701969720540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t10 := traceStep (rowOf 2) steps 1 54421269 130539 69 0x80080080080080080000100b800800800800800800800800800800800800800800800800800800800800800001554800800800800800800800800800800001089800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-83136334658656721820, 83135818701969720540⟩ ⟨-87280358460526922880, 87279813612811849680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t11 := traceStep (rowOf 2) steps 1 54551808 129728 65 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000012bf800800800800 ⟨-87280358460526922880, 87279813612811849680⟩ ⟨-91528711207725719760, 91528118488381488060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t12 := traceStep (rowOf 2) steps 1 54681536 130252 66 0x8008008008008008000015208008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000017aa ⟨-91528711207725719760, 91528118488381488060⟩ ⟨-96023691985103568000, 96023057589582118380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t13 := traceStep (rowOf 2) steps 1 54811788 130907 68 0x8008008008008008008008008008008008008008008008008008008008008008008008008000015da8008008008008008008008008008008008008008008008008000017db8008008008008008008008000011a3800800800800800800800800800800800800 ⟨-96023691985103568000, 96023057589582118380⟩ ⟨-100701236600643723660, 100700576107732951560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t14 := traceStep (rowOf 2) steps 1 54942695 129435 68 0x80080080080080080080080080080080080000150d800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001444800800800800800800800800001047800 ⟨-100701236600643723660, 100700576107732951560⟩ ⟨-105472984682107702380, 105472241637717792180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t15 := traceStep (rowOf 2) steps 1 55072130 130909 69 0x8008008008008000010c980080080080080080080080080080080080080080080080080080080080080080080000150d800800800800800800800800800800800800800800800800800800800800800800800001184800800800800800800800800800800800800 ⟨-105472984682107702380, 105472241637717792180⟩ ⟨-110504431342153133460, 110503657711666498440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t16 := traceStep (rowOf 2) steps 1 55203039 130976 70 0x8008008008008008008008008008008008008008008008008000012188008008008008008008000015738008008008008008008008008008008008008008000013638008008008008008008008008008008008008008008008008008008008008008000014ae800800 ⟨-110504431342153133460, 110503657711666498440⟩ ⟨-115674268100945490720, 115673455105548010020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t17 := traceStep (rowOf 2) steps 1 55334015 130169 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001478800800800800800800800800800800800800800800800800800800 ⟨-115674268100945490720, 115673455105548010020⟩ ⟨-121029113418873694860, 121028224373439765480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t18 := traceStep (rowOf 2) steps 1 55464184 130291 70 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000100680080080080080080080080080080080080080000148280080080080080080000120b80080080080080080080080080080080080080000165c800800 ⟨-121029113418873694860, 121028224373439765480⟩ ⟨-126589702499527265040, 126588720158738264700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t19 := traceStep (rowOf 2) steps 1 55594475 130354 67 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001329800800800800800800800800800800800800800800800800800800001207800800800800800800800800800800800800800800800800 ⟨-126589702499527265040, 126588720158738264700⟩ ⟨-132402883513527695460, 132401831906348678100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t20 := traceStep (rowOf 2) steps 1 55724829 129691 70 0x80080080080080000148b80080080080080080080080080080080080080080080080080080080080080080000121180080080080080080080080080080080080080080080080080000155a80080080080080080080080080080080000171480080080080080000178c ⟨-132402883513527695460, 132401831906348678100⟩ ⟨-138371051966681373420, 138369956440134171060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t21 := traceStep (rowOf 2) steps 1 55854520 130283 69 0x8008008008008008008008008000017568008008008008008008008008008008008008008008000016008008008008008008008008008008000012b98008008008008008008008008008008008008008008008000014d8800800800800800800800800800800800 ⟨-138371051966681373420, 138369956440134171060⟩ ⟨-144568745007421182000, 144567552824334133620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t22 := traceStep (rowOf 2) steps 1 55984803 129719 68 0x8008008008008008008008008008008008008008008008008008008008008000011d280080080080080080080080080080080080080080080080080080080080000121f8008008008008008008008008008000016c3800800800800800800800800800800800 ⟨-144568745007421182000, 144567552824334133620⟩ ⟨-150950485892439160200, 150949202009571611520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t23 := traceStep (rowOf 2) steps 1 56114522 130603 73 0x80080080000124d8008008008008008008008008000010bb8008008008008008008008008008008008008008000015ec80080080080000104f8008008008008008008008008008008008008008008008008008008008008008008008000017018008008008000015e1800800800 ⟨-150950485892439160200, 150949202009571611520⟩ ⟨-157588800734351492100, 157587407865604362660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t24 := traceStep (rowOf 2) steps 1 56245125 129077 70 0x8008008008008008008008008008008008000016788008008008008008008008000013758008008008000017638008008008008008008008000010ac800800800800800800800800800800800800800800800800800800001634800800800800800800800800800800 ⟨-157588800734351492100, 157587407865604362660⟩ ⟨-164308199626070324580, 164306761258364085480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t25 := traceStep (rowOf 2) steps 1 56374202 130800 69 0x8008008008008008008008000014658008008008008008008008008008008008008008008008000013028008008008008008008008000017af8008008008008008008008008008008008008008008008000017d6800800800800800800800800800800800800800 ⟨-164308199626070324580, 164306761258364085480⟩ ⟨-171334689948770470080, 171333135633040046820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t26 := traceStep (rowOf 2) steps 1 56505002 129235 69 0x8008008008008008008008008008008008008008008008008008008008008008008000017628008008000016e3800800800800800800800800800800800800800800800800800800800800800800800001123800800800800800800800800800800800800001167 ⟨-171334689948770470080, 171333135633040046820⟩ ⟨-178491841903946862060, 178490130096063967020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t27 := traceStep (rowOf 2) steps 1 56634237 129683 70 0x16d68008008008008008008008008008000017c5800800800800800800800800800800001468800800800800800800800800800800800800800800800800800800001259800800800800800800800800800800800001532800800800800800800800800800800800 ⟨-178491841903946862060, 178490130096063967020⟩ ⟨-185979875955711822600, 185978081001371505840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t28 := traceStep (rowOf 2) steps 1 56763920 129081 72 0x80080080080080080080000134d80080080000127880080080080080080080080080080000134e8008008008008008008008008008000014c18008008008008008008008008008008008008008008008008000015a18008008008008008008008008008000014be800800800 ⟨-185979875955711822600, 185978081001371505840⟩ ⟨-193622783766819736980, 193620808269137807040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t29 := traceStep (rowOf 2) steps 1 56893001 129374 75 0x8000011848008008000010ce800800800800800800800800800800800800800800800800001549800800800800800800800800800800800800800800800800800800800001282800800800001547800800800800800800001093800800800800800800800800800800001160800800800 ⟨-193622783766819736980, 193620808269137807040⟩ ⟨-201440687160754020840, 201438631386549485880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t30 := traceStep (rowOf 2) steps 1 57022375 130660 76 0x80080080000104880080080080080080080080080000108a8008008008008008000013628008008008008008008008008008008008008008008008008008000010d28008008000012ed80080080080080080080080080000139d8008008008008008008008008000012cd800800800800800 ⟨-201440687160754020840, 201438631386549485880⟩ ⟨-209494005137321439360, 209491780818975024720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t31 := traceStep (rowOf 2) steps 1 57153035 130928 71 0x8008008000012a48008008008008008008008008008008000012bb8008008008008008008008008008008008008008000014f58008008008008008008008008008008000015b3800800800800800800800800800800800800800800001764800800800800800800800800 ⟨-209494005137321439360, 209491780818975024720⟩ ⟨-217797963331851393960, 217795591927294668420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t32 := traceStep (rowOf 2) steps 1 57283963 130714 76 0x80080080080000127f8008008008008000015aa80080080080080080080080080080000132c80080080080080000112f8008008008008008008008000017bb8008008008008008008008008008000014378008008008008000012c8800800800800800800800800001354800800800800800 ⟨-217797963331851393960, 217795591927294668420⟩ ⟨-226293701306283748200, 226291150426011853560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t33 := traceStep (rowOf 2) steps 1 57414677 129395 72 0x8008008000013ed80080000146480080080080080080080080080080080080000143980080000126b80080080080080080080080080080080080080080080000176f800800800800800800800800800800800800001309800800800800800800800800800800800800800800 ⟨-226293701306283748200, 226291150426011853560⟩ ⟨-234938135094253024560, 234935422894640971020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t34 := traceStep (rowOf 2) steps 1 57544072 129180 74 0x8000013d380080080080080080080080080080080080080080080080000160e8008008008000013178008000016538008008008000017908008008008008008008008008008008008008008008008000012398008008008008008008008008008008008000013c98008000017b7800 ⟨-234938135094253024560, 234935422894640971020⟩ ⟨-243715477119699781980, 243712580162939503140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t35 := traceStep (rowOf 2) steps 1 57673252 131040 74 0x8008008008008008000010a880080080080080080080080080080080000179f80080080080080080080080000140b8008008008000016a8800800800800800800800800800800800800800800800800800800800800800800001506800800800800001293800800001546800800800 ⟨-243715477119699781980, 243712580162939503140⟩ ⟨-252796270910880357780, 252793135285640374740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t36 := traceStep (rowOf 2) steps 1 57804292 129344 77 0x8008008000012658008008008008008008008000012278008008008008008000012768008008008008008000011d08008008008000017778008008008008008008008008008008008008008000013bc8008008008008008000014118008008008008008000012e480080080080000163d800800 ⟨-252796270910880357780, 252793135285640374740⟩ ⟨-261953011326222354600, 261949589688811987620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t37 := traceStep (rowOf 2) steps 1 57933636 12816 17 0x100100100200500a01402704e800800800001172800800800 ⟨-261953011326222354600, 261949589688811987620⟩ ⟨-262867614153058059600, 262864249149673602060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 2) steps 1 53117580 57946452) :=
  ⟨finishTrace ⟨-49815589732888234080, 49815328376351467860⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add (Trail.add c1t0.down c1t1.down) (Trail.add c1t2.down c1t3.down)) (Trail.add (Trail.add c1t4.down c1t5.down) (Trail.add c1t6.down (Trail.add c1t7.down c1t8.down)))) (Trail.add (Trail.add (Trail.add c1t9.down c1t10.down) (Trail.add c1t11.down (Trail.add c1t12.down c1t13.down))) (Trail.add (Trail.add c1t14.down c1t15.down) (Trail.add c1t16.down (Trail.add c1t17.down c1t18.down))))) (Trail.add (Trail.add (Trail.add (Trail.add c1t19.down c1t20.down) (Trail.add c1t21.down c1t22.down)) (Trail.add (Trail.add c1t23.down c1t24.down) (Trail.add c1t25.down (Trail.add c1t26.down c1t27.down)))) (Trail.add (Trail.add (Trail.add c1t28.down c1t29.down) (Trail.add c1t30.down (Trail.add c1t31.down c1t32.down))) (Trail.add (Trail.add c1t33.down c1t34.down) (Trail.add c1t35.down (Trail.add c1t36.down c1t37.down))))))⟩
end
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P5
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 4) steps 2 53117580 129574 78 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000010a1800800800800800800800800800800800800800800800800800800800800001183800800800800800800800800800400200100080040020010008004002001001 ⟨-49815626883811926480, 49815366018078367560⟩ ⟨-52547543368472186160, 52547274931238662260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 4) steps 2 53247154 130832 68 0x80080000173d8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000017b480080080080080080080080080080080080080080080080080080000101c800800800800800800 ⟨-52547543368472186160, 52547274931238662260⟩ ⟨-55379281885845502620, 55378998640630185360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 4) steps 2 53377986 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-55379281885845502620, 55378998640630185360⟩ ⟨-58333397647415255400, 58333079701981772520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 4) steps 2 53509058 130258 65 0x8008008008008008008008008008000014d1800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-58333397647415255400, 58333079701981772520⟩ ⟨-61461731429351784300, 61461390112705873920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 4) steps 2 53639316 130569 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001608800800800800800800800800800800800800800800800800800800800800800 ⟨-61461731429351784300, 61461390112705873920⟩ ⟨-64732489183884356100, 64732111324692579600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 4) steps 2 53769885 130456 66 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000016b98008008008008008008008008008008008008008000016dd800800800 ⟨-64732489183884356100, 64732111324692579600⟩ ⟨-68118873054796108440, 68118490507028557680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t6 := traceStep (rowOf 4) steps 2 53900341 130648 67 0x80080080080080080080080080080080080080080080080080080080080080080080080000153980080080080080080080080080080080080080000111d800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-68118873054796108440, 68118490507028557680⟩ ⟨-71672374416213207420, 71671963568668333920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t7 := traceStep (rowOf 4) steps 2 54030989 129650 66 0x80080080080080080080080080000133b800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001735800800800800800800800800800800800800800800800 ⟨-71672374416213207420, 71671963568668333920⟩ ⟨-75337215830260762140, 75336774503879241360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t8 := traceStep (rowOf 4) steps 2 54160639 131012 67 0x80080080080080080080080080080080080000112880080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000169a800800800800800800800800800800800800800800800 ⟨-75337215830260762140, 75336774503879241360⟩ ⟨-79184146243872707100, 79183679295411613020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t9 := traceStep (rowOf 4) steps 2 54291651 129618 66 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080000130580080080080080080080080080080080000174b800800800800800800800800800800800800800800800800800800800800800800 ⟨-79184146243872707100, 79183679295411613020⟩ ⟨-83136132067715670300, 83135627653777685280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t10 := traceStep (rowOf 4) steps 2 54421269 130539 69 0x80080080080080080000100b800800800800800800800800800800800800800800800800800800800800800001554800800800800800800800800800800001089800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-83136132067715670300, 83135627653777685280⟩ ⟨-87280239290277823860, 87279691028750189760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t11 := traceStep (rowOf 4) steps 2 54551808 129728 65 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000012bf800800800800 ⟨-87280239290277823860, 87279691028750189760⟩ ⟨-91528642760219079660, 91528028957840269620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t12 := traceStep (rowOf 4) steps 2 54681536 130252 66 0x8008008008008008000015208008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000017aa ⟨-91528642760219079660, 91528028957840269620⟩ ⟨-96023591460850716180, 96022933077521602740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t13 := traceStep (rowOf 4) steps 2 54811788 130907 68 0x8008008008008008008008008008008008008008008008008008008008008008008008008000015da8008008008008008008008008008008008008008008008008000017db8008008008008008008008000011a3800800800800800800800800800800800800 ⟨-96023591460850716180, 96022933077521602740⟩ ⟨-100700969380251255120, 100700283480739295640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t14 := traceStep (rowOf 4) steps 2 54942695 129435 68 0x80080080080080080080080080080080080000150d800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001444800800800800800800800800001047800 ⟨-100700969380251255120, 100700283480739295640⟩ ⟨-105472953600830757900, 105472225614257072340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t15 := traceStep (rowOf 4) steps 2 55072130 130909 69 0x8008008008008000010c980080080080080080080080080080080080080080080080080080080080080080080000150d800800800800800800800800800800800800800800800800800800800800800800800001184800800800800800800800800800800800800 ⟨-105472953600830757900, 105472225614257072340⟩ ⟨-110504542795233084960, 110503756505587858560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t16 := traceStep (rowOf 4) steps 2 55203039 130976 70 0x8008008008008008008008008008008008008008008008008000012188008008008008008008000015738008008008008008008008008008008008008008000013638008008008008008008008008008008008008008008008008008008008008008000014ae800800 ⟨-110504542795233084960, 110503756505587858560⟩ ⟨-115674256689779169480, 115673408903673949440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t17 := traceStep (rowOf 4) steps 2 55334015 130169 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001478800800800800800800800800800800800800800800800800800800 ⟨-115674256689779169480, 115673408903673949440⟩ ⟨-121029257951521753260, 121028350270152621660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t18 := traceStep (rowOf 4) steps 2 55464184 130291 70 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000100680080080080080080080080080080080080080000148280080080080080080000120b80080080080080080080080080080080080080000165c800800 ⟨-121029257951521753260, 121028350270152621660⟩ ⟨-126589902183742644780, 126588956595299475060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t19 := traceStep (rowOf 4) steps 2 55594475 130354 67 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001329800800800800800800800800800800800800800800800800800800001207800800800800800800800800800800800800800800800800 ⟨-126589902183742644780, 126588956595299475060⟩ ⟨-132402938386076442840, 132401927221765662300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t20 := traceStep (rowOf 4) steps 2 55724829 129691 70 0x80080080080080000148b80080080080080080080080080080080080080080080080080080080080080080000121180080080080080080080080080080080080080080080080080000155a80080080080080080080080080080080000171480080080080080000178c ⟨-132402938386076442840, 132401927221765662300⟩ ⟨-138371023253112624660, 138369922190216217060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t21 := traceStep (rowOf 4) steps 2 55854520 130283 69 0x8008008008008008008008008000017568008008008008008008008008008008008008008008000016008008008008008008008008008008000012b98008008008008008008008008008008008008008008008000014d8800800800800800800800800800800800 ⟨-138371023253112624660, 138369922190216217060⟩ ⟨-144568855518236440620, 144567673657652371560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t22 := traceStep (rowOf 4) steps 2 55984803 129719 68 0x8008008008008008008008008008008008008008008008008008008008008000011d280080080080080080080080080080080080080080080080080080080080000121f8008008008008008008008008008000016c3800800800800800800800800800800800 ⟨-144568855518236440620, 144567673657652371560⟩ ⟨-150950586900234896040, 150949328871485237520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t23 := traceStep (rowOf 4) steps 2 56114522 130603 73 0x80080080000124d8008008008008008008008008000010bb8008008008008008008008008008008008008008000015ec80080080080000104f8008008008008008008008008008008008008008008008008008008008008008008008000017018008008008000015e1800800800 ⟨-150950586900234896040, 150949328871485237520⟩ ⟨-157588783980985606620, 157587414971397089280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t24 := traceStep (rowOf 4) steps 2 56245125 129077 70 0x8008008008008008008008008008008008000016788008008008008008008008000013758008008008000017638008008008008008008008000010ac800800800800800800800800800800800800800800800800800800001634800800800800800800800800800800 ⟨-157588783980985606620, 157587414971397089280⟩ ⟨-164308231269581863380, 164306804124854329680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t25 := traceStep (rowOf 4) steps 2 56374202 130800 69 0x8008008008008008008008000014658008008008008008008008008008008008008008008008000013028008008008008008008008000017af8008008008008008008008008008008008008008008008000017d6800800800800800800800800800800800800800 ⟨-164308231269581863380, 164306804124854329680⟩ ⟨-171334784785551696960, 171333221475367784700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t26 := traceStep (rowOf 4) steps 2 56505002 129235 69 0x8008008008008008008008008008008008008008008008008008008008008008008000017628008008000016e3800800800800800800800800800800800800800800800800800800800800800800800001123800800800800800800800800800800800800001167 ⟨-171334784785551696960, 171333221475367784700⟩ ⟨-178491859324683334080, 178490213286065667000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t27 := traceStep (rowOf 4) steps 2 56634237 129683 70 0x16d68008008008008008008008008008000017c5800800800800800800800800800800001468800800800800800800800800800800800800800800800800800800001259800800800800800800800800800800800001532800800800800800800800800800800800 ⟨-178491859324683334080, 178490213286065667000⟩ ⟨-185980107721831971240, 185978255454033341880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t28 := traceStep (rowOf 4) steps 2 56763920 129081 72 0x80080080080080080080000134d80080080000127880080080080080080080080080080000134e8008008008008008008008008008000014c18008008008008008008008008008008008008008008008008000015a18008008008008008008008008008000014be800800800 ⟨-185980107721831971240, 185978255454033341880⟩ ⟨-193622757293327815320, 193620861820212917580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t29 := traceStep (rowOf 4) steps 2 56893001 129374 75 0x8000011848008008000010ce800800800800800800800800800800800800800800800800001549800800800800800800800800800800800800800800800800800800800001282800800800001547800800800800800800001093800800800800800800800800800800001160800800800 ⟨-193622757293327815320, 193620861820212917580⟩ ⟨-201440658527349185700, 201438602944733454720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t30 := traceStep (rowOf 4) steps 2 57022375 130660 76 0x80080080000104880080080080080080080080080000108a8008008008008008000013628008008008008008008008008008008008008008008008008008000010d28008008000012ed80080080080080080080080080000139d8008008008008008008008008000012cd800800800800800 ⟨-201440658527349185700, 201438602944733454720⟩ ⟨-209493907096109075160, 209491707694217103120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t31 := traceStep (rowOf 4) steps 2 57153035 130928 71 0x8008008000012a48008008008008008008008008008008000012bb8008008008008008008008008008008008008008000014f58008008008008008008008008008008000015b3800800800800800800800800800800800800800800001764800800800800800800800800 ⟨-209493907096109075160, 209491707694217103120⟩ ⟨-217797833754975060720, 217795461869202399840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t32 := traceStep (rowOf 4) steps 2 57283963 130714 76 0x80080080080000127f8008008008008000015aa80080080080080080080080080080000132c80080080080080000112f8008008008008008008008000017bb8008008008008008008008008008000014378008008008008000012c8800800800800800800800800001354800800800800800 ⟨-217797833754975060720, 217795461869202399840⟩ ⟨-226293552351679919820, 226290985025481097260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t33 := traceStep (rowOf 4) steps 2 57414677 129395 72 0x8008008000013ed80080000146480080080080080080080080080080080080000143980080000126b80080080080080080080080080080080080080080080000176f800800800800800800800800800800800800001309800800800800800800800800800800800800800800 ⟨-226293552351679919820, 226290985025481097260⟩ ⟨-234938275328657559540, 234935555854300258020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t34 := traceStep (rowOf 4) steps 2 57544072 129180 74 0x8000013d380080080080080080080080080080080080080080080080000160e8008008008000013178008000016538008008008000017908008008008008008008008008008008008008008008008000012398008008008008008008008008008008008000013c98008000017b7800 ⟨-234938275328657559540, 234935555854300258020⟩ ⟨-243715555566538329540, 243712653740992744980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t35 := traceStep (rowOf 4) steps 2 57673252 131040 74 0x8008008008008008000010a880080080080080080080080080080080000179f80080080080080080080080000140b8008008008000016a8800800800800800800800800800800800800800800800800800800800800800800001506800800800800001293800800001546800800800 ⟨-243715555566538329540, 243712653740992744980⟩ ⟨-252796417668963342300, 252793277358204246720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t36 := traceStep (rowOf 4) steps 2 57804292 129344 77 0x8008008000012658008008008008008008008000012278008008008008008000012768008008008008008000011d08008008008000017778008008008008008008008008008008008008008000013bc8008008008008008000014118008008008008008000012e480080080080000163d800800 ⟨-252796417668963342300, 252793277358204246720⟩ ⟨-261953080649441094900, 261949655824638238380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t37 := traceStep (rowOf 4) steps 2 57933636 12816 17 0x100100100200500a01402704e800800800001172800800800 ⟨-261953080649441094900, 261949655824638238380⟩ ⟨-262867703231333767140, 262864307976527903940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 4) steps 2 53117580 57946452) :=
  ⟨finishTrace ⟨-49815626883811926480, 49815366018078367560⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add (Trail.add c2t0.down c2t1.down) (Trail.add c2t2.down c2t3.down)) (Trail.add (Trail.add c2t4.down c2t5.down) (Trail.add c2t6.down (Trail.add c2t7.down c2t8.down)))) (Trail.add (Trail.add (Trail.add c2t9.down c2t10.down) (Trail.add c2t11.down (Trail.add c2t12.down c2t13.down))) (Trail.add (Trail.add c2t14.down c2t15.down) (Trail.add c2t16.down (Trail.add c2t17.down c2t18.down))))) (Trail.add (Trail.add (Trail.add (Trail.add c2t19.down c2t20.down) (Trail.add c2t21.down c2t22.down)) (Trail.add (Trail.add c2t23.down c2t24.down) (Trail.add c2t25.down (Trail.add c2t26.down c2t27.down)))) (Trail.add (Trail.add (Trail.add c2t28.down c2t29.down) (Trail.add c2t30.down (Trail.add c2t31.down c2t32.down))) (Trail.add (Trail.add c2t33.down c2t34.down) (Trail.add c2t35.down (Trail.add c2t36.down c2t37.down))))))⟩
end
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P5
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 3) steps 3 53117580 129574 78 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000010a1800800800800800800800800800800800800800800800800800800800800001183800800800800800800800800800400200100080040020010008004002001001 ⟨-49815788771950159560, 49815527482358867880⟩ ⟨-52547611970693847840, 52547335840294082760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 3) steps 3 53247154 130832 68 0x80080000173d8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000017b480080080080080080080080080080080080080080080080080080000101c800800800800800800 ⟨-52547611970693847840, 52547335840294082760⟩ ⟨-55379254273106625120, 55378964010811989240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 3) steps 3 53377986 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-55379254273106625120, 55378964010811989240⟩ ⟨-58333479427421886660, 58333171887378481800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 3) steps 3 53509058 130258 65 0x8008008008008008008008008008000014d1800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-58333479427421886660, 58333171887378481800⟩ ⟨-61461630948501945420, 61461299882333008140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 3) steps 3 53639316 130569 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001608800800800800800800800800800800800800800800800800800800800800800 ⟨-61461630948501945420, 61461299882333008140⟩ ⟨-64732448836416224220, 64732082562479985660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 3) steps 3 53769885 130456 66 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000016b98008008008008008008008008008008008008008000016dd800800800 ⟨-64732448836416224220, 64732082562479985660⟩ ⟨-68118736562800432320, 68118368231771684820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t6 := traceStep (rowOf 3) steps 3 53900341 130648 67 0x80080080080080080080080080080080080080080080080080080080080080080080080000153980080080080080080080080080080080080080000111d800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-68118736562800432320, 68118368231771684820⟩ ⟨-71672171851597608060, 71671749748310983320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t7 := traceStep (rowOf 3) steps 3 54030989 129650 66 0x80080080080080080080080080000133b800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001735800800800800800800800800800800800800800800800 ⟨-71672171851597608060, 71671749748310983320⟩ ⟨-75337154553199023660, 75336708290633192760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t8 := traceStep (rowOf 3) steps 3 54160639 131012 67 0x80080080080080080080080080080080080000112880080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000169a800800800800800800800800800800800800800800800 ⟨-75337154553199023660, 75336708290633192760⟩ ⟨-79184078080665610080, 79183588990989499380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t9 := traceStep (rowOf 3) steps 3 54291651 129618 66 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080000130580080080080080080080080080080080000174b800800800800800800800800800800800800800800800800800800800800800800 ⟨-79184078080665610080, 79183588990989499380⟩ ⟨-83136153363561119220, 83135643601106668320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t10 := traceStep (rowOf 3) steps 3 54421269 130539 69 0x80080080080080080000100b800800800800800800800800800800800800800800800800800800800800800001554800800800800800800800800800800001089800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-83136153363561119220, 83135643601106668320⟩ ⟨-87280280534910605940, 87279729798899477700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t11 := traceStep (rowOf 3) steps 3 54551808 129728 65 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000012bf800800800800 ⟨-87280280534910605940, 87279729798899477700⟩ ⟨-91528681449244769100, 91528090659028099860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t12 := traceStep (rowOf 3) steps 3 54681536 130252 66 0x8008008008008008000015208008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000017aa ⟨-91528681449244769100, 91528090659028099860⟩ ⟨-96023700641178568860, 96023071724683146120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t13 := traceStep (rowOf 3) steps 3 54811788 130907 68 0x8008008008008008008008008008008008008008008008008008008008008008008008008000015da8008008008008008008008008008008008008008008008008000017db8008008008008008008008000011a3800800800800800800800800800800800800 ⟨-96023700641178568860, 96023071724683146120⟩ ⟨-100701135673136715360, 100700469018960869940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t14 := traceStep (rowOf 3) steps 3 54942695 129435 68 0x80080080080080080080080080080080080000150d800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001444800800800800800800800800001047800 ⟨-100701135673136715360, 100700469018960869940⟩ ⟨-105473061099782944680, 105472326197238341460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t15 := traceStep (rowOf 3) steps 3 55072130 130909 69 0x8008008008008000010c980080080080080080080080080080080080080080080080080080080080080080080000150d800800800800800800800800800800800800800800800800800800800800800800800001184800800800800800800800800800800800800 ⟨-105473061099782944680, 105472326197238341460⟩ ⟨-110504652823345172700, 110503884525452106360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t16 := traceStep (rowOf 3) steps 3 55203039 130976 70 0x8008008008008008008008008008008008008008008008008000012188008008008008008008000015738008008008008008008008008008008008008008000013638008008008008008008008008008008008008008008008008008008008008008000014ae800800 ⟨-110504652823345172700, 110503884525452106360⟩ ⟨-115674406561972196820, 115673579622402112080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t17 := traceStep (rowOf 3) steps 3 55334015 130169 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001478800800800800800800800800800800800800800800800800800800 ⟨-115674406561972196820, 115673579622402112080⟩ ⟨-121029333863105509380, 121028438155364835480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t18 := traceStep (rowOf 3) steps 3 55464184 130291 70 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000100680080080080080080080080080080080080080000148280080080080080080000120b80080080080080080080080080080080080080000165c800800 ⟨-121029333863105509380, 121028438155364835480⟩ ⟨-126589859495501382120, 126588913790326232700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t19 := traceStep (rowOf 3) steps 3 55594475 130354 67 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001329800800800800800800800800800800800800800800800800800800001207800800800800800800800800800800800800800800800800 ⟨-126589859495501382120, 126588913790326232700⟩ ⟨-132402996121572198960, 132401973933763312380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t20 := traceStep (rowOf 3) steps 3 55724829 129691 70 0x80080080080080000148b80080080080080080080080080080080080080080080080080080080080080080000121180080080080080080080080080080080080080080080080080000155a80080080080080080080080080080080000171480080080080080000178c ⟨-132402996121572198960, 132401973933763312380⟩ ⟨-138371074828883121540, 138369958048546385700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t21 := traceStep (rowOf 3) steps 3 55854520 130283 69 0x8008008008008008008008008000017568008008008008008008008008008008008008008008000016008008008008008008008008008008000012b98008008008008008008008008008008008008008008008000014d8800800800800800800800800800800800 ⟨-138371074828883121540, 138369958048546385700⟩ ⟨-144568839406890778320, 144567635513994786660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t22 := traceStep (rowOf 3) steps 3 55984803 129719 68 0x8008008008008008008008008008008008008008008008008008008008008000011d280080080080080080080080080080080080080080080080080080080080000121f8008008008008008008008008008000016c3800800800800800800800800800800800 ⟨-144568839406890778320, 144567635513994786660⟩ ⟨-150950622094628652660, 150949356217788662100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t23 := traceStep (rowOf 3) steps 3 56114522 130603 73 0x80080080000124d8008008008008008008008008000010bb8008008008008008008008008008008008008008000015ec80080080080000104f8008008008008008008008008008008008008008008008008008008008008008008008000017018008008008000015e1800800800 ⟨-150950622094628652660, 150949356217788662100⟩ ⟨-157588925019544187820, 157587568506484421340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t24 := traceStep (rowOf 3) steps 3 56245125 129077 70 0x8008008008008008008008008008008008000016788008008008008008008008000013758008008008000017638008008008008008008008000010ac800800800800800800800800800800800800800800800800800800001634800800800800800800800800800800 ⟨-157588925019544187820, 157587568506484421340⟩ ⟨-164308245124044240660, 164306789874549244860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t25 := traceStep (rowOf 3) steps 3 56374202 130800 69 0x8008008008008008008008000014658008008008008008008008008008008008008008008008000013028008008008008008008008000017af8008008008008008008008008008008008008008008008000017d6800800800800800800800800800800800800800 ⟨-164308245124044240660, 164306789874549244860⟩ ⟨-171334640534058114120, 171333114957907155120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t26 := traceStep (rowOf 3) steps 3 56505002 129235 69 0x8008008008008008008008008008008008008008008008008008008008008008008000017628008008000016e3800800800800800800800800800800800800800800800800800800800800800800800001123800800800800800800800800800800800800001167 ⟨-171334640534058114120, 171333114957907155120⟩ ⟨-178491678424496474520, 178490030364075736320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t27 := traceStep (rowOf 3) steps 3 56634237 129683 70 0x16d68008008008008008008008008008000017c5800800800800800800800800800800001468800800800800800800800800800800800800800800800800800800001259800800800800800800800800800800800001532800800800800800800800800800800800 ⟨-178491678424496474520, 178490030364075736320⟩ ⟨-185979708297862891440, 185977900469455299240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t28 := traceStep (rowOf 3) steps 3 56763920 129081 72 0x80080080080080080080000134d80080080000127880080080080080080080080080080000134e8008008008008008008008008008000014c18008008008008008008008008008008008008008008008008000015a18008008008008008008008008008000014be800800800 ⟨-185979708297862891440, 185977900469455299240⟩ ⟨-193622572048792276740, 193620626778323023440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t29 := traceStep (rowOf 3) steps 3 56893001 129374 75 0x8000011848008008000010ce800800800800800800800800800800800800800800800800001549800800800800800800800800800800800800800800800800800800800001282800800800001547800800800800800800001093800800800800800800800800800800001160800800800 ⟨-193622572048792276740, 193620626778323023440⟩ ⟨-201440568449241651180, 201438502640259997980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t30 := traceStep (rowOf 3) steps 3 57022375 130660 76 0x80080080000104880080080080080080080080080000108a8008008008008008000013628008008008008008008008008008008008008008008008008008000010d28008008000012ed80080080080080080080080080000139d8008008008008008008008008000012cd800800800800800 ⟨-201440568449241651180, 201438502640259997980⟩ ⟨-209493773510173388040, 209491545447113480040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t31 := traceStep (rowOf 3) steps 3 57153035 130928 71 0x8008008000012a48008008008008008008008008008008000012bb8008008008008008008008008008008008008008000014f58008008008008008008008008008008000015b3800800800800800800800800800800800800800800001764800800800800800800800800 ⟨-209493773510173388040, 209491545447113480040⟩ ⟨-217797700529387315400, 217795312668230720220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t32 := traceStep (rowOf 3) steps 3 57283963 130714 76 0x80080080080000127f8008008008008000015aa80080080080080080080080080080000132c80080080080080000112f8008008008008008008008000017bb8008008008008008008008008008000014378008008008008000012c8800800800800800800800800001354800800800800800 ⟨-217797700529387315400, 217795312668230720220⟩ ⟨-226293544089583672800, 226291031189074393920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t33 := traceStep (rowOf 3) steps 3 57414677 129395 72 0x8008008000013ed80080000146480080080080080080080080080080080080000143980080000126b80080080080080080080080080080080080080080080000176f800800800800800800800800800800800800001309800800800800800800800800800800800800800800 ⟨-226293544089583672800, 226291031189074393920⟩ ⟨-234938351961106394160, 234935624777024409420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t34 := traceStep (rowOf 3) steps 3 57544072 129180 74 0x8000013d380080080080080080080080080080080080080080080080000160e8008008008000013178008000016538008008008000017908008008008008008008008008008008008008008008008000012398008008008008008008008008008008008000013c98008000017b7800 ⟨-234938351961106394160, 234935624777024409420⟩ ⟨-243715659419452046400, 243712702681021526400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t35 := traceStep (rowOf 3) steps 3 57673252 131040 74 0x8008008008008008000010a880080080080080080080080080080080000179f80080080080080080080080000140b8008008008000016a8800800800800800800800800800800800800800800800800800800800800800800001506800800800800001293800800001546800800800 ⟨-243715659419452046400, 243712702681021526400⟩ ⟨-252796489144489543680, 252793375903386818640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t36 := traceStep (rowOf 3) steps 3 57804292 129344 77 0x8008008000012658008008008008008008008000012278008008008008008000012768008008008008008000011d08008008008000017778008008008008008008008008008008008008008000013bc8008008008008008000014118008008008008008000012e480080080080000163d800800 ⟨-252796489144489543680, 252793375903386818640⟩ ⟨-261953229185373286260, 261949886384111610720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t37 := traceStep (rowOf 3) steps 3 57933636 12816 17 0x100100100200500a01402704e800800800001172800800800 ⟨-261953229185373286260, 261949886384111610720⟩ ⟨-262868035282028441160, 262864656114193216440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 3) steps 3 53117580 57946452) :=
  ⟨finishTrace ⟨-49815788771950159560, 49815527482358867880⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add (Trail.add c3t0.down c3t1.down) (Trail.add c3t2.down c3t3.down)) (Trail.add (Trail.add c3t4.down c3t5.down) (Trail.add c3t6.down (Trail.add c3t7.down c3t8.down)))) (Trail.add (Trail.add (Trail.add c3t9.down c3t10.down) (Trail.add c3t11.down (Trail.add c3t12.down c3t13.down))) (Trail.add (Trail.add c3t14.down c3t15.down) (Trail.add c3t16.down (Trail.add c3t17.down c3t18.down))))) (Trail.add (Trail.add (Trail.add (Trail.add c3t19.down c3t20.down) (Trail.add c3t21.down c3t22.down)) (Trail.add (Trail.add c3t23.down c3t24.down) (Trail.add c3t25.down (Trail.add c3t26.down c3t27.down)))) (Trail.add (Trail.add (Trail.add c3t28.down c3t29.down) (Trail.add c3t30.down (Trail.add c3t31.down c3t32.down))) (Trail.add (Trail.add c3t33.down c3t34.down) (Trail.add c3t35.down (Trail.add c3t36.down c3t37.down))))))⟩
end
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to conclude the uniform inequality for all units of the prime modulus 5. -/

namespace Astra.P5
open Goldbach.PrimePilot Astra.Law Astra.Meter Astra.Final

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem all_rows : ∀ c<4, Completed (rowOf (Q5.g.residue c)) steps c 53117580 57946452 := by
  intro c hc
  interval_cases c
  · exact done0.down
  · exact done1.down
  · exact done2.down
  · exact done3.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bound : ∀ a : ℕ, a<5 → a.Coprime 5 → ∀ x : ℕ, 10^11<x → x≤10^12 →
    |Abel.psi 5 a x - (x:ℝ)/↑(Nat.totient 5)|≤4*Real.sqrt x := by
  letI : NeZero plan5.q := ⟨by decide⟩
  exact finish_prime (s:=plan5) (g:=Q5.g) (f:=Q5.fast) (ρ:=Q5.rho) (E:=223)
    (first:=53117580) (limit:=57946452) aligns (by decide) Q5.correct Q5.uniform
    Q5.budget Q5.table_ok (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) steps ready all_rows

end Astra.P5
end
