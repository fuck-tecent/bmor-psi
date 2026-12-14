import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests37P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms17P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows17
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells17P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells17P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells17P3

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P17
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 16 638976 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 16 638976 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 16 638976 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At6 : PLift (load2 6 20 = reload 16 638976 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At7 : PLift (load2 7 20 = reload 16 638976 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At8 : PLift (load2 8 20 = reload 16 638976 raw2 8 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At10 : PLift (load2 10 20 = reload 16 638976 raw2 10 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0 ∧ bill2C7.val≠0 ∧ bill2C8.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 16 638976 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 16 638976 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At6 : PLift (load3 6 20 = reload 16 638976 Half3B0.raw 6 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 16 638976 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P17

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P17
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan17 Q17.g := by
  refine ⟨?_,rfl,Q17.valid,Q17.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 156 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 16 638976 (shard 638976 0 (series plan17 Q17.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=156) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 16 638976 (shard 638976 0 (series plan17 Q17.g 1)) ∧
    fee1 0 = size 16 638976 (shard 638976 0 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 638976 0 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 156 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 16 638976 (shard 638976 1 (series plan17 Q17.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=156) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 16 638976 (shard 638976 1 (series plan17 Q17.g 1)) ∧
    fee1 1 = size 16 638976 (shard 638976 1 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 638976 1 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 156 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 16 638976 (shard 638976 2 (series plan17 Q17.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=156) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 16 638976 (shard 638976 2 (series plan17 Q17.g 1)) ∧
    fee1 2 = size 16 638976 (shard 638976 2 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 638976 2 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 156 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 16 638976 (shard 638976 3 (series plan17 Q17.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=156) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 16 638976 (shard 638976 3 (series plan17 Q17.g 1)) ∧
    fee1 3 = size 16 638976 (shard 638976 3 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 638976 3 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 156 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 16 638976 (shard 638976 4 (series plan17 Q17.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=156) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 16 638976 (shard 638976 4 (series plan17 Q17.g 1)) ∧
    fee1 4 = size 16 638976 (shard 638976 4 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 638976 4 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 156 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 16 638976 (shard 638976 5 (series plan17 Q17.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=156) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 16 638976 (shard 638976 5 (series plan17 Q17.g 1)) ∧
    fee1 5 = size 16 638976 (shard 638976 5 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 638976 5 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 156 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 16 638976 (shard 638976 6 (series plan17 Q17.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=156) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 16 638976 (shard 638976 6 (series plan17 Q17.g 1)) ∧
    fee1 6 = size 16 638976 (shard 638976 6 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 638976 6 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 156 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 16 638976 (shard 638976 7 (series plan17 Q17.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=156) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 16 638976 (shard 638976 7 (series plan17 Q17.g 1)) ∧
    fee1 7 = size 16 638976 (shard 638976 7 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 638976 7 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 156 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 16 638976 (shard 638976 8 (series plan17 Q17.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=156) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 16 638976 (shard 638976 8 (series plan17 Q17.g 1)) ∧
    fee1 8 = size 16 638976 (shard 638976 8 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 638976 8 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 156 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 16 638976 (shard 638976 9 (series plan17 Q17.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=156) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 16 638976 (shard 638976 9 (series plan17 Q17.g 1)) ∧
    fee1 9 = size 16 638976 (shard 638976 9 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 638976 9 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 156 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 16 638976 (shard 638976 10 (series plan17 Q17.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=156) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 16 638976 (shard 638976 10 (series plan17 Q17.g 1)) ∧
    fee1 10 = size 16 638976 (shard 638976 10 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 638976 10 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved10.trans h.1,h.2⟩

theorem onPage11 : source 11 = panel 156 11 plate11 := rfl
theorem atomPage11 : source 11 20 = plate 20 16 638976 (shard 638976 11 (series plan17 Q17.g 1)) :=
  (congrFun onPage11 20).trans (sourceBlock aligns (n:=156) (i:=11) plate11)
theorem rootPage11 : load1 11 20 = plate 20 16 638976 (shard 638976 11 (series plan17 Q17.g 1)) ∧
    fee1 11 = size 16 638976 (shard 638976 11 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root11.val) (x:=source 11 20) (f:=(shard 638976 11 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 11)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 11) key11
    atomPage11 root11.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved11.trans h.1,h.2⟩

theorem onPage12 : source 12 = panel 156 12 plate12 := rfl
theorem atomPage12 : source 12 20 = plate 20 16 638976 (shard 638976 12 (series plan17 Q17.g 1)) :=
  (congrFun onPage12 20).trans (sourceBlock aligns (n:=156) (i:=12) plate12)
theorem rootPage12 : load1 12 20 = plate 20 16 638976 (shard 638976 12 (series plan17 Q17.g 1)) ∧
    fee1 12 = size 16 638976 (shard 638976 12 (series plan17 Q17.g 1)) := by
  have h := inventory_item (z:=root12.val) (x:=source 12 20) (f:=(shard 638976 12 (series plan17 Q17.g 1))) (m:=638976) (h:=16) (fee:=fee1 12)
    (by decide) (by unfold Room; decide) (oneBound aligns 638976 12) key12
    atomPage12 root12.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved12.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 16 638976 15 (series plan17 Q17.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=638976) (i:=13) (by decide)
    exact ⟨(past 13 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=638976) (i:=14) (by decide)
    exact ⟨(past 14 (by decide)).trans h.1,h.2⟩
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P17
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 16 638976 9 (series plan17 Q17.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan17 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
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
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P17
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
end Astra.P17
namespace Astra.P17
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 16 638976 15 8298212 9371298 12 (series plan17 Q17.g 1) (series plan17 Q17.g 1) raw2 := by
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
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 16 638976 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At2 : PLift (load2 2 20 = reload 16 638976 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At5 : PLift (load2 5 20 = reload 16 638976 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At9 : PLift (load2 9 20 = reload 16 638976 raw2 9 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At11 : PLift (load2 11 20 = reload 16 638976 raw2 11 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<12, load2 i 20 = reload 16 638976 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact branchStamp2At2.down
  · exact joined2At3.down
  · exact joined2At4.down
  · exact branchStamp2At5.down
  · exact joined2At6.down
  · exact joined2At7.down
  · exact joined2At8.down
  · exact branchStamp2At9.down
  · exact joined2At10.down
  · exact branchStamp2At11.down
theorem available2 : Inventory 16 638976 12 (series plan17 Q17.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 16 638976 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P17
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 16 638976 9 (series plan17 Q17.g 2) book2 := by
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
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P17.Half3B1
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
end Astra.P17.Half3B1
namespace Astra.P17.Half3B0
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
end Astra.P17.Half3B0
namespace Astra.P17
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 16 638976 12 6545365 7618452 7
    (partField 638976 7 false (series plan17 Q17.g 1)) (series plan17 Q17.g 2) Half3B0.raw := by
  have l : Inventory 16 638976 12 (series plan17 Q17.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 16 638976 12 (series plan17 Q17.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=16) (s:=7) Half3B0.stored7.property)
    · exact onlyPrice (v:=Half3B0.raw 8) (s:=8) (e:=9)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=16) (s:=8) Half3B0.stored8.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg11) Half3B0.stored11.property Half3B0.ok11.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 16 638976 12 6545365 7618452 0
    (partField 638976 7 true (series plan17 Q17.g 1)) (series plan17 Q17.g 2) Half3B1.raw := by
  have l : Inventory 16 638976 12 (series plan17 Q17.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 16 638976 12 (series plan17 Q17.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=16) (s:=7) Half3B1.stored7.property)
    · exact onlyPrice (v:=Half3B1.raw 8) (s:=8) (e:=9)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=16) (s:=8) Half3B1.stored8.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg11) Half3B1.stored11.property Half3B1.ok11.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 16 638976 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 16 638976 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 16 638976 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At4 : PLift (load3 4 20 = reload 16 638976 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<7, load3 i 20 = reload 16 638976 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact branchStamp3At3.down
  · exact branchStamp3At4.down
  · exact joined3At5.down
  · exact joined3At6.down
theorem available3 : Inventory 16 638976 7 (series plan17 Q17.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 16 638976 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P17
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 16 638976 3 (series plan17 Q17.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P17
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R6 : PLift (z5R6.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P17
namespace Astra.P17
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 16 638976 7 3039671 4112760 0 (series plan17 Q17.g 2) (series plan17 Q17.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=16) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=16) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=16) (s:=2) z5R2.property)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
    · exact Or.inl (accepted (r:=route5R6) z5R6.property pass5R6.down)
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P17
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P17
namespace Astra.P17
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 16 638976 4 1286824 2359914 0 (series plan17 Q17.g 3) (series plan17 Q17.g 3) raw6 := by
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
        (balanceID (xs:=book3) (ys:=book3) (h:=16) (s:=0) z6R0.property)
    · exact Or.inl (accepted (r:=route6R1) z6R1.property pass6R1.down)
    · exact Or.inl (accepted (r:=route6R2) z6R2.property pass6R2.down)
    · exact Or.inl (accepted (r:=route6R3) z6R3.property pass6R3.down)
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P17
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
end Astra.P17
namespace Astra.P17
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 16 638976 10 4792518 5865606 1 (series plan17 Q17.g 2) (series plan17 Q17.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=16) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=16) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=16) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=16) (s:=4) z4R4.property)
    · exact onlyPrice (v:=raw4 5) (s:=5) (e:=6)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=16) (s:=5) z4R5.property)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)
    · exact Or.inl (accepted (r:=route4R8) z4R8.property pass4R8.down)
    · exact Or.inl (accepted (r:=route4R9) z4R9.property pass4R9.down)

theorem available4 : Inventory 16 638976 1 (series plan17 Q17.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P17
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P17
namespace Astra.P17
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 16 638976 1 0 607068 0 (series plan17 Q17.g 3) (series plan17 Q17.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P17
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<13, heads 16 638976 20 638976 (load1 i 20)=initialValues i := by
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
theorem response1 : Responds 16 1752846 11803905 12876990 (series plan17 Q17.g 1) (steps 1) := by
  refine initialRows (n:=13) (m:=638976) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan17 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 9*(1752846+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 16 3505692 11803904 12876990 (series plan17 Q17.g 2) (steps 2) := by
  have bits : ∀ s : Fin 15, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=11803904) (e:=12876990) (b:=3505692) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 16 5258538 11803903 12876990 (series plan17 Q17.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 12, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 12, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 16 (partField 638976 7 false (series plan17 Q17.g 1)) (series plan17 Q17.g 2)) (a:=11803903) (e:=12876990) (b:=5258538) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 16 (partField 638976 7 true (series plan17 Q17.g 1)) (series plan17 Q17.g 2)) (a:=11803903) (e:=12876990) (b:=5258538) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 638976 7 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=11803903) (e:=12876990) (b:=5258538) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=11803903) (e:=12876990) (b:=5258538) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 16 7011384 11803902 12876990 (series plan17 Q17.g 4) (steps 4) := by
  have bits : ∀ s : Fin 10, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=11803902) (e:=12876990) (b:=7011384) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 16 8764230 11803901 12876990 (series plan17 Q17.g 5) (steps 5) := by
  have bits : ∀ s : Fin 7, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=11803901) (e:=12876990) (b:=8764230) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 16 10517076 11803900 12876990 (series plan17 Q17.g 6) (steps 6) := by
  have bits : ∀ s : Fin 4, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=11803900) (e:=12876990) (b:=10517076) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 16 12269922 11803899 12876990 (series plan17 Q17.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=11803899) (e:=12876990) (b:=12269922) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 16 (k*1752846) (11803906-k) 12876990 (series plan17 Q17.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P17
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨16,9,216,Q17.budget a,boundary⟩
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P17
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767550405905868100, 2767484528239146660⟩ ⟨-3501212444529284100, 3501124207819281120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501212444529284100, 3501124207819281120⟩ ⟨-4388960191227927840, 4388841952361694660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388960191227927840, 4388841952361694660⟩ ⟨-5456607453568535460, 5456444811970082280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456607453568535460, 5456444811970082280⟩ ⟨-6702245042386059600, 6702018549003934380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702245042386059600, 6702018549003934380⟩ ⟨-8179100362498208640, 8178791310977948640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179100362498208640, 8178791310977948640⟩ ⟨-9884245336182252000, 9883828112011507500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t6 := traceStep (rowOf 1) steps 0 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884245336182252000, 9883828112011507500⟩ ⟨-11617563094075477140, 11617012734360935160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t7 := traceStep (rowOf 1) steps 0 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617563094075477140, 11617012734360935160⟩ ⟨-13508924796534731760, 13508191870078836000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t8 := traceStep (rowOf 1) steps 0 12814468 62522 72 0x100100100300500b01602c0580af15e2bc0012fc8000016c080000132480000133680000178300128b40040040040080000137f4004000013918000017c000179b8000013b38008000017e980000100280000109780080080080080000103980000142000104780000154b ⟨-13508924796534731760, 13508191870078836000⟩ ⟨-14604092765384153220, 14603254739279587920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 11803906 12876990) :=
  ⟨finishTrace ⟨-2767550405905868100, 2767484528239146660⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c0t0.down c0t1.down) (Trail.add c0t2.down c0t3.down)) (Trail.add (Trail.add c0t4.down c0t5.down) (Trail.add c0t6.down (Trail.add c0t7.down c0t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 3) steps 1 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767561949118001980, 2767496091318047880⟩ ⟨-3501254472172836960, 3501164997431760960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 3) steps 1 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501254472172836960, 3501164997431760960⟩ ⟨-4388957867962125780, 4388837860838101860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 3) steps 1 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388957867962125780, 4388837860838101860⟩ ⟨-5456657708753375460, 5456486770283114580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 3) steps 1 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456657708753375460, 5456486770283114580⟩ ⟨-6702311774583348420, 6702087915624908940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 3) steps 1 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702311774583348420, 6702087915624908940⟩ ⟨-8179155672723337260, 8178856647790332000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 3) steps 1 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179155672723337260, 8178856647790332000⟩ ⟨-9884249087143101720, 9883835456667889500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t6 := traceStep (rowOf 3) steps 1 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884249087143101720, 9883835456667889500⟩ ⟨-11617565145193549920, 11617010043860194680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t7 := traceStep (rowOf 3) steps 1 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617565145193549920, 11617010043860194680⟩ ⟨-13508908052313581460, 13508179776002728320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t8 := traceStep (rowOf 3) steps 1 12814468 62522 76 0x100100100300500b01602c0580af15e2bc0012fc4004000016c04004000013244004000013364004000013c23c100128b40040040040080000137f8000013918000017c000179b8000013b38008000017e980000100280000109780080080080080000103980000142000104780000154b ⟨-13508908052313581460, 13508179776002728320⟩ ⟨-14604125135767098120, 14603275341056479560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 3) steps 1 11803906 12876990) :=
  ⟨finishTrace ⟨-2767561949118001980, 2767496091318047880⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c1t0.down c1t1.down) (Trail.add c1t2.down c1t3.down)) (Trail.add (Trail.add c1t4.down c1t5.down) (Trail.add c1t6.down (Trail.add c1t7.down c1t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 9) steps 2 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767591984386181260, 2767526766122413680⟩ ⟨-3501276583061413800, 3501186837658065360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 9) steps 2 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501276583061413800, 3501186837658065360⟩ ⟨-4389015215716839960, 4388894453701310700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 9) steps 2 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4389015215716839960, 4388894453701310700⟩ ⟨-5456614808314417020, 5456450579038526760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 9) steps 2 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456614808314417020, 5456450579038526760⟩ ⟨-6702256581795300120, 6702037660564817340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 9) steps 2 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702256581795300120, 6702037660564817340⟩ ⟨-8179147907571359460, 8178848453777855280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 9) steps 2 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179147907571359460, 8178848453777855280⟩ ⟨-9884228238656066400, 9883808456593197420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t6 := traceStep (rowOf 9) steps 2 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884228238656066400, 9883808456593197420⟩ ⟨-11617472721121083180, 11616913288705713660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t7 := traceStep (rowOf 9) steps 2 12699309 105764 96 0x108480000161f8008008000015d38008000014650010d280000146d00164e80040040000147e0013348008008000016fb4004004004000010ac40040040040040040040040000117140040000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617472721121083180, 11616913288705713660⟩ ⟨-13348731444424838280, 13347999567318542280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t8 := traceStep (rowOf 9) steps 2 12805073 71917 83 0x100100100300500b01602c0580af15e2bc0012fc8000016c040040000132440040000133640040000178300128b80080080000137f8000013918000017c000179b8000013b34004004004000017e980000100280000109780080080080080000103980000142000104740040000154b80080080000107480000143d ⟨-13348731444424838280, 13347999567318542280⟩ ⟨-14604103695296056620, 14603241072032765880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 9) steps 2 11803906 12876990) :=
  ⟨finishTrace ⟨-2767591984386181260, 2767526766122413680⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c2t0.down c2t1.down) (Trail.add c2t2.down c2t3.down)) (Trail.add (Trail.add c2t4.down c2t5.down) (Trail.add c2t6.down (Trail.add c2t7.down c2t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 10) steps 3 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767532753068435800, 2767469869827872160⟩ ⟨-3501216736763349240, 3501122976607977840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 10) steps 3 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501216736763349240, 3501122976607977840⟩ ⟨-4388934479877854340, 4388814710882260260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 10) steps 3 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388934479877854340, 4388814710882260260⟩ ⟨-5456621931312340740, 5456457128417116920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 10) steps 3 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456621931312340740, 5456457128417116920⟩ ⟨-6702255521916046680, 6702031026323599680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 10) steps 3 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702255521916046680, 6702031026323599680⟩ ⟨-8179088887174314060, 8178777691299092220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 10) steps 3 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179088887174314060, 8178777691299092220⟩ ⟨-9884190270705812880, 9883768401086465340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t6 := traceStep (rowOf 10) steps 3 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884190270705812880, 9883768401086465340⟩ ⟨-11617512160523007900, 11616964355624374740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t7 := traceStep (rowOf 10) steps 3 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617512160523007900, 11616964355624374740⟩ ⟨-13508910624684032880, 13508194323399414660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t8 := traceStep (rowOf 10) steps 3 12814468 62522 69 0x100100100300500b01602c0580af15e2bc0012fc8000016c080000132480000133680000178300128b80080080000137f8000013918000017c000179b8000013b38008000017e980000100280000109780080080080080000103980000142000104780000154b ⟨-13508910624684032880, 13508194323399414660⟩ ⟨-14604118633330004940, 14603259606569718000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 10) steps 3 11803906 12876990) :=
  ⟨finishTrace ⟨-2767532753068435800, 2767469869827872160⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c3t0.down c3t1.down) (Trail.add c3t2.down c3t3.down)) (Trail.add (Trail.add c3t4.down c3t5.down) (Trail.add c3t6.down (Trail.add c3t7.down c3t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 13) steps 4 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767538641497396480, 2767476095385739920⟩ ⟨-3501224064254474880, 3501136153334593200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 13) steps 4 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501224064254474880, 3501136153334593200⟩ ⟨-4388985775530079920, 4388860661241750960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 13) steps 4 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388985775530079920, 4388860661241750960⟩ ⟨-5456624016471411420, 5456466931730588760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 13) steps 4 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456624016471411420, 5456466931730588760⟩ ⟨-6702299463904931880, 6702077716696470360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 13) steps 4 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702299463904931880, 6702077716696470360⟩ ⟨-8179194218212167360, 8178893932765733520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 13) steps 4 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179194218212167360, 8178893932765733520⟩ ⟨-9884266416791028360, 9883845926503802820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t6 := traceStep (rowOf 13) steps 4 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884266416791028360, 9883845926503802820⟩ ⟨-11617567183641867000, 11617016407890200160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t7 := traceStep (rowOf 13) steps 4 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617567183641867000, 11617016407890200160⟩ ⟨-13508942809621100100, 13508209361102480220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t8 := traceStep (rowOf 13) steps 4 12814468 62522 78 0x100100100300500b01602c0580af15e2bc0012fc4004000016c040040000132440040000133640040000178300128b80080080000137f8000013918000017c000179b8000013b38004004000017e940040000100280000109780080040040040040040040000103980000142000104780000154b ⟨-13508942809621100100, 13508209361102480220⟩ ⟨-14604126966033909360, 14603276219500141320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 13) steps 4 11803906 12876990) :=
  ⟨finishTrace ⟨-2767538641497396480, 2767476095385739920⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c4t0.down c4t1.down) (Trail.add c4t2.down c4t3.down)) (Trail.add (Trail.add c4t4.down c4t5.down) (Trail.add c4t6.down (Trail.add c4t7.down c4t8.down))))⟩
end
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P17
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 5) steps 5 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767554944337151080, 2767491401743448520⟩ ⟨-3501210464587575600, 3501124247805947700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 5) steps 5 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501210464587575600, 3501124247805947700⟩ ⟨-4388968141399791180, 4388853099591554160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 5) steps 5 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388968141399791180, 4388853099591554160⟩ ⟨-5456633714996139060, 5456475836474485200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 5) steps 5 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456633714996139060, 5456475836474485200⟩ ⟨-6702322107717187980, 6702098673181082640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 5) steps 5 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702322107717187980, 6702098673181082640⟩ ⟨-8179179467453940540, 8178871498618026780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t5 := traceStep (rowOf 5) steps 5 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179179467453940540, 8178871498618026780⟩ ⟨-9884227765649228040, 9883812105839777700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t6 := traceStep (rowOf 5) steps 5 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884227765649228040, 9883812105839777700⟩ ⟨-11617533907615552140, 11616985067983674960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t7 := traceStep (rowOf 5) steps 5 12699309 110039 96 0x40000107440040000143d00108440040000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617533907615552140, 11616985067983674960⟩ ⟨-13421514124134049500, 13420804357885951740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t8 := traceStep (rowOf 5) steps 5 12809348 67636 96 0x500b01602c0580af15e2bc0012fc4004000013603604004000013244004000013364004000013c23c100128b40040040040040040000137f4004000013914004000013e03e00013ce3cd4004000013b34004004004000013f53f440040000100240040000109740040040040040040040040040040000103940040000142000104740040000154b400400400400400 ⟨-13421514124134049500, 13420804357885951740⟩ ⟨-14604043883436975660, 14603200406493625500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t9 := traceStep (rowOf 5) steps 5 12876984 6 4 0x1001001003 ⟨-14604043883436975660, 14603200406493625500⟩ ⟨-14604157399350347220, 14603299962727058520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 5) steps 5 11803906 12876990) :=
  ⟨finishTrace ⟨-2767554944337151080, 2767491401743448520⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c5t0.down c5t1.down) (Trail.add c5t2.down (Trail.add c5t3.down c5t4.down))) (Trail.add (Trail.add c5t5.down c5t6.down) (Trail.add c5t7.down (Trail.add c5t8.down c5t9.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 15) steps 6 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767553414156167560, 2767489831891901340⟩ ⟨-3501237104898784020, 3501149058652082460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 15) steps 6 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501237104898784020, 3501149058652082460⟩ ⟨-4388969276778739800, 4388848322183235120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 15) steps 6 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388969276778739800, 4388848322183235120⟩ ⟨-5456613545951361780, 5456458043805691440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 15) steps 6 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456613545951361780, 5456458043805691440⟩ ⟨-6702259771142642700, 6702039204018609780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 15) steps 6 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702259771142642700, 6702039204018609780⟩ ⟨-8179137971027005080, 8178834489861926940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t5 := traceStep (rowOf 15) steps 6 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179137971027005080, 8178834489861926940⟩ ⟨-9884191782179122380, 9883772819291263620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t6 := traceStep (rowOf 15) steps 6 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884191782179122380, 9883772819291263620⟩ ⟨-11617528427680839720, 11616974697062922180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t7 := traceStep (rowOf 15) steps 6 12699309 114135 96 0x40080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617528427680839720, 11616974697062922180⟩ ⟨-13491283928112311580, 13490541142648752420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t8 := traceStep (rowOf 15) steps 6 12813444 63546 90 0x100100100300500b01602c0580af15e2bc0012fc4004000013603604004000013244004000013364004000013c23c100128b40040040040040040000137f4004000013914004000013e03e00013ce3cd4004000013b34004008000013f53f440040000100280000109780040040040040080080000103980000142000104740040000154b400 ⟨-13491283928112311580, 13490541142648752420⟩ ⟨-14604031552766631780, 14603177088034495380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 15) steps 6 11803906 12876990) :=
  ⟨finishTrace ⟨-2767553414156167560, 2767489831891901340⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c6t0.down c6t1.down) (Trail.add c6t2.down c6t3.down)) (Trail.add (Trail.add c6t4.down c6t5.down) (Trail.add c6t6.down (Trail.add c6t7.down c6t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 11) steps 7 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767573012449322140, 2767506173035795380⟩ ⟨-3501233534709656340, 3501149152396353780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 11) steps 7 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501233534709656340, 3501149152396353780⟩ ⟨-4388973605412319980, 4388854059385888260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 11) steps 7 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388973605412319980, 4388854059385888260⟩ ⟨-5456586463637520120, 5456421896359780080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 11) steps 7 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456586463637520120, 5456421896359780080⟩ ⟨-6702271151968900620, 6702049363296171780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 11) steps 7 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702271151968900620, 6702049363296171780⟩ ⟨-8179108539077758380, 8178800711506073880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t5 := traceStep (rowOf 11) steps 7 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179108539077758380, 8178800711506073880⟩ ⟨-9884193177722793300, 9883775673497157180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t6 := traceStep (rowOf 11) steps 7 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884193177722793300, 9883775673497157180⟩ ⟨-11617525257404793300, 11616976583146845540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t7 := traceStep (rowOf 11) steps 7 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617525257404793300, 11616976583146845540⟩ ⟨-13508903580180539580, 13508179119604610700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t8 := traceStep (rowOf 11) steps 7 12814468 62522 80 0x100100100300500b01602c0580af15e2bc0012fc4004000013603604004000013244004000013364004000013c23c100128b40040040040040040000137f4004000013914004000017c000179b8000013b38008000017e980000100280000109780080080080080000103980000142000104780000154b ⟨-13508903580180539580, 13508179119604610700⟩ ⟨-14604179543575715520, 14603334389212374960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 11) steps 7 11803906 12876990) :=
  ⟨finishTrace ⟨-2767573012449322140, 2767506173035795380⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c7t0.down c7t1.down) (Trail.add c7t2.down c7t3.down)) (Trail.add (Trail.add c7t4.down c7t5.down) (Trail.add c7t6.down (Trail.add c7t7.down c7t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 16) steps 8 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767560185323716300, 2767494872827865880⟩ ⟨-3501239089349958600, 3501145825390306380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 16) steps 8 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501239089349958600, 3501145825390306380⟩ ⟨-4388953945321482600, 4388840337388774680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 16) steps 8 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388953945321482600, 4388840337388774680⟩ ⟨-5456639012278274940, 5456475648536727780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 16) steps 8 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456639012278274940, 5456475648536727780⟩ ⟨-6702277555573454820, 6702050099420231220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 16) steps 8 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702277555573454820, 6702050099420231220⟩ ⟨-8179172518805875860, 8178866684011551780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t5 := traceStep (rowOf 16) steps 8 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179172518805875860, 8178866684011551780⟩ ⟨-9884282509928695680, 9883863520608971040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t6 := traceStep (rowOf 16) steps 8 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884282509928695680, 9883863520608971040⟩ ⟨-11617625497183271580, 11617086012873848640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t7 := traceStep (rowOf 16) steps 8 12699309 86898 96 0x146d00164e40040040040000147e00133440040040040040040000137e37d4004004004000010ac40040040040040040040040000117140040000130840040040040000119740040000133e33e40040000137e4004004004000011d34004000016d640040000137b37a40040000142440040080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617625497183271580, 11617086012873848640⟩ ⟨-13029515202007561740, 13028824413095129940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t8 := traceStep (rowOf 16) steps 8 12786207 74492 96 0x80040040040040000137f4004000013914004000013e03e00013ce3cd4004000013b34004004004000013f53f440040000100240040000109740040040040040040040040040040000103940040000142000104740040000154b40040040040040040000107440040000143d00108440040000161f4004004004004004000015d34004004004000014650010d2400400 ⟨-13029515202007561740, 13028824413095129940⟩ ⟨-14314228083342109020, 14313404880380973360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t9 := traceStep (rowOf 16) steps 8 12860699 16291 31 0x100100100300500b01602c0580af15e2bc0012fc4004000016c040040000132440040000133680000178300128b ⟨-14314228083342109020, 14313404880380973360⟩ ⟨-14604130478781222960, 14603269629476462760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 16) steps 8 11803906 12876990) :=
  ⟨finishTrace ⟨-2767560185323716300, 2767494872827865880⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c8t0.down c8t1.down) (Trail.add c8t2.down (Trail.add c8t3.down c8t4.down))) (Trail.add (Trail.add c8t5.down c8t6.down) (Trail.add c8t7.down (Trail.add c8t8.down c8t9.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 14) steps 9 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767552110783714660, 2767487279185530300⟩ ⟨-3501220293794733300, 3501131195008230420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 14) steps 9 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501220293794733300, 3501131195008230420⟩ ⟨-4388960091611992260, 4388844061785871380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 14) steps 9 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388960091611992260, 4388844061785871380⟩ ⟨-5456610795850601520, 5456447503807603380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 14) steps 9 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456610795850601520, 5456447503807603380⟩ ⟨-6702273543461371680, 6702040947778606080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 14) steps 9 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702273543461371680, 6702040947778606080⟩ ⟨-8179151994511942920, 8178855108793936560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 14) steps 9 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179151994511942920, 8178855108793936560⟩ ⟨-9884234159580842460, 9883815492627413400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t6 := traceStep (rowOf 14) steps 9 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884234159580842460, 9883815492627413400⟩ ⟨-11617510257516006060, 11616939741700247640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t7 := traceStep (rowOf 14) steps 9 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617510257516006060, 11616939741700247640⟩ ⟨-13508854996117152000, 13508143172786843280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t8 := traceStep (rowOf 14) steps 9 12814468 62522 95 0x100100100300500b01602c0580af15e2bc0012fc2002004000013603604004000013244004000013362002004000013c23c100128b40040040040040040000137f4004000013914004000013e03e00013ce3cd4004000013b34004004004000013f53f440040000100240040000109740040040040080040040040040000103940040000142000104780000154b ⟨-13508854996117152000, 13508143172786843280⟩ ⟨-14604005496493097160, 14603151780795079320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 14) steps 9 11803906 12876990) :=
  ⟨finishTrace ⟨-2767552110783714660, 2767487279185530300⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c9t0.down c9t1.down) (Trail.add c9t2.down c9t3.down)) (Trail.add (Trail.add c9t4.down c9t5.down) (Trail.add c9t6.down (Trail.add c9t7.down c9t8.down))))⟩
end
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P17
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t0 := traceStep (rowOf 8) steps 10 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767544478997080300, 2767478184915119760⟩ ⟨-3501208931568247200, 3501122193512393940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t1 := traceStep (rowOf 8) steps 10 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501208931568247200, 3501122193512393940⟩ ⟨-4388948852656515000, 4388829443402733000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t2 := traceStep (rowOf 8) steps 10 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388948852656515000, 4388829443402733000⟩ ⟨-5456621520917261940, 5456459785815379320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t3 := traceStep (rowOf 8) steps 10 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456621520917261940, 5456459785815379320⟩ ⟨-6702258188428467000, 6702031420719470640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t4 := traceStep (rowOf 8) steps 10 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702258188428467000, 6702031420719470640⟩ ⟨-8179133187279880140, 8178828895390143060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t5 := traceStep (rowOf 8) steps 10 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179133187279880140, 8178828895390143060⟩ ⟨-9884236003999951860, 9883815027541333620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t6 := traceStep (rowOf 8) steps 10 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884236003999951860, 9883815027541333620⟩ ⟨-11617598362005706980, 11617052839938747600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t7 := traceStep (rowOf 8) steps 10 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617598362005706980, 11617052839938747600⟩ ⟨-13508930529444532140, 13508195261868833820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t8 := traceStep (rowOf 8) steps 10 12814468 62522 84 0x100100100300500b01602c0580af15e2bc0012fc4004000016c04004000013244004000013364004000013c23c100128b40040040040040040000137f4004000013918000017c000179b4004000013b34004004004000013f53f480000100280000109780080080080040040000103940040000142000104780000154b ⟨-13508930529444532140, 13508195261868833820⟩ ⟨-14604137721444105240, 14603284465426974660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done10 : PLift (Completed (rowOf 8) steps 10 11803906 12876990) :=
  ⟨finishTrace ⟨-2767544478997080300, 2767478184915119760⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c10t0.down c10t1.down) (Trail.add c10t2.down c10t3.down)) (Trail.add (Trail.add c10t4.down c10t5.down) (Trail.add c10t6.down (Trail.add c10t7.down c10t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t0 := traceStep (rowOf 7) steps 11 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767552257007852020, 2767488238480622160⟩ ⟨-3501238475224692720, 3501150674578201680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t1 := traceStep (rowOf 7) steps 11 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501238475224692720, 3501150674578201680⟩ ⟨-4388966627700801720, 4388849052569626680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t2 := traceStep (rowOf 7) steps 11 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388966627700801720, 4388849052569626680⟩ ⟨-5456650204620755700, 5456489340201805080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t3 := traceStep (rowOf 7) steps 11 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456650204620755700, 5456489340201805080⟩ ⟨-6702317715000364380, 6702099740962912860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t4 := traceStep (rowOf 7) steps 11 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702317715000364380, 6702099740962912860⟩ ⟨-8179211349053536260, 8178908746562738940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t5 := traceStep (rowOf 7) steps 11 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179211349053536260, 8178908746562738940⟩ ⟨-9884253101379990900, 9883832938857903480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t6 := traceStep (rowOf 7) steps 11 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884253101379990900, 9883832938857903480⟩ ⟨-11617590037895381820, 11617040984916231060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t7 := traceStep (rowOf 7) steps 11 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617590037895381820, 11617040984916231060⟩ ⟨-13508883987927612480, 13508140857180912180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t8 := traceStep (rowOf 7) steps 11 12814468 62522 77 0x100100100300500b01602c0580af15e2bc0012fc4004000016c040040000132440040000133640040000178300128b40040040040040040000137f4004000013918000017c000179b8000013b38008000017e980000100280000109780080080080080000103980000142000104780000154b ⟨-13508883987927612480, 13508140857180912180⟩ ⟨-14604136959865233060, 14603286245664071340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done11 : PLift (Completed (rowOf 7) steps 11 11803906 12876990) :=
  ⟨finishTrace ⟨-2767552257007852020, 2767488238480622160⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c11t0.down c11t1.down) (Trail.add c11t2.down c11t3.down)) (Trail.add (Trail.add c11t4.down c11t5.down) (Trail.add c11t6.down (Trail.add c11t7.down c11t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t0 := traceStep (rowOf 4) steps 12 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767564673178921840, 2767497471840495240⟩ ⟨-3501222194829649080, 3501131727682602720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t1 := traceStep (rowOf 4) steps 12 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501222194829649080, 3501131727682602720⟩ ⟨-4388960590347941580, 4388840122152547320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t2 := traceStep (rowOf 4) steps 12 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388960590347941580, 4388840122152547320⟩ ⟨-5456640434352719220, 5456474243552346000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t3 := traceStep (rowOf 4) steps 12 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456640434352719220, 5456474243552346000⟩ ⟨-6702276970022758320, 6702053002370816160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t4 := traceStep (rowOf 4) steps 12 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702276970022758320, 6702053002370816160⟩ ⟨-8179144814655819060, 8178842688145300920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t5 := traceStep (rowOf 4) steps 12 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179144814655819060, 8178842688145300920⟩ ⟨-9884218662975163500, 9883797443434524540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t6 := traceStep (rowOf 4) steps 12 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884218662975163500, 9883797443434524540⟩ ⟨-11617490036240773440, 11616923942093984640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t7 := traceStep (rowOf 4) steps 12 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617490036240773440, 11616923942093984640⟩ ⟨-13508892417358047360, 13508128963765465680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t8 := traceStep (rowOf 4) steps 12 12814468 62522 77 0x100100100300500b01602c0580af15e2bc0012fc4004000016c04004000013244004000013364004000013c23c100128b40040040040040040000137f8000013918000017c000179b8000013b38008000017e980000100280000109780080080080080000103980000142000104780000154b ⟨-13508892417358047360, 13508128963765465680⟩ ⟨-14604059751002964060, 14603203855637693100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done12 : PLift (Completed (rowOf 4) steps 12 11803906 12876990) :=
  ⟨finishTrace ⟨-2767564673178921840, 2767497471840495240⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c12t0.down c12t1.down) (Trail.add c12t2.down c12t3.down)) (Trail.add (Trail.add c12t4.down c12t5.down) (Trail.add c12t6.down (Trail.add c12t7.down c12t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t0 := traceStep (rowOf 12) steps 13 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767547157212292420, 2767483827793867980⟩ ⟨-3501222075020186580, 3501134379599853780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t1 := traceStep (rowOf 12) steps 13 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501222075020186580, 3501134379599853780⟩ ⟨-4388956895934623880, 4388837973087872220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t2 := traceStep (rowOf 12) steps 13 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388956895934623880, 4388837973087872220⟩ ⟨-5456604107427838680, 5456438992081420980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t3 := traceStep (rowOf 12) steps 13 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456604107427838680, 5456438992081420980⟩ ⟨-6702289245607007220, 6702063590670783300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t4 := traceStep (rowOf 12) steps 13 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702289245607007220, 6702063590670783300⟩ ⟨-8179127032072350060, 8178828859686536520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t5 := traceStep (rowOf 12) steps 13 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179127032072350060, 8178828859686536520⟩ ⟨-9884232014064969960, 9883816248541546920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t6 := traceStep (rowOf 12) steps 13 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884232014064969960, 9883816248541546920⟩ ⟨-11617503672940808580, 11616950955695099280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t7 := traceStep (rowOf 12) steps 13 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617503672940808580, 11616950955695099280⟩ ⟨-13508906581787418060, 13508178176293599120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t8 := traceStep (rowOf 12) steps 13 12814468 62522 71 0x100100100300500b01602c0580af15e2bc0012fc4004000016c040040000132480000133680000178300128b80080080000137f8000013918000017c000179b8000013b38008000017e980000100280000109780080080080080000103980000142000104780000154b ⟨-13508906581787418060, 13508178176293599120⟩ ⟨-14604076762746782640, 14603231673286059720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done13 : PLift (Completed (rowOf 12) steps 13 11803906 12876990) :=
  ⟨finishTrace ⟨-2767547157212292420, 2767483827793867980⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c13t0.down c13t1.down) (Trail.add c13t2.down c13t3.down)) (Trail.add (Trail.add c13t4.down c13t5.down) (Trail.add c13t6.down (Trail.add c13t7.down c13t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t0 := traceStep (rowOf 2) steps 14 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767546823863643640, 2767484897451287580⟩ ⟨-3501243543393827280, 3501158384197805100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t1 := traceStep (rowOf 2) steps 14 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501243543393827280, 3501158384197805100⟩ ⟨-4388972566475895720, 4388850735374858760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t2 := traceStep (rowOf 2) steps 14 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388972566475895720, 4388850735374858760⟩ ⟨-5456614647318209760, 5456452843040860080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t3 := traceStep (rowOf 2) steps 14 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456614647318209760, 5456452843040860080⟩ ⟨-6702302265917227200, 6702077723780635560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t4 := traceStep (rowOf 2) steps 14 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702302265917227200, 6702077723780635560⟩ ⟨-8179170440148015000, 8178859683629280660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t5 := traceStep (rowOf 2) steps 14 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179170440148015000, 8178859683629280660⟩ ⟨-9884276438436882720, 9883852280449099680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t6 := traceStep (rowOf 2) steps 14 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884276438436882720, 9883852280449099680⟩ ⟨-11617606629005631660, 11617057559981118000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t7 := traceStep (rowOf 2) steps 14 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617606629005631660, 11617057559981118000⟩ ⟨-13508893138882194060, 13508151170486519820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t8 := traceStep (rowOf 2) steps 14 12814468 62522 71 0x100100100300500b01602c0580af15e2bc0012fc8000016c080000132440040000133640040000178300128b80080080000137f8000013918000017c000179b8000013b38008000017e980000100280000109780080080080080000103980000142000104780000154b ⟨-13508893138882194060, 13508151170486519820⟩ ⟨-14604097724067226620, 14603248967678282100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done14 : PLift (Completed (rowOf 2) steps 14 11803906 12876990) :=
  ⟨finishTrace ⟨-2767546823863643640, 2767484897451287580⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c14t0.down c14t1.down) (Trail.add c14t2.down c14t3.down)) (Trail.add (Trail.add c14t4.down c14t5.down) (Trail.add c14t6.down (Trail.add c14t7.down c14t8.down))))⟩
end
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P17
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t0 := traceStep (rowOf 6) steps 15 11803906 129939 86 0x80080000107380080080080080080080000149f80080080080080080080080080080080080080080080080080080080080080080080080080080000119b8008008008008008008008000011b680080080080000155a8008008008008008008008000013b280080080080000121d800400200100080040020010008004002001001 ⟨-2767540645198074480, 2767472819213752860⟩ ⟨-3501250565559067440, 3501163155865759020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t1 := traceStep (rowOf 6) steps 15 11933845 129601 76 0x8008000010418008008008008008008008000014218008008008008000014458008008008008008008008000016ef800800800800800800800800001045800800800001677800800800800800800800800800800800800800800800001261800800800001186800800800800800800800800 ⟨-3501250565559067440, 3501163155865759020⟩ ⟨-4388943166647439260, 4388821553418784440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t2 := traceStep (rowOf 6) steps 15 12063446 130690 79 0x8008000017f780000105c8008008008000014b18008008008008008008008008008008008000012978008008008008008008008008008008008008000012628008000015578008008008000012f68008000011e480080080080080080080080080080080080000143a800800001610800800800800800 ⟨-4388943166647439260, 4388821553418784440⟩ ⟨-5456607573826014060, 5456441280528792540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t3 := traceStep (rowOf 6) steps 15 12194136 129191 80 0x8008008008008008008008008000017378008008008008008008000014e88000012198008008000017dc80080080080000157b80000111080080080080080000120280080080080080000130080080080080080000120280080080080080080080080080000172b800001648800800800800800001785800 ⟨-5456607573826014060, 5456441280528792540⟩ ⟨-6702295441641471000, 6702076416935921700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t4 := traceStep (rowOf 6) steps 15 12323327 129852 88 0x80000123f80080000150e80080080080000144b80080080000131c80080000150c80080080000158580080080000101e8008008008008000016ad8008008000014be80080000127680000153a8008008008008008000010b38008008008000016ac80080080080080080080080080000171d8008000013aa8000017908008000014f7800 ⟨-6702295441641471000, 6702076416935921700⟩ ⟨-8179158978273711540, 8178850371355017900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t5 := traceStep (rowOf 6) steps 15 12453179 129932 93 0x8008008008000016f900126a80080080080080000159580080000168880000156b8008008000016e480000162680080080000162f8008008008008000017a88000017e00017dc80000102680080080080000107c80080080000108280080000110d80080080000106c8000012bc8008008008008000010aa8000013f88008008008008000013f5800800800 ⟨-8179158978273711540, 8178850371355017900⟩ ⟨-9884229217939851600, 9883810751833538100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t6 := traceStep (rowOf 6) steps 15 12583111 116198 96 0x100f8008000012c88000010c08008008008000015830010a68008000010cd8008000013498000015ab00149e8008008000012f38008008008000015e40013d68000011e780080000121480080000161100125280080000128380080000174680080080000130780080000166200134b8008000013818008000010fa800800800800001413800800001598800800800 ⟨-9884229217939851600, 9883810751833538100⟩ ⟨-11617565902032153840, 11617002330730371120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t7 := traceStep (rowOf 6) steps 15 12699309 115159 96 0x80080080000107480000143d00108480000161f8008008000015d38008000014650010d280000146d00164e80080000147e0013348008008000016fb8008000010ac80080080080000117180000130880080000119780000167c80000137e8008000011d38000016d68000016f580000142480080000117e8008008000014a8800800001227800800800001532800800 ⟨-11617565902032153840, 11617002330730371120⟩ ⟨-13508907548275905780, 13508174406504757980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t8 := traceStep (rowOf 6) steps 15 12814468 62522 75 0x100100100300500b01602c0580af15e2bc0012fc4004000016c040040000132440040000133640040000178300128b40040080080000137f8000013914004000017c000179b8000013b38008000017e980000100280000109780080080080080000103980000142000104780000154b ⟨-13508907548275905780, 13508174406504757980⟩ ⟨-14604134443514137620, 14603276758112167440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done15 : PLift (Completed (rowOf 6) steps 15 11803906 12876990) :=
  ⟨finishTrace ⟨-2767540645198074480, 2767472819213752860⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c15t0.down c15t1.down) (Trail.add c15t2.down c15t3.down)) (Trail.add (Trail.add c15t4.down c15t5.down) (Trail.add c15t6.down (Trail.add c15t7.down c15t8.down))))⟩
end
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to conclude the uniform inequality for all units of the prime modulus 17. -/

namespace Astra.P17
open Goldbach.PrimePilot Astra.Law Astra.Meter Astra.Final

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem all_rows : ∀ c<16, Completed (rowOf (Q17.g.residue c)) steps c 11803906 12876990 := by
  intro c hc
  interval_cases c
  · exact done0.down
  · exact done1.down
  · exact done2.down
  · exact done3.down
  · exact done4.down
  · exact done5.down
  · exact done6.down
  · exact done7.down
  · exact done8.down
  · exact done9.down
  · exact done10.down
  · exact done11.down
  · exact done12.down
  · exact done13.down
  · exact done14.down
  · exact done15.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bound : ∀ a : ℕ, a<17 → a.Coprime 17 → ∀ x : ℕ, 10^11<x → x≤10^12 →
    |Abel.psi 17 a x - (x:ℝ)/↑(Nat.totient 17)|≤4*Real.sqrt x := by
  letI : NeZero plan17.q := ⟨by decide⟩
  exact finish_prime (s:=plan17) (g:=Q17.g) (f:=Q17.fast) (ρ:=Q17.rho) (E:=216)
    (first:=11803906) (limit:=12876990) aligns (by decide) Q17.correct Q17.uniform
    Q17.budget Q17.table_ok (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) steps ready all_rows

end Astra.P17
end
