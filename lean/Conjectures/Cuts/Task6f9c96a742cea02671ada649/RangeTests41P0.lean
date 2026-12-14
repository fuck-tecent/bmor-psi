import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms3P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms41P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows41
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P3

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P41
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 40 249856 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 40 249856 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 40 249856 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 40 249856 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At8 : PLift (load2 8 20 = reload 40 249856 raw2 8 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 40 249856 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At3 : PLift (load3 3 20 = reload 40 249856 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 40 249856 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 40 249856 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P41

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P41
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan41 Q41.g := by
  refine ⟨?_,rfl,Q41.valid,Q41.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 61 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 40 249856 (shard 249856 0 (series plan41 Q41.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=61) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 40 249856 (shard 249856 0 (series plan41 Q41.g 1)) ∧
    fee1 0 = size 40 249856 (shard 249856 0 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 249856 0 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 61 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 40 249856 (shard 249856 1 (series plan41 Q41.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=61) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 40 249856 (shard 249856 1 (series plan41 Q41.g 1)) ∧
    fee1 1 = size 40 249856 (shard 249856 1 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 249856 1 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 61 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 40 249856 (shard 249856 2 (series plan41 Q41.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=61) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 40 249856 (shard 249856 2 (series plan41 Q41.g 1)) ∧
    fee1 2 = size 40 249856 (shard 249856 2 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 249856 2 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 61 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 40 249856 (shard 249856 3 (series plan41 Q41.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=61) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 40 249856 (shard 249856 3 (series plan41 Q41.g 1)) ∧
    fee1 3 = size 40 249856 (shard 249856 3 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 249856 3 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 61 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 40 249856 (shard 249856 4 (series plan41 Q41.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=61) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 40 249856 (shard 249856 4 (series plan41 Q41.g 1)) ∧
    fee1 4 = size 40 249856 (shard 249856 4 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 249856 4 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 61 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 40 249856 (shard 249856 5 (series plan41 Q41.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=61) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 40 249856 (shard 249856 5 (series plan41 Q41.g 1)) ∧
    fee1 5 = size 40 249856 (shard 249856 5 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 249856 5 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 61 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 40 249856 (shard 249856 6 (series plan41 Q41.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=61) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 40 249856 (shard 249856 6 (series plan41 Q41.g 1)) ∧
    fee1 6 = size 40 249856 (shard 249856 6 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 249856 6 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 61 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 40 249856 (shard 249856 7 (series plan41 Q41.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=61) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 40 249856 (shard 249856 7 (series plan41 Q41.g 1)) ∧
    fee1 7 = size 40 249856 (shard 249856 7 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 249856 7 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 61 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 40 249856 (shard 249856 8 (series plan41 Q41.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=61) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 40 249856 (shard 249856 8 (series plan41 Q41.g 1)) ∧
    fee1 8 = size 40 249856 (shard 249856 8 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 249856 8 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 61 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 40 249856 (shard 249856 9 (series plan41 Q41.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=61) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 40 249856 (shard 249856 9 (series plan41 Q41.g 1)) ∧
    fee1 9 = size 40 249856 (shard 249856 9 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 249856 9 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 61 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 40 249856 (shard 249856 10 (series plan41 Q41.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=61) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 40 249856 (shard 249856 10 (series plan41 Q41.g 1)) ∧
    fee1 10 = size 40 249856 (shard 249856 10 (series plan41 Q41.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 249856 10 (series plan41 Q41.g 1))) (m:=249856) (h:=40) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 249856 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved10.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 40 249856 13 (series plan41 Q41.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=249856) (i:=11) (by decide)
    exact ⟨(past 11 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=249856) (i:=12) (by decide)
    exact ⟨(past 12 (by decide)).trans h.1,h.2⟩
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P41
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 40 249856 7 (series plan41 Q41.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan41 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
  · intro i lt
    interval_cases i
    · exact price0.down
    · exact price1.down
    · exact price2.down
    · exact price3.down
    · exact price4.down
    · exact price5.down
    · exact price6.down
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P41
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
end Astra.P41
namespace Astra.P41
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 40 249856 13 2766069 3123766 11 (series plan41 Q41.g 1) (series plan41 Q41.g 1) raw2 := by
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 40 249856 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At2 : PLift (load2 2 20 = reload 40 249856 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At6 : PLift (load2 6 20 = reload 40 249856 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At7 : PLift (load2 7 20 = reload 40 249856 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At9 : PLift (load2 9 20 = reload 40 249856 raw2 9 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At10 : PLift (load2 10 20 = reload 40 249856 raw2 10 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<11, load2 i 20 = reload 40 249856 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact branchStamp2At2.down
  · exact joined2At3.down
  · exact joined2At4.down
  · exact joined2At5.down
  · exact branchStamp2At6.down
  · exact branchStamp2At7.down
  · exact joined2At8.down
  · exact branchStamp2At9.down
  · exact branchStamp2At10.down
theorem available2 : Inventory 40 249856 11 (series plan41 Q41.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 40 249856 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P41
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 40 249856 7 (series plan41 Q41.g 2) book2 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=0) (by decide) bill2C0.property ok2.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=1) (by decide) bill2C1.property ok2.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=2) (by decide) bill2C2.property ok2.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=3) (by decide) bill2C3.property ok2.down.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=4) (by decide) bill2C4.property ok2.down.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=5) (by decide) bill2C5.property ok2.down.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=6) (by decide) bill2C6.property ok2.down.2.2.2.2.2.2
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P41.Half3B1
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
end Astra.P41.Half3B1
namespace Astra.P41.Half3B0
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
end Astra.P41.Half3B0
namespace Astra.P41
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 40 249856 11 2181786 2539484 6
    (partField 249856 7 false (series plan41 Q41.g 1)) (series plan41 Q41.g 2) Half3B0.raw := by
  have l : Inventory 40 249856 11 (series plan41 Q41.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 40 249856 11 (series plan41 Q41.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
    · exact onlyPrice (v:=Half3B0.raw 6) (s:=6) (e:=7)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=40) (s:=6) z3R6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg7) Half3B0.stored7.property Half3B0.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg8) Half3B0.stored8.property Half3B0.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 40 249856 11 2181786 2539484 0
    (partField 249856 7 true (series plan41 Q41.g 1)) (series plan41 Q41.g 2) Half3B1.raw := by
  have l : Inventory 40 249856 11 (series plan41 Q41.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 40 249856 11 (series plan41 Q41.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
    · exact onlyPrice (v:=Half3B1.raw 6) (s:=6) (e:=7)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=40) (s:=6) Half3B1.stored6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg7) Half3B1.stored7.property Half3B1.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg8) Half3B1.stored8.property Half3B1.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 40 249856 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 40 249856 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At4 : PLift (load3 4 20 = reload 40 249856 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<6, load3 i 20 = reload 40 249856 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact joined3At3.down
  · exact branchStamp3At4.down
  · exact joined3At5.down
theorem available3 : Inventory 40 249856 6 (series plan41 Q41.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 40 249856 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P41
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 40 249856 3 (series plan41 Q41.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P41
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P41
namespace Astra.P41
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 40 249856 6 1013220 1370920 0 (series plan41 Q41.g 2) (series plan41 Q41.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=40) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=40) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=40) (s:=2) z5R2.property)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P41
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P41
namespace Astra.P41
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 40 249856 4 428937 786638 0 (series plan41 Q41.g 3) (series plan41 Q41.g 3) raw6 := by
  refine stage (same:=true) (x:=load3) (y:=load3) (a:=fee3) (b:=fee3)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (inventoryShort available3 (by decide))
    (inventoryShort available3 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route6R0) z6R0.property pass6R0.down
    · exact accepted (r:=route6R1) z6R1.property pass6R1.down
    · exact accepted (r:=route6R2) z6R2.property pass6R2.down
    · exact accepted (r:=route6R3) z6R3.property pass6R3.down
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P41
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P41
namespace Astra.P41
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 40 249856 8 1597503 1955202 1 (series plan41 Q41.g 2) (series plan41 Q41.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=40) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=40) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=40) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=40) (s:=4) z4R4.property)
    · exact Or.inl (accepted (r:=route4R5) z4R5.property pass4R5.down)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)

theorem available4 : Inventory 40 249856 1 (series plan41 Q41.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P41
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P41
namespace Astra.P41
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 40 249856 1 0 202356 0 (series plan41 Q41.g 3) (series plan41 Q41.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P41
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<11, heads 40 249856 20 249856 (load1 i 20)=initialValues i := by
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response1 : Responds 40 584282 3934634 4292330 (series plan41 Q41.g 1) (steps 1) := by
  refine initialRows (n:=11) (m:=249856) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan41 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 27*(584282+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 40 1168564 3934633 4292330 (series plan41 Q41.g 2) (steps 2) := by
  have bits : ∀ s : Fin 13, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=3934633) (e:=4292330) (b:=1168564) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 40 1752846 3934632 4292330 (series plan41 Q41.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 11, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 11, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 40 (partField 249856 7 false (series plan41 Q41.g 1)) (series plan41 Q41.g 2)) (a:=3934632) (e:=4292330) (b:=1752846) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 40 (partField 249856 7 true (series plan41 Q41.g 1)) (series plan41 Q41.g 2)) (a:=3934632) (e:=4292330) (b:=1752846) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 249856 7 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=3934632) (e:=4292330) (b:=1752846) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=3934632) (e:=4292330) (b:=1752846) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 40 2337128 3934631 4292330 (series plan41 Q41.g 4) (steps 4) := by
  have bits : ∀ s : Fin 8, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=3934631) (e:=4292330) (b:=2337128) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 40 2921410 3934630 4292330 (series plan41 Q41.g 5) (steps 5) := by
  have bits : ∀ s : Fin 6, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=3934630) (e:=4292330) (b:=2921410) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 40 3505692 3934629 4292330 (series plan41 Q41.g 6) (steps 6) := by
  have bits : ∀ s : Fin 4, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=3934629) (e:=4292330) (b:=3505692) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 40 4089974 3934628 4292330 (series plan41 Q41.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=3934628) (e:=4292330) (b:=4089974) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 40 (k*584282) (3934635-k) 4292330 (series plan41 Q41.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P41
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨40,27,149,Q41.budget a,boundary⟩
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P41
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369014962618975680, 368988376585075800⟩ ⟨-675448624512023460, 675390204059554200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 4049726 83463 96 0x2394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20013ed3ed00145240040040040040040000151240040040040000144c0010b340040000154880000147e0015af4004000016004004000016554004000010ab40040080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675448624512023460, 675390204059554200⟩ ⟨-1005585700737667980, 1005481542693091380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 4133189 65421 96 0x13593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae4004000011d640040000155f400400001 ⟨-1005585700737667980, 1005481542693091380⟩ ⟨-1342125868629033180, 1341955263590757480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 4198610 52917 96 0x132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c40040000132c32b0012200013373360013403400012fd400400 ⟨-1342125868629033180, 1341955263590757480⟩ ⟨-1667144061414683040, 1666892576742131340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 4251527 40788 96 0xf01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000011ea1ea0013db00129400129a2990013493480012a72a60012aa0012c42c34002002000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f0011114004000013d43d40012e3400400001325 ⟨-1667144061414683040, 1666892576742131340⟩ ⟨-1947237974355087120, 1946902882018542420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 4292315 15 5 0x1001002004007 ⟨-1947237974355087120, 1946902882018542420⟩ ⟨-1947345193746770160, 1947009709736750400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 3934635 4292330) :=
  ⟨finishTrace ⟨-369014962618975680, 368988376585075800⟩ (by decide +kernel)
    (Trail.add (Trail.add c0t0.down (Trail.add c0t1.down c0t2.down)) (Trail.add c0t3.down (Trail.add c0t4.down c0t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 6) steps 1 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369010490968602840, 368985567383246100⟩ ⟨-675456107942383320, 675396061456541880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 6) steps 1 4049726 91455 96 0x4004000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20017da00145280080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675456107942383320, 675396061456541880⟩ ⟨-1042981967976092340, 1042865663842651740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 6) steps 1 4141181 64098 96 0x2200013373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae ⟨-1042981967976092340, 1042865663842651740⟩ ⟨-1380887638671409680, 1380707429351144160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 6) steps 1 4205279 54125 96 0x11114004000013d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d50012c62c60012cd2cc0013c30011e30011894004000013a64004000011f60013f10015f700160600120500161b00162b00126c40040000132c32b001 ⟨-1380887638671409680, 1380707429351144160⟩ ⟨-1719376084434346800, 1719106097178159060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 6) steps 1 4259404 32926 82 0x100100200400700f01d03a0750e90011d41d40012752750013b60013bc0012810010d84004000013d40013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f ⟨-1719376084434346800, 1719106097178159060⟩ ⟨-1947315110775013560, 1946975815660100820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 6) steps 1 3934635 4292330) :=
  ⟨finishTrace ⟨-369010490968602840, 368985567383246100⟩ (by decide +kernel)
    (Trail.add (Trail.add c1t0.down c1t1.down) (Trail.add c1t2.down (Trail.add c1t3.down c1t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 36) steps 2 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369015232180551180, 368989393091751180⟩ ⟨-675461161399915800, 675401643875557620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 36) steps 2 4049726 89406 96 0x1d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20013ed3ed00145240040040040080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675461161399915800, 675401643875557620⟩ ⟨-1033312088007573360, 1033197174697661820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 36) steps 2 4139132 64779 96 0x3360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae400400001 ⟨-1033312088007573360, 1033197174697661820⟩ ⟨-1372878528462613620, 1372697759788199040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 36) steps 2 4203911 53171 96 0x13d43d40012e340040000132500132c32c0013310014d400133f33f0013460012792780014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d50012c62c60012cd2cc0013c30011e30011894004000013a64004000011f60013f10015f700160600120500161b00162b00126c40040000132c32b001220001337 ⟨-1372878528462613620, 1372697759788199040⟩ ⟨-1703790190518451140, 1703527051452150960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 36) steps 2 4257082 35248 94 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c32002002002000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f001111400400 ⟨-1703790190518451140, 1703527051452150960⟩ ⟨-1947318291883271580, 1946964219312913500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 36) steps 2 3934635 4292330) :=
  ⟨finishTrace ⟨-369015232180551180, 368989393091751180⟩ (by decide +kernel)
    (Trail.add (Trail.add c2t0.down c2t1.down) (Trail.add c2t2.down (Trail.add c2t3.down c2t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 11) steps 3 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369010019162597820, 368983910699881680⟩ ⟨-675452338998032820, 675393415115640480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 11) steps 3 4049726 87912 96 0x40000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000013da3da0013e20013ed3ed00145240040040040040040000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675452338998032820, 675393415115640480⟩ ⟨-1026251848022317140, 1026140475395392980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 11) steps 3 4137638 65450 96 0x3403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae4004000011d6400 ⟨-1026251848022317140, 1026140475395392980⟩ ⟨-1368066598138187220, 1367893218184722180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 11) steps 3 4203088 49244 96 0x32500132c32c00133100126a26a00133f33f00134600127927800127e27e00135b35b00107f4004000013713710010b74004000013883880012ad2ac0013980012ea4004000011d50012c62c60012cd2cc0013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00162b00126c40040000132c32b001220001337336001 ⟨-1368066598138187220, 1367893218184722180⟩ ⟨-1672372129450698900, 1672122127386946200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 11) steps 3 4252332 38593 96 0x2752750011db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00129400129a2990013491a41a40012a72a60012aa0012c42c32002002002000012bd0011600012c10011c32002002002000012d10011690012d600120a2002002002000013a31d11d10011770012f00011790013b73b700117f0011112002002002000013d43d40012e3400400001 ⟨-1672372129450698900, 1672122127386946200⟩ ⟨-1937285573865060300, 1936949198668893780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 11) steps 3 4290925 1405 14 0x100100200400700f01d03a0750e90011d41d4001 ⟨-1937285573865060300, 1936949198668893780⟩ ⟨-1947311881589634000, 1946973008295485940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 11) steps 3 3934635 4292330) :=
  ⟨finishTrace ⟨-369010019162597820, 368983910699881680⟩ (by decide +kernel)
    (Trail.add (Trail.add c3t0.down (Trail.add c3t1.down c3t2.down)) (Trail.add c3t3.down (Trail.add c3t4.down c3t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 25) steps 4 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369021810061364040, 368995911469239600⟩ ⟨-675466884779350860, 675410008745831940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 25) steps 4 4049726 86887 96 0x55f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20013ed3ed00145240040040040040040000151240040040040000144c0010b340040000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675466884779350860, 675410008745831940⟩ ⟨-1021481841190360620, 1021369785086017920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 25) steps 4 4136613 64811 96 0x12fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae4004000011d6400400001 ⟨-1021481841190360620, 1021369785086017920⟩ ⟨-1358393777302989000, 1358217363978842220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 25) steps 4 4201424 52957 96 0x40040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c40040000132c32b001220001337336001340340 ⟨-1358393777302989000, 1358217363978842220⟩ ⟨-1685853325539951540, 1685592232491845160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 25) steps 4 4254381 37948 96 0x100200400700f01d03a0750e90013a80012752750011db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00129400129a2990013493480012a72a60012aa0012c42c32002004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f0011114004000013d43d40012e3 ⟨-1685853325539951540, 1685592232491845160⟩ ⟨-1947323886168597300, 1946981510229325500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 25) steps 4 4292329 1 1 0x1 ⟨-1947323886168597300, 1946981510229325500⟩ ⟨-1947333608628606660, 1946986458778439820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 25) steps 4 3934635 4292330) :=
  ⟨finishTrace ⟨-369021810061364040, 368995911469239600⟩ (by decide +kernel)
    (Trail.add (Trail.add c4t0.down (Trail.add c4t1.down c4t2.down)) (Trail.add c4t3.down (Trail.add c4t4.down c4t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 27) steps 5 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369011112515201520, 368987165584660560⟩ ⟨-675463115927390280, 675405183649250040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 27) steps 5 4049726 91885 96 0x1ae4004000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004008000017b40013e20017da00145280080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675463115927390280, 675405183649250040⟩ ⟨-1045036804885607520, 1044923319907932780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 27) steps 5 4141611 63669 96 0x12200013373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e001 ⟨-1045036804885607520, 1044923319907932780⟩ ⟨-1380908368318410540, 1380726708831785700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 27) steps 5 4205280 54123 96 0x1114004000013d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c40040000132c32b ⟨-1380908368318410540, 1380726708831785700⟩ ⟨-1719373642992176640, 1719104321366948880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 27) steps 5 4259403 32927 83 0x100100200400700f01d03a0750e90013a80012752750013b60013bc0012810010d84002002000013d40013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f001 ⟨-1719373642992176640, 1719104321366948880⟩ ⟨-1947318706570439580, 1946980247967441960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 27) steps 5 3934635 4292330) :=
  ⟨finishTrace ⟨-369011112515201520, 368987165584660560⟩ (by decide +kernel)
    (Trail.add (Trail.add c5t0.down c5t1.down) (Trail.add c5t2.down (Trail.add c5t3.down c5t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 39) steps 6 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369013012462310580, 368987208067768500⟩ ⟨-675467372571256020, 675409698840133740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 39) steps 6 4049726 80845 96 0x6e900137c0011be4004004004000012e54004000012394004004004004004000013da3da0013e20013ed3ed00145240040040040040040000151240040040040000144c0010b340040000154840040000147e0015af4004000016004004000016558000010ab40040040040040040000150d00176d8000012814004000015520012c8800001190800800800800001387 ⟨-675467372571256020, 675409698840133740⟩ ⟨-993602815290574440, 993495144596822280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 39) steps 6 4130571 66324 96 0x4874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae4004000011d640040000155f400400001239400400001 ⟨-993602815290574440, 993495144596822280⟩ ⟨-1332304755628610400, 1332134171049340680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 39) steps 6 4196895 54631 96 0x32c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10015f700160600120500161b00131631500126c40040000132c32b0012200013373360013403400012fd400400001359358001 ⟨-1332304755628610400, 1332134171049340680⟩ ⟨-1667121147271838160, 1666863904825243740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 39) steps 6 4251526 40803 96 0x100200400700f01d03a0750e90013a80012752750013b60013bc0012810010d82002002002000013d40013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f0011114004000013d43d40012e3400400001325001 ⟨-1667121147271838160, 1666863904825243740⟩ ⟨-1947323417457896940, 1946982926337064980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t5 := traceStep (rowOf 39) steps 6 4292329 1 1 0x1 ⟨-1947323417457896940, 1946982926337064980⟩ ⟨-1947331189313259960, 1946988886243696260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 39) steps 6 3934635 4292330) :=
  ⟨finishTrace ⟨-369013012462310580, 368987208067768500⟩ (by decide +kernel)
    (Trail.add (Trail.add c6t0.down (Trail.add c6t1.down c6t2.down)) (Trail.add c6t3.down (Trail.add c6t4.down c6t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 29) steps 7 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369011244293320440, 368985719195702280⟩ ⟨-675457829632337220, 675398864915322240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 29) steps 7 4049726 90431 96 0x4000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20017da00145240040080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675457829632337220, 675398864915322240⟩ ⟨-1038135607742661960, 1038022921372721760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 29) steps 7 4140157 64578 96 0x13373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae400 ⟨-1038135607742661960, 1038022921372721760⟩ ⟨-1377710463807069000, 1377529536674825100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 29) steps 7 4204735 55052 96 0x17f0011114004000013d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10015f700160600120500161b00162b00126c40040000132c32b001220 ⟨-1377710463807069000, 1377529536674825100⟩ ⟨-1721964219903576180, 1721693838709591320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 29) steps 7 4259787 32543 83 0x100100200400700f01d03a0750e90011d41d40012752750013b60013bc0012810010d82002002002000013d40013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b7001 ⟨-1721964219903576180, 1721693838709591320⟩ ⟨-1947327830105195580, 1946990802848953680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 29) steps 7 3934635 4292330) :=
  ⟨finishTrace ⟨-369011244293320440, 368985719195702280⟩ (by decide +kernel)
    (Trail.add (Trail.add c7t0.down c7t1.down) (Trail.add c7t2.down (Trail.add c7t3.down c7t4.down)))⟩
end
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P41
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 10) steps 8 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369017001353220780, 368992158749833500⟩ ⟨-675462049921015560, 675401721076408620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 10) steps 8 4049726 88936 96 0x40040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20017da00145240040040040040040000151240040080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675462049921015560, 675401721076408620⟩ ⟨-1031080399318274760, 1030965790732393320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 10) steps 8 4138662 64427 96 0x13403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae4004000011d6 ⟨-1031080399318274760, 1030965790732393320⟩ ⟨-1368079641024038040, 1367900214852490620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 10) steps 8 4203089 56314 96 0x1114004000013d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10015f700160600120500161b00162b00126c400400001657001220001337336 ⟨-1368079641024038040, 1367900214852490620⟩ ⟨-1719369369080490540, 1719104741635604820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 10) steps 8 4259403 32927 87 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000013d40013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f001 ⟨-1719369369080490540, 1719104741635604820⟩ ⟨-1947335875260482700, 1946995128931188000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 10) steps 8 3934635 4292330) :=
  ⟨finishTrace ⟨-369017001353220780, 368992158749833500⟩ (by decide +kernel)
    (Trail.add (Trail.add c8t0.down c8t1.down) (Trail.add c8t2.down (Trail.add c8t3.down c8t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 19) steps 9 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369019755128916780, 368994230013983700⟩ ⟨-675451530520748100, 675392623645677840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 19) steps 9 4049726 91455 96 0x4004000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20017da00145280080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675451530520748100, 675392623645677840⟩ ⟨-1042980300072291000, 1042869104239993800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 19) steps 9 4141181 64098 96 0x2200013373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae ⟨-1042980300072291000, 1042869104239993800⟩ ⟨-1380880723490319660, 1380698954624188500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 19) steps 9 4205279 48590 96 0x20020020000132500132c32c00133100126a26a00133f33f00134600127927800127e27e00135b35b00107f4004000013713710010b74004000013883880012ad2ac0013980012ea4004000011d50012c62c60012cd2cc0013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c40040000132c32b001 ⟨-1380880723490319660, 1380698954624188500⟩ ⟨-1682440162461309300, 1682185365217438200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 19) steps 9 4253869 35797 96 0x1db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00114a14a00114d14d14d14c0011a51a41a41a40012a72a60012aa0012c42c32002002002000012bd0011600012c10011c32002002002000012d10011690012d600120a2002002002000013a33a20011770012f00011790013b73b700117f0011112002002002000011ea1ea1ea1ea0012e3200 ⟨-1682440162461309300, 1682185365217438200⟩ ⟨-1928311578979923900, 1927975023464732760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 19) steps 9 4289666 2664 17 0x100100200400700f01d03a0750e90011d41d4001275275001 ⟨-1928311578979923900, 1927975023464732760⟩ ⟨-1947303053534007960, 1946962229602980660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 19) steps 9 3934635 4292330) :=
  ⟨finishTrace ⟨-369019755128916780, 368994230013983700⟩ (by decide +kernel)
    (Trail.add (Trail.add c9t0.down (Trail.add c9t1.down c9t2.down)) (Trail.add c9t3.down (Trail.add c9t4.down c9t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t0 := traceStep (rowOf 32) steps 10 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369019995272267220, 368993981016894660⟩ ⟨-675469527048974700, 675411511419891540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t1 := traceStep (rowOf 32) steps 10 4049726 93517 96 0x165e0011ae4004000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e58000012398008008000017b40013e20017da00145280080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675469527048974700, 675411511419891540⟩ ⟨-1052818884877491060, 1052706317086115160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t2 := traceStep (rowOf 32) steps 10 4143243 63661 96 0x132c32b0012200013373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e400400 ⟨-1052818884877491060, 1052706317086115160⟩ ⟨-1390429329887344740, 1390243780017366120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t3 := traceStep (rowOf 32) steps 10 4206904 51202 96 0x4000013d43d40012e340040000132500132c32c00133100126a26a00133f33f00134600127927800127e27e00135b35b00107f4004000013713710010b74004000013883880012ad2ac0013980012ea4004000011d500158c0012cd2cc0013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c400400 ⟨-1390429329887344740, 1390243780017366120⟩ ⟨-1710650612343176700, 1710383498187167580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t4 := traceStep (rowOf 32) steps 10 4258106 34224 94 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00129400129a2990013493480012a72a60012aa0012c42c32002002002000012bd0011600012c10011c34002002000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f001111400 ⟨-1710650612343176700, 1710383498187167580⟩ ⟨-1947339339875289360, 1946999338090769340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done10 : PLift (Completed (rowOf 32) steps 10 3934635 4292330) :=
  ⟨finishTrace ⟨-369019995272267220, 368993981016894660⟩ (by decide +kernel)
    (Trail.add (Trail.add c10t0.down c10t1.down) (Trail.add c10t2.down (Trail.add c10t3.down c10t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t0 := traceStep (rowOf 28) steps 11 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369015288680490060, 368989685902661040⟩ ⟨-675454097990256480, 675397514543095260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t1 := traceStep (rowOf 28) steps 11 4049726 88936 96 0x40040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004008000017b40013e20017da00145240040040040040040000151240040040040000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675454097990256480, 675397514543095260⟩ ⟨-1031081876260125900, 1030967935196299380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t2 := traceStep (rowOf 28) steps 11 4138662 64427 96 0x13403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae4004000011d6 ⟨-1031081876260125900, 1030967935196299380⟩ ⟨-1368070365480419160, 1367891947235604000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t3 := traceStep (rowOf 28) steps 11 4203089 55017 96 0x4000013d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10015f700160600120500130e30d00162b00126c40040000132c32b001220001337336 ⟨-1368070365480419160, 1367891947235604000⟩ ⟨-1710632175212018100, 1710365588643911640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t4 := traceStep (rowOf 28) steps 11 4258106 34224 91 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f001111400 ⟨-1710632175212018100, 1710365588643911640⟩ ⟨-1947309186523695540, 1946964917459570400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done11 : PLift (Completed (rowOf 28) steps 11 3934635 4292330) :=
  ⟨finishTrace ⟨-369015288680490060, 368989685902661040⟩ (by decide +kernel)
    (Trail.add (Trail.add c11t0.down c11t1.down) (Trail.add c11t2.down (Trail.add c11t3.down c11t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t0 := traceStep (rowOf 4) steps 12 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369017851401782520, 368992336210561980⟩ ⟨-675459701403340140, 675403359466300500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t1 := traceStep (rowOf 4) steps 12 4049726 80845 96 0x6e900137c0011be4004004004000012e54004000012394004004004004004000013da3da0013e20013ed3ed00145240040040040040040000151240040040040000144c0010b340040000154840040000147e0015af4004000016004004000016554004000010ab40040040040040040000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675459701403340140, 675403359466300500⟩ ⟨-993599896864096200, 993494412018086580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t2 := traceStep (rowOf 4) steps 12 4130571 66324 96 0x4874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae4004000011d640040000155f400400001239400400001 ⟨-993599896864096200, 993494412018086580⟩ ⟨-1332306359491632000, 1332133164357079560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t3 := traceStep (rowOf 4) steps 12 4196895 55437 96 0x32500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10015f700160600120500161b00162b00126c4004000016570012200013373360013403400012fd400400001359358001 ⟨-1332306359491632000, 1332133164357079560⟩ ⟨-1672402465693281840, 1672149877546627500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t4 := traceStep (rowOf 4) steps 12 4252332 39996 96 0x200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000013d40013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f0011114004000013d43d40012e3400400001 ⟨-1672402465693281840, 1672149877546627500⟩ ⟨-1947299600124740400, 1946956611345334260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t5 := traceStep (rowOf 4) steps 12 4292328 2 2 0x1001 ⟨-1947299600124740400, 1946956611345334260⟩ ⟨-1947314622828978480, 1946969883241932360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done12 : PLift (Completed (rowOf 4) steps 12 3934635 4292330) :=
  ⟨finishTrace ⟨-369017851401782520, 368992336210561980⟩ (by decide +kernel)
    (Trail.add (Trail.add c12t0.down (Trail.add c12t1.down c12t2.down)) (Trail.add c12t3.down (Trail.add c12t4.down c12t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t0 := traceStep (rowOf 24) steps 13 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369015611317397940, 368988864968740800⟩ ⟨-675455910582710460, 675396207711062040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t1 := traceStep (rowOf 24) steps 13 4049726 91885 96 0x1ae4004000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004008000017b40013e20017da00145280080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675455910582710460, 675396207711062040⟩ ⟨-1045029338281179300, 1044915968152077840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t2 := traceStep (rowOf 24) steps 13 4141611 63669 96 0x12200013373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e001 ⟨-1045029338281179300, 1044915968152077840⟩ ⟨-1380883247207145780, 1380703956249045960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t3 := traceStep (rowOf 24) steps 13 4205280 52826 96 0x4000013d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d50012c62c60012cd2cc0013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c40040000132c32b ⟨-1380883247207145780, 1380703956249045960⟩ ⟨-1710628229030574420, 1710364167665597640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t4 := traceStep (rowOf 24) steps 13 4258106 34224 90 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000011ea1ea0013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f001111400 ⟨-1710628229030574420, 1710364167665597640⟩ ⟨-1947309498757228620, 1946968352133610680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done13 : PLift (Completed (rowOf 24) steps 13 3934635 4292330) :=
  ⟨finishTrace ⟨-369015611317397940, 368988864968740800⟩ (by decide +kernel)
    (Trail.add (Trail.add c13t0.down c13t1.down) (Trail.add c13t2.down (Trail.add c13t3.down c13t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t0 := traceStep (rowOf 21) steps 14 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369015517354365420, 368988833815341600⟩ ⟨-675458032482873360, 675398365297745880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t1 := traceStep (rowOf 21) steps 14 4049726 89407 96 0x11d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20013ed3ed00145240040080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675458032482873360, 675398365297745880⟩ ⟨-1033301073736567020, 1033188950540255880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t2 := traceStep (rowOf 21) steps 14 4139133 65601 96 0x3373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae400400 ⟨-1033301073736567020, 1033188950540255880⟩ ⟨-1377690309420705420, 1377514419009910860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t3 := traceStep (rowOf 21) steps 14 4204734 48623 96 0x40000132500132c32c00133100126a26a00133f33f00134600127927800127e27e00135b35b00107f4004000013713710010b74004000013883880012ad2ac0013980012ea4004000011d50012c62c60012cd2cc0013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c40040000132c32b001220001 ⟨-1377690309420705420, 1377514419009910860⟩ ⟨-1679086427241733440, 1678826642863440420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t4 := traceStep (rowOf 21) steps 14 4253357 38973 96 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000013d40013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f0011114004000013d43d40012e3400 ⟨-1679086427241733440, 1678826642863440420⟩ ⟨-1947319210859313480, 1946975352858055800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done14 : PLift (Completed (rowOf 21) steps 14 3934635 4292330) :=
  ⟨finishTrace ⟨-369015517354365420, 368988833815341600⟩ (by decide +kernel)
    (Trail.add (Trail.add c14t0.down c14t1.down) (Trail.add c14t2.down (Trail.add c14t3.down c14t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t0 := traceStep (rowOf 3) steps 15 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369017399487793980, 368990863031008680⟩ ⟨-675466023151483200, 675407396911356480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t1 := traceStep (rowOf 3) steps 15 4049726 78183 96 0x11be4004004004000012e54004000012394004004004004004000013da3da0013e20013ed3ed00145240040040040040040000151240040040040000144c0010b340040000154840040000147e0015af4004000016004004000016554004000010ab40040040040040040000150d00176d4004000012814004000015520012c8400400001190800800800800001387 ⟨-675466023151483200, 675407396911356480⟩ ⟨-981479941741729500, 981375235952559840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t2 := traceStep (rowOf 3) steps 15 4127909 63731 96 0x12520013123114004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30013543534004000013fc40040000161400145940040000116e40040000165e0011ae4004000011d640040000155f4004000012394004000016e900137c ⟨-981479941741729500, 981375235952559840⟩ ⟨-1302724061425820460, 1302556144343040300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t3 := traceStep (rowOf 3) steps 15 4191640 53705 96 0x14f10014fc00135b35b00107f4004000013713710010b74004000013883880012ad2ac0013980012ea4004000011d50012c62c60012cd2cc0013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c40040000132c32b0012200013373360013403400012fd400400001359358001487400400400400 ⟨-1302724061425820460, 1302556144343040300⟩ ⟨-1626929308914513240, 1626689796736595640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t4 := traceStep (rowOf 3) steps 15 4245345 44321 96 0x1db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f0011114004000013d43d40012e340040000132500132c32c0013310014d400133f33f001346 ⟨-1626929308914513240, 1626689796736595640⟩ ⟨-1928342359966459920, 1928014085013256800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t5 := traceStep (rowOf 3) steps 15 4289666 2664 17 0x100100200400700f01d03a0750e90011d41d4001275275001 ⟨-1928342359966459920, 1928014085013256800⟩ ⟨-1947328776241851660, 1946986768004279820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done15 : PLift (Completed (rowOf 3) steps 15 3934635 4292330) :=
  ⟨finishTrace ⟨-369017399487793980, 368990863031008680⟩ (by decide +kernel)
    (Trail.add (Trail.add c15t0.down (Trail.add c15t1.down c15t2.down)) (Trail.add c15t3.down (Trail.add c15t4.down c15t5.down)))⟩
end
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P41
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t0 := traceStep (rowOf 18) steps 16 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369017359011502320, 368990497002833160⟩ ⟨-675459881670880320, 675400052887858620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t1 := traceStep (rowOf 18) steps 16 4049726 90431 96 0x4000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20017da00145280040040080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675459881670880320, 675400052887858620⟩ ⟨-1038134847937072620, 1038020706157939140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t2 := traceStep (rowOf 18) steps 16 4140157 64578 96 0x13373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae400 ⟨-1038134847937072620, 1038020706157939140⟩ ⟨-1377700546874168160, 1377522740310665340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t3 := traceStep (rowOf 18) steps 16 4204735 54395 96 0x4004000013d43d40012e340040000132500132c32c0013310014d400133f33f00134600127927800127e27e00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d50012c62c60015990013c30011e30011894004000013a64004000011f60013f10015f700160600120500161b00162b00126c40040000132c32b001220 ⟨-1377700546874168160, 1377522740310665340⟩ ⟨-1717539120693524100, 1717271079174125580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t4 := traceStep (rowOf 18) steps 16 4259130 33200 90 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f001111 ⟨-1717539120693524100, 1717271079174125580⟩ ⟨-1947339017276683380, 1946998634977134060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done16 : PLift (Completed (rowOf 18) steps 16 3934635 4292330) :=
  ⟨finishTrace ⟨-369017359011502320, 368990497002833160⟩ (by decide +kernel)
    (Trail.add (Trail.add c16t0.down c16t1.down) (Trail.add c16t2.down (Trail.add c16t3.down c16t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t0 := traceStep (rowOf 26) steps 17 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369012546486770760, 368988037688392080⟩ ⟨-675457497006862500, 675399302808499500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t1 := traceStep (rowOf 26) steps 17 4049726 91885 96 0x1ae4004000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004008004004000017b40013e20017da00145280080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675457497006862500, 675399302808499500⟩ ⟨-1045038719368565460, 1044925914510602460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t2 := traceStep (rowOf 26) steps 17 4141611 63669 96 0x12200013373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e001 ⟨-1045038719368565460, 1044925914510602460⟩ ⟨-1380907499881659540, 1380725246986103760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t3 := traceStep (rowOf 26) steps 17 4205280 54123 96 0x1114004000013d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d50012c62c60012cd2cc0013c30011e30011894004000013a64004000011f60013f10015f700160600120500130e30d00131631500126c40040000132c32b ⟨-1380907499881659540, 1380725246986103760⟩ ⟨-1719374641872352500, 1719102466877144580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t4 := traceStep (rowOf 26) steps 17 4259403 32927 89 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f001 ⟨-1719374641872352500, 1719102466877144580⟩ ⟨-1947334311756874740, 1946995779161755560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done17 : PLift (Completed (rowOf 26) steps 17 3934635 4292330) :=
  ⟨finishTrace ⟨-369012546486770760, 368988037688392080⟩ (by decide +kernel)
    (Trail.add (Trail.add c17t0.down c17t1.down) (Trail.add c17t2.down (Trail.add c17t3.down c17t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t0 := traceStep (rowOf 33) steps 18 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369017834822378700, 368993121107476740⟩ ⟨-675461238633439020, 675403803027433200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t1 := traceStep (rowOf 33) steps 18 4049726 83464 96 0x12394004000016e900137c0011be4004004004000012e54004000012394004004004004004000013da3da0013e20013ed3ed00145240040040040040040000151240040040040000144c0010b340040000154840040000147e0015af4004000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675461238633439020, 675403803027433200⟩ ⟨-1005607038262618260, 1005498979504175100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t2 := traceStep (rowOf 33) steps 18 4133190 66444 96 0x4000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae4004000011d640040000155f400400 ⟨-1005607038262618260, 1005498979504175100⟩ ⟨-1348006028900566980, 1347827674538006340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t3 := traceStep (rowOf 33) steps 18 4199634 53723 96 0x40000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10015f700130330300120500161b00131631500126c40040000132c32b0012200013373360013403400012fd400 ⟨-1348006028900566980, 1347827674538006340⟩ ⟨-1679085627869267520, 1678834194995994120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t4 := traceStep (rowOf 33) steps 18 4253357 38739 96 0xe90011d41d40012752750011db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00129400129a2990011a51a43480012a72a60012aa0012c42c32002002002000012bd0011600012c10011c32002002002000012d10011690012d600120a2002002002000013a33a20011770012f00011790013b73b700117f0011114004000013d43d40012e3400 ⟨-1679085627869267520, 1678834194995994120⟩ ⟨-1945638401478193800, 1945297168271698920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t5 := traceStep (rowOf 33) steps 18 4292096 234 9 0x100100200400700f01d03a075 ⟨-1945638401478193800, 1945297168271698920⟩ ⟨-1947304042088446860, 1946967514207338420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done18 : PLift (Completed (rowOf 33) steps 18 3934635 4292330) :=
  ⟨finishTrace ⟨-369017834822378700, 368993121107476740⟩ (by decide +kernel)
    (Trail.add (Trail.add c18t0.down (Trail.add c18t1.down c18t2.down)) (Trail.add c18t3.down (Trail.add c18t4.down c18t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t0 := traceStep (rowOf 34) steps 19 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369008694822299280, 368983212686858700⟩ ⟨-675461928619587900, 675403360213736700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t1 := traceStep (rowOf 34) steps 19 4049726 90431 96 0x4000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20013ed3ed00145280080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675461928619587900, 675403360213736700⟩ ⟨-1038128718398354520, 1038017091035143380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t2 := traceStep (rowOf 34) steps 19 4140157 64578 96 0x13373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae400 ⟨-1038128718398354520, 1038017091035143380⟩ ⟨-1377715338464949540, 1377534001663622460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t3 := traceStep (rowOf 34) steps 19 4204735 53371 96 0x4000013d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c40040000132c32b001220 ⟨-1377715338464949540, 1377534001663622460⟩ ⟨-1710643422637532040, 1710378755033296320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t4 := traceStep (rowOf 34) steps 19 4258106 34224 90 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000011ea1ea0013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f001111400 ⟨-1710643422637532040, 1710378755033296320⟩ ⟨-1947332120304950820, 1946992406902041660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done19 : PLift (Completed (rowOf 34) steps 19 3934635 4292330) :=
  ⟨finishTrace ⟨-369008694822299280, 368983212686858700⟩ (by decide +kernel)
    (Trail.add (Trail.add c19t0.down c19t1.down) (Trail.add c19t2.down (Trail.add c19t3.down c19t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t0 := traceStep (rowOf 40) steps 20 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369007684559103240, 368981845459501680⟩ ⟨-675455190639019560, 675394926452639400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t1 := traceStep (rowOf 40) steps 20 4049726 90431 96 0x4000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20017da00145240040080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675455190639019560, 675394926452639400⟩ ⟨-1038137732731197840, 1038024891653755320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t2 := traceStep (rowOf 40) steps 20 4140157 64578 96 0x13373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae400 ⟨-1038137732731197840, 1038024891653755320⟩ ⟨-1377712574662935420, 1377534084611783700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t3 := traceStep (rowOf 40) steps 20 4204735 52346 96 0x3d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d50012c62c60012cd2cc0013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c40040000132c32b001220 ⟨-1377712574662935420, 1377534084611783700⟩ ⟨-1703791275492343380, 1703531646266785020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t4 := traceStep (rowOf 40) steps 20 4257081 35249 86 0x100100200400700f01d03a0750e90013a80012752750013b60013bc0012810010d84004000013d40013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f00011790013b73b700117f001111400400001 ⟨-1703791275492343380, 1703531646266785020⟩ ⟨-1947327668413461600, 1946988012769918860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done20 : PLift (Completed (rowOf 40) steps 20 3934635 4292330) :=
  ⟨finishTrace ⟨-369007684559103240, 368981845459501680⟩ (by decide +kernel)
    (Trail.add (Trail.add c20t0.down c20t1.down) (Trail.add c20t2.down (Trail.add c20t3.down c20t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t0 := traceStep (rowOf 35) steps 21 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369024878302369380, 368999496965389500⟩ ⟨-675464437833150420, 675403869150181920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t1 := traceStep (rowOf 35) steps 21 4049726 91885 96 0x1ae4004000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012398008008000017b40013e20017da00145240040040040080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675464437833150420, 675403869150181920⟩ ⟨-1045036977991788180, 1044922452856785300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t2 := traceStep (rowOf 35) steps 21 4141611 63669 96 0x12200013373360013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e001 ⟨-1045036977991788180, 1044922452856785300⟩ ⟨-1380897673423235100, 1380716443154456940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t3 := traceStep (rowOf 35) steps 21 4205280 56410 96 0x3b73b700117f0011114004000013d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10015f700160600120500161b00162b00126c400400001657 ⟨-1380897673423235100, 1380716443154456940⟩ ⟨-1734794497323738480, 1734523760556993000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t4 := traceStep (rowOf 35) steps 21 4261690 30640 77 0x100100200400700f01d03a0750e90013a80012752750013b60013bc0012810010d84004000013d40013db00129400129a2990013493480012a72a60012aa0012c42c34004000012bd0011600012c10011c34004000012d10011690012d600120a4004000013a33a20011770012f0001179001 ⟨-1734794497323738480, 1734523760556993000⟩ ⟨-1947324589504138740, 1946982656872961820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done21 : PLift (Completed (rowOf 35) steps 21 3934635 4292330) :=
  ⟨finishTrace ⟨-369024878302369380, 368999496965389500⟩ (by decide +kernel)
    (Trail.add (Trail.add c21t0.down c21t1.down) (Trail.add c21t2.down (Trail.add c21t3.down c21t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t0 := traceStep (rowOf 5) steps 22 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369014646167800500, 368988825249858660⟩ ⟨-675456548829370140, 675398342711382780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t1 := traceStep (rowOf 5) steps 22 4049726 91455 96 0x4004000011d640040000155f4004000012394004000016e900137c0011be4004004004000012e54004000012394004004004004004000017b40013e20017da00145280080080000151280080000144c0010b380000154880000147e0015af8000016008000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675456548829370140, 675398342711382780⟩ ⟨-1042993082262789420, 1042878633941595780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t2 := traceStep (rowOf 5) steps 22 4141181 64099 96 0x122000166d0013403400012fd4004000013593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30016a74004000013fc40040000161400145940040000116e40040000165e0011ae ⟨-1042993082262789420, 1042878633941595780⟩ ⟨-1380899259987511740, 1380716809276759920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t3 := traceStep (rowOf 5) steps 22 4205280 56410 96 0x3b73b700117f0011114004000013d43d40012e340040000132500132c32c0013310014d400133f33f0013460014f10014fc00135b35b00107f4004000013713710010b74004000013883880015590013980012ea4004000011d500158c0015990013c30011e30011894004000013a64004000011f60013f10015f700160600120500161b00162b00126c400400001657 ⟨-1380899259987511740, 1380716809276759920⟩ ⟨-1734792869277009360, 1734522256095322260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t4 := traceStep (rowOf 5) steps 22 4261690 30640 90 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d82002002002000011ea1ea0011ee1ed00129400129a2990013493480012a72a60012aa0012c42c32002002002000012bd0011600012c10011c32002002002000012d10011690012d600120a2002002002000013a33a20011770012f0001179001 ⟨-1734792869277009360, 1734522256095322260⟩ ⟨-1947343816592572020, 1947001444114483680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done22 : PLift (Completed (rowOf 5) steps 22 3934635 4292330) :=
  ⟨finishTrace ⟨-369014646167800500, 368988825249858660⟩ (by decide +kernel)
    (Trail.add (Trail.add c22t0.down c22t1.down) (Trail.add c22t2.down (Trail.add c22t3.down c22t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t0 := traceStep (rowOf 30) steps 23 3934635 115091 96 0x8008008008000016200014728000016510010a18008008008000016bd0014af80080000156b8008000016b58000016c18008000017a48008000010168000012278008008008008000010cb80000132c8008008000012d08008000016df8008008008008008008008000015de80080000133c80000171d8008000013e58000013051830c106103001800c006003002001 ⟨-369017717807909100, 368990639311794780⟩ ⟨-675469165786645020, 675411029411328000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t1 := traceStep (rowOf 30) steps 23 4049726 83463 96 0x2394004000016e900137c0011be4004004004000012e54004000012394004004004004004000013da3da0013e20013ed3ed00145240040040040040040000151240040040040000144c0010b340040000154840040000147e0015af4004000016004004000016558000010ab80080080000150d00176d8000012818000015520012c8800001190800800800800001387 ⟨-675469165786645020, 675411029411328000⟩ ⟨-1005608181606689640, 1005500584623845520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t2 := traceStep (rowOf 30) steps 23 4133189 65420 96 0x3593580014874004004004000012520016234004000013993980014d70011ce4004000014f600120c4004000013b23b240040000153800129f0015490012b64004000010294004000015800010594004000012ce00163e4004000012e30013543534004000013fc40040000161400145940040000116e40040000165e0011ae4004000011d640040000155f400400001 ⟨-1005608181606689640, 1005500584623845520⟩ ⟨-1342122621314327160, 1341950660304222360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t3 := traceStep (rowOf 30) steps 23 4198609 49856 96 0x26a00133f33f00134600127927800127e27e00135b35b00107f4004000013713710010b74004000013883880012ad2ac0013980012ea4004000011d50012c62c60012cd2cc0013c30011e30011894004000013a64004000011f60013f10012fc2fb00130330300120500130e30d00131631500126c40040000132c32b0012200013373360013403400012fd400400001 ⟨-1342122621314327160, 1341950660304222360⟩ ⟨-1647175046474759340, 1646924393127819960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t4 := traceStep (rowOf 30) steps 23 4248465 37923 96 0x2002002000011ea1ea0011ee1ed00114a14a00114d14d14d14c0011a51a41a41a40011541531531530011551550011621622c32002002002000012bd0011600012c10011c32002002002000012d10011690012d600120a2002002002000013a33a20011770012f00011790013b73b700117f0011114004000013d43d40012e340040000132500132c32c00133100126a ⟨-1647175046474759340, 1646924393127819960⟩ ⟨-1905051819244530600, 1904726753165496540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t5 := traceStep (rowOf 30) steps 23 4286388 5942 27 0x100100200400700f01d03a0750e90011d41d40012752750011db1db0011de1de0012810010d8200 ⟨-1905051819244530600, 1904726753165496540⟩ ⟨-1947346051906875480, 1947006828894401820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done23 : PLift (Completed (rowOf 30) steps 23 3934635 4292330) :=
  ⟨finishTrace ⟨-369017717807909100, 368990639311794780⟩ (by decide +kernel)
    (Trail.add (Trail.add c23t0.down (Trail.add c23t1.down c23t2.down)) (Trail.add c23t3.down (Trail.add c23t4.down c23t5.down)))⟩
end
end Astra.P41
end
