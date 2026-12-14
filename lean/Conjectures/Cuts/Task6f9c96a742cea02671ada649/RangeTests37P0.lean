import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells3P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms37P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows37
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells37P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells37P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells37P3

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P37
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 36 278528 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At2 : PLift (load2 2 20 = reload 36 278528 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 36 278528 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 36 278528 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 36 278528 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At8 : PLift (load2 8 20 = reload 36 278528 raw2 8 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 36 278528 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 36 278528 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 36 278528 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P37

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P37
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan37 Q37.g := by
  refine ⟨?_,rfl,Q37.valid,Q37.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 68 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 36 278528 (shard 278528 0 (series plan37 Q37.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=68) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 36 278528 (shard 278528 0 (series plan37 Q37.g 1)) ∧
    fee1 0 = size 36 278528 (shard 278528 0 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 278528 0 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 68 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 36 278528 (shard 278528 1 (series plan37 Q37.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=68) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 36 278528 (shard 278528 1 (series plan37 Q37.g 1)) ∧
    fee1 1 = size 36 278528 (shard 278528 1 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 278528 1 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 68 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 36 278528 (shard 278528 2 (series plan37 Q37.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=68) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 36 278528 (shard 278528 2 (series plan37 Q37.g 1)) ∧
    fee1 2 = size 36 278528 (shard 278528 2 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 278528 2 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 68 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 36 278528 (shard 278528 3 (series plan37 Q37.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=68) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 36 278528 (shard 278528 3 (series plan37 Q37.g 1)) ∧
    fee1 3 = size 36 278528 (shard 278528 3 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 278528 3 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 68 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 36 278528 (shard 278528 4 (series plan37 Q37.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=68) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 36 278528 (shard 278528 4 (series plan37 Q37.g 1)) ∧
    fee1 4 = size 36 278528 (shard 278528 4 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 278528 4 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 68 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 36 278528 (shard 278528 5 (series plan37 Q37.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=68) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 36 278528 (shard 278528 5 (series plan37 Q37.g 1)) ∧
    fee1 5 = size 36 278528 (shard 278528 5 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 278528 5 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 68 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 36 278528 (shard 278528 6 (series plan37 Q37.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=68) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 36 278528 (shard 278528 6 (series plan37 Q37.g 1)) ∧
    fee1 6 = size 36 278528 (shard 278528 6 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 278528 6 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 68 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 36 278528 (shard 278528 7 (series plan37 Q37.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=68) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 36 278528 (shard 278528 7 (series plan37 Q37.g 1)) ∧
    fee1 7 = size 36 278528 (shard 278528 7 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 278528 7 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 68 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 36 278528 (shard 278528 8 (series plan37 Q37.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=68) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 36 278528 (shard 278528 8 (series plan37 Q37.g 1)) ∧
    fee1 8 = size 36 278528 (shard 278528 8 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 278528 8 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 68 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 36 278528 (shard 278528 9 (series plan37 Q37.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=68) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 36 278528 (shard 278528 9 (series plan37 Q37.g 1)) ∧
    fee1 9 = size 36 278528 (shard 278528 9 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 278528 9 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 68 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 36 278528 (shard 278528 10 (series plan37 Q37.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=68) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 36 278528 (shard 278528 10 (series plan37 Q37.g 1)) ∧
    fee1 10 = size 36 278528 (shard 278528 10 (series plan37 Q37.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 278528 10 (series plan37 Q37.g 1))) (m:=278528) (h:=36) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 278528 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved10.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 36 278528 13 (series plan37 Q37.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=278528) (i:=11) (by decide)
    exact ⟨(past 11 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=278528) (i:=12) (by decide)
    exact ⟨(past 12 (by decide)).trans h.1,h.2⟩
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P37
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 36 278528 7 (series plan37 Q37.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan37 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
  · intro i lt
    interval_cases i
    · exact price0.down
    · exact price1.down
    · exact price2.down
    · exact price3.down
    · exact price4.down
    · exact price5.down
    · exact price6.down
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P37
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
end Astra.P37
namespace Astra.P37
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 36 278528 13 3111829 3514237 11 (series plan37 Q37.g 1) (series plan37 Q37.g 1) raw2 := by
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
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 36 278528 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At6 : PLift (load2 6 20 = reload 36 278528 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At7 : PLift (load2 7 20 = reload 36 278528 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At9 : PLift (load2 9 20 = reload 36 278528 raw2 9 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At10 : PLift (load2 10 20 = reload 36 278528 raw2 10 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<11, load2 i 20 = reload 36 278528 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact joined2At2.down
  · exact joined2At3.down
  · exact joined2At4.down
  · exact joined2At5.down
  · exact branchStamp2At6.down
  · exact branchStamp2At7.down
  · exact joined2At8.down
  · exact branchStamp2At9.down
  · exact branchStamp2At10.down
theorem available2 : Inventory 36 278528 11 (series plan37 Q37.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 36 278528 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P37
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 36 278528 7 (series plan37 Q37.g 2) book2 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=0) (by decide) bill2C0.property ok2.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=1) (by decide) bill2C1.property ok2.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=2) (by decide) bill2C2.property ok2.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=3) (by decide) bill2C3.property ok2.down.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=4) (by decide) bill2C4.property ok2.down.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=5) (by decide) bill2C5.property ok2.down.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=6) (by decide) bill2C6.property ok2.down.2.2.2.2.2.2
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P37.Half3B1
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
end Astra.P37.Half3B1
namespace Astra.P37.Half3B0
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
end Astra.P37.Half3B0
namespace Astra.P37
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 36 278528 11 2454511 2856920 6
    (partField 278528 7 false (series plan37 Q37.g 1)) (series plan37 Q37.g 2) Half3B0.raw := by
  have l : Inventory 36 278528 11 (series plan37 Q37.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 36 278528 11 (series plan37 Q37.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=36) (s:=6) z3R6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg7) Half3B0.stored7.property Half3B0.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg8) Half3B0.stored8.property Half3B0.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 36 278528 11 2454511 2856920 0
    (partField 278528 7 true (series plan37 Q37.g 1)) (series plan37 Q37.g 2) Half3B1.raw := by
  have l : Inventory 36 278528 11 (series plan37 Q37.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 36 278528 11 (series plan37 Q37.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=36) (s:=6) Half3B1.stored6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg7) Half3B1.stored7.property Half3B1.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg8) Half3B1.stored8.property Half3B1.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 36 278528 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 36 278528 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 36 278528 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At4 : PLift (load3 4 20 = reload 36 278528 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<6, load3 i 20 = reload 36 278528 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact branchStamp3At3.down
  · exact branchStamp3At4.down
  · exact joined3At5.down
theorem available3 : Inventory 36 278528 6 (series plan37 Q37.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 36 278528 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P37
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 36 278528 3 (series plan37 Q37.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P37
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P37
namespace Astra.P37
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 36 278528 6 1139875 1542286 0 (series plan37 Q37.g 2) (series plan37 Q37.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=36) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=36) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=36) (s:=2) z5R2.property)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P37
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P37
namespace Astra.P37
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 36 278528 4 482557 884969 0 (series plan37 Q37.g 3) (series plan37 Q37.g 3) raw6 := by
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
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P37
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P37
namespace Astra.P37
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 36 278528 8 1797193 2199603 1 (series plan37 Q37.g 2) (series plan37 Q37.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=36) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=36) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=36) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=36) (s:=4) z4R4.property)
    · exact Or.inl (accepted (r:=route4R5) z4R5.property pass4R5.down)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)

theorem available4 : Inventory 36 278528 1 (series plan37 Q37.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P37
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P37
namespace Astra.P37
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 36 278528 1 0 227652 0 (series plan37 Q37.g 3) (series plan37 Q37.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P37
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<11, heads 36 278528 20 278528 (load1 i 20)=initialValues i := by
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
theorem response1 : Responds 36 657317 4426464 4828871 (series plan37 Q37.g 1) (steps 1) := by
  refine initialRows (n:=11) (m:=278528) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan37 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 24*(657317+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 36 1314634 4426463 4828871 (series plan37 Q37.g 2) (steps 2) := by
  have bits : ∀ s : Fin 13, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4426463) (e:=4828871) (b:=1314634) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 36 1971951 4426462 4828871 (series plan37 Q37.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 11, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 11, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 36 (partField 278528 7 false (series plan37 Q37.g 1)) (series plan37 Q37.g 2)) (a:=4426462) (e:=4828871) (b:=1971951) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 36 (partField 278528 7 true (series plan37 Q37.g 1)) (series plan37 Q37.g 2)) (a:=4426462) (e:=4828871) (b:=1971951) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 278528 7 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=4426462) (e:=4828871) (b:=1971951) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=4426462) (e:=4828871) (b:=1971951) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 36 2629268 4426461 4828871 (series plan37 Q37.g 4) (steps 4) := by
  have bits : ∀ s : Fin 8, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4426461) (e:=4828871) (b:=2629268) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 36 3286585 4426460 4828871 (series plan37 Q37.g 5) (steps 5) := by
  have bits : ∀ s : Fin 6, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4426460) (e:=4828871) (b:=3286585) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 36 3943902 4426459 4828871 (series plan37 Q37.g 6) (steps 6) := by
  have bits : ∀ s : Fin 4, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4426459) (e:=4828871) (b:=3943902) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 36 4601219 4426458 4828871 (series plan37 Q37.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4426458) (e:=4828871) (b:=4601219) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 36 (k*657317) (4426465-k) 4828871 (series plan37 Q37.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P37
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨36,24,146,Q37.budget a,boundary⟩
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P37
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461263566849710100, 461233231438538580⟩ ⟨-804534582607931700, 804475605205250580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 4544959 109755 96 0x40000170a4004000013814004000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804534582607931700, 804475605205250580⟩ ⟨-1282167011432104980, 1282045321923880500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 4654714 67757 96 0x3c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400001312400 ⟨-1282167011432104980, 1282045321923880500⟩ ⟨-1671491504452615020, 1671300819409026540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 4722471 58669 96 0x139800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000163e00164c00143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d4004000013c4 ⟨-1671491504452615020, 1671300819409026540⟩ ⟨-2070631372168015020, 2070352772199641580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 4781140 47714 96 0x1002104208310600141e0012c42c300142d00121a21a0012d00011f440040000144e0014560012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392391 ⟨-2070631372168015020, 2070352772199641580⟩ ⟨-2433994577971659360, 2433623300166077460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 4828854 17 6 0x1001001002004008 ⟨-2433994577971659360, 2433623300166077460⟩ ⟨-2434131898324431060, 2433756020209524780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 4426465 4828871) :=
  ⟨finishTrace ⟨-461263566849710100, 461233231438538580⟩ (by decide +kernel)
    (Trail.add (Trail.add c0t0.down (Trail.add c0t1.down c0t2.down)) (Trail.add c0t3.down (Trail.add c0t4.down c0t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 2) steps 1 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461270783412512220, 461243236670931120⟩ ⟨-804550130993661360, 804491392177606140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 2) steps 1 4544959 108731 96 0x170a4004000013818000017c60013ec0013f540040040040000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804550130993661360, 804491392177606140⟩ ⟨-1276851958254105240, 1276728766871751060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 2) steps 1 4653690 67818 96 0x138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400001312400400 ⟨-1276851958254105240, 1276728766871751060⟩ ⟨-1665381725981722140, 1665194284811122800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 2) steps 1 4721508 57320 96 0x13a73a70013af0012c82c80012ce2cd0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000163e00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d4004000013c43c3 ⟨-1665381725981722140, 1665194284811122800⟩ ⟨-2053895872511449260, 2053622234594697060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 2) steps 1 4778828 49780 96 0x10600141e0012c42c300142d0014340012d00011f440040000144e00122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e40040000144040040000138900139239100139800156e ⟨-2053895872511449260, 2053622234594697060⟩ ⟨-2432049197966138100, 2431673006738408580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 2) steps 1 4828608 263 10 0x1001001002004008010021042083 ⟨-2432049197966138100, 2431673006738408580⟩ ⟨-2434134664387602120, 2433758114994667020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 2) steps 1 4426465 4828871) :=
  ⟨finishTrace ⟨-461270783412512220, 461243236670931120⟩ (by decide +kernel)
    (Trail.add (Trail.add c1t0.down (Trail.add c1t1.down c1t2.down)) (Trail.add c1t3.down (Trail.add c1t4.down c1t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 4) steps 2 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461273913501813300, 461244859032501180⟩ ⟨-804546606879414000, 804486295133400180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 4) steps 2 4544959 111565 96 0x31280000170a8000013814004000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804546606879414000, 804486295133400180⟩ ⟨-1291627998310482000, 1291503193011520860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 4) steps 2 4656524 66912 96 0x13c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400001 ⟨-1291627998310482000, 1291503193011520860⟩ ⟨-1677647854480667580, 1677450679224974220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 4) steps 2 4723436 57704 96 0x139800156e0013a73a70013af0012c82c800159b0013c73c600118e4004000013e03df0011ce4004000013f93f900160500140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d400400 ⟨-1677647854480667580, 1677450679224974220⟩ ⟨-2070643332644347440, 2070359839913987160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 4) steps 2 4781140 47714 96 0x1002104208310600120f20f0012c42c300142d0014340012d00011f440040000144e0014560012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392391 ⟨-2070643332644347440, 2070359839913987160⟩ ⟨-2433988598134943640, 2433604541259493140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 4) steps 2 4828854 17 6 0x1001001002004008 ⟨-2433988598134943640, 2433604541259493140⟩ ⟨-2434121015519493300, 2433742696650869520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 4) steps 2 4426465 4828871) :=
  ⟨finishTrace ⟨-461273913501813300, 461244859032501180⟩ (by decide +kernel)
    (Trail.add (Trail.add c2t0.down (Trail.add c2t1.down c2t2.down)) (Trail.add c2t3.down (Trail.add c2t4.down c2t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 8) steps 3 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461266156123516380, 461236759564900620⟩ ⟨-804531025051589220, 804470810665197480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 8) steps 3 4544959 111566 96 0x131280000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804531025051589220, 804470810665197480⟩ ⟨-1291623119854412940, 1291498633307466780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 8) steps 3 4656525 70077 96 0x145d4004000013c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e480000129c80000172a0012e3800 ⟨-1291623119854412940, 1291498633307466780⟩ ⟨-1697955125583579240, 1697755633491642480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 8) steps 3 4726602 57271 96 0x38900139239100139800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a8 ⟨-1697955125583579240, 1697755633491642480⟩ ⟨-2090463643520579040, 2090182008019430640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 8) steps 3 4783873 44997 96 0x100100200400801002104208310600141e0012c42c300142d0014340012d00011f440040000144e0014560012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001 ⟨-2090463643520579040, 2090182008019430640⟩ ⟨-2434123185442746420, 2433742421776593900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 8) steps 3 4828870 1 1 0x1 ⟨-2434123185442746420, 2433742421776593900⟩ ⟨-2434132249212552840, 2433749035415872020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 8) steps 3 4426465 4828871) :=
  ⟨finishTrace ⟨-461266156123516380, 461236759564900620⟩ (by decide +kernel)
    (Trail.add (Trail.add c3t0.down (Trail.add c3t1.down c3t2.down)) (Trail.add c3t3.down (Trail.add c3t4.down c3t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 16) steps 4 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461264855128278180, 461235309820120920⟩ ⟨-804525516379094160, 804464767530899160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 16) steps 4 4544959 111566 96 0x131280000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804525516379094160, 804464767530899160⟩ ⟨-1291627879164733320, 1291502612215980780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 16) steps 4 4656525 70077 96 0x145d4004000013c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e480000129c80000172a0012e3800 ⟨-1291627879164733320, 1291502612215980780⟩ ⟨-1697961051370981320, 1697764376166151860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 16) steps 4 4726602 56365 96 0x39239100139800156e0013a73a70013af0012c82c80012ce2cd0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a8 ⟨-1697961051370981320, 1697764376166151860⟩ ⟨-2083895407156060680, 2083613220024057960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 16) steps 4 4782967 45895 96 0x801002104208310600120f20f0012c42c300142d0014340012d00011f44004000012272270014560012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001 ⟨-2083895407156060680, 2083613220024057960⟩ ⟨-2434066081245826440, 2433692021755182720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 16) steps 4 4828862 9 5 0x1001001002004 ⟨-2434066081245826440, 2433692021755182720⟩ ⟨-2434141932742225020, 2433757681577451180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 16) steps 4 4426465 4828871) :=
  ⟨finishTrace ⟨-461264855128278180, 461235309820120920⟩ (by decide +kernel)
    (Trail.add (Trail.add c4t0.down (Trail.add c4t1.down c4t2.down)) (Trail.add c4t3.down (Trail.add c4t4.down c4t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 32) steps 5 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461267403286875360, 461238785676055380⟩ ⟨-804539472577901340, 804478433583188280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 32) steps 5 4544959 111566 96 0x131280000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804539472577901340, 804478433583188280⟩ ⟨-1291629282142164000, 1291504171724076240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 32) steps 5 4656525 70076 96 0x45d4004000013c43c300171840040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3800 ⟨-1291629282142164000, 1291504171724076240⟩ ⟨-1697956104078361260, 1697761253402591580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 32) steps 5 4726601 54539 96 0x13980012b72b70013a73a70013af0012c82c80012ce2cd0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a8001 ⟨-1697956104078361260, 1697761253402591580⟩ ⟨-2070640749984474360, 2070369186319662480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 32) steps 5 4781140 43126 96 0x21a0012d00011f420020020020000122722700122b22b0012e80012ed2ec0011d91d91d91d80012fc2fb0013000011ce1ce1ce1cd20020020020000131500118c00131a0012fb20020020020000132b00119600133100134b20020020020000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392391 ⟨-2070640749984474360, 2070369186319662480⟩ ⟨-2397708688395034560, 2397344147113079220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t5 := traceStep (rowOf 32) steps 5 4824266 4605 22 0x100100100200400801002104208310600120f20f0012c42c300121721600121a ⟨-2397708688395034560, 2397344147113079220⟩ ⟨-2434163083210094040, 2433780806394807660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 32) steps 5 4426465 4828871) :=
  ⟨finishTrace ⟨-461267403286875360, 461238785676055380⟩ (by decide +kernel)
    (Trail.add (Trail.add c5t0.down (Trail.add c5t1.down c5t2.down)) (Trail.add c5t3.down (Trail.add c5t4.down c5t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 27) steps 6 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461265860236265700, 461236865249074740⟩ ⟨-804542096918757540, 804480588319167900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 27) steps 6 4544959 110779 96 0x40040000170a4004000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804542096918757540, 804480588319167900⟩ ⟨-1287507810240147720, 1287384359584739220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 27) steps 6 4655738 67698 96 0x13c43c300171840040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400001312 ⟨-1287507810240147720, 1287384359584739220⟩ ⟨-1677641381791714500, 1677452434577952480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 27) steps 6 4723436 57704 96 0x139800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d400400 ⟨-1677641381791714500, 1677452434577952480⟩ ⟨-2070628640017935900, 2070347871282024600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 27) steps 6 4781140 47468 96 0x10600120f20f0012c42c300121721600121a21a0012d00011f440040000122722700122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392391 ⟨-2070628640017935900, 2070347871282024600⟩ ⟨-2432057266197897660, 2431684031829198720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t5 := traceStep (rowOf 27) steps 6 4828608 263 10 0x1001001002004008010021042083 ⟨-2432057266197897660, 2431684031829198720⟩ ⟨-2434145828498246100, 2433766705395627420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 27) steps 6 4426465 4828871) :=
  ⟨finishTrace ⟨-461265860236265700, 461236865249074740⟩ (by decide +kernel)
    (Trail.add (Trail.add c6t0.down (Trail.add c6t1.down c6t2.down)) (Trail.add c6t3.down (Trail.add c6t4.down c6t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 17) steps 7 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461272849661433600, 461244206045760480⟩ ⟨-804536486233664520, 804473683425466740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 17) steps 7 4544959 109755 96 0x40000170a4004000013818000017c60013ec0013f580040040000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804536486233664520, 804473683425466740⟩ ⟨-1282164824487593340, 1282040321807230440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 17) steps 7 4654714 67757 96 0x3c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400001312400 ⟨-1282164824487593340, 1282040321807230440⟩ ⟨-1671497991474609060, 1671302815874997480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 17) steps 7 4722471 56357 96 0x13a73a70013af0012c82c80012ce2cd0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d4004000013c4 ⟨-1671497991474609060, 1671302815874997480⟩ ⟨-2053929504521483820, 2053653000436114140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 17) steps 7 4778828 47047 96 0x121721600121a21a0012d00011f420020020020000122722700122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e4004000014404004000013890013923910013980012b72b7 ⟨-2053929504521483820, 2053653000436114140⟩ ⟨-2410419976826027880, 2410042869280214280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t5 := traceStep (rowOf 17) steps 7 4825875 2996 17 0x100100100200400801002104208310600120f20f0012c42c3 ⟨-2410419976826027880, 2410042869280214280⟩ ⟨-2434142931239759040, 2433761049892910640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 17) steps 7 4426465 4828871) :=
  ⟨finishTrace ⟨-461272849661433600, 461244206045760480⟩ (by decide +kernel)
    (Trail.add (Trail.add c7t0.down (Trail.add c7t1.down c7t2.down)) (Trail.add c7t3.down (Trail.add c7t4.down c7t5.down)))⟩
end
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P37
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 34) steps 8 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461267877415500120, 461237794843959420⟩ ⟨-804529712485395120, 804470116591797180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 34) steps 8 4544959 111566 96 0x131280000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804529712485395120, 804470116591797180⟩ ⟨-1291632450702188700, 1291506141406248180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 34) steps 8 4656525 68959 96 0x4004000013c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3800 ⟨-1291632450702188700, 1291506141406248180⟩ ⟨-1690748357206555920, 1690554834000249420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 34) steps 8 4725484 57484 96 0x139239100139800156e0013a73a70013af0012c82c800159b0013c73c600118e4004000013e03df0011ce4004000013f93f900160500140a00144840040000121000163e00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d ⟨-1690748357206555920, 1690554834000249420⟩ ⟨-2083883098073295960, 2083600434755988540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 34) steps 8 4782968 45886 96 0x1002104208310600120f20f0012c42c300121721600121a21a0012d00011f440040000144e00122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389 ⟨-2083883098073295960, 2083600434755988540⟩ ⟨-2434006587062483580, 2433630127490163420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t5 := traceStep (rowOf 34) steps 8 4828854 17 6 0x1001001002004008 ⟨-2434006587062483580, 2433630127490163420⟩ ⟨-2434142881191938700, 2433763245036631620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 34) steps 8 4426465 4828871) :=
  ⟨finishTrace ⟨-461267877415500120, 461237794843959420⟩ (by decide +kernel)
    (Trail.add (Trail.add c8t0.down (Trail.add c8t1.down c8t2.down)) (Trail.add c8t3.down (Trail.add c8t4.down c8t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 31) steps 9 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461268198748717080, 461239423145080440⟩ ⟨-804533457690004560, 804471994912469940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 31) steps 9 4544959 110779 96 0x40040000170a4004000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804533457690004560, 804471994912469940⟩ ⟨-1287489314071797900, 1287362893127356500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 31) steps 9 4655738 67697 96 0x3c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400001312 ⟨-1287489314071797900, 1287362893127356500⟩ ⟨-1677618537990559500, 1677429719793452520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 31) steps 9 4723435 58618 96 0x39100139800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900160500140a00144840040000121000163e00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d400400001 ⟨-1677618537990559500, 1677429719793452520⟩ ⟨-2077238541100928100, 2076960888577459080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 31) steps 9 4782053 46293 96 0x120f20f0012c42c300121721600121a21a0012d00011f420020020020000122722700122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392 ⟨-2077238541100928100, 2076960888577459080⟩ ⟨-2429959157484707940, 2429583727764301500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 31) steps 9 4828346 525 11 0x1001001002004008010021042083106 ⟨-2429959157484707940, 2429583727764301500⟩ ⟨-2434114614883449120, 2433739097818107240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 31) steps 9 4426465 4828871) :=
  ⟨finishTrace ⟨-461268198748717080, 461239423145080440⟩ (by decide +kernel)
    (Trail.add (Trail.add c9t0.down (Trail.add c9t1.down c9t2.down)) (Trail.add c9t3.down (Trail.add c9t4.down c9t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t0 := traceStep (rowOf 25) steps 10 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461273356135741800, 461244240292224480⟩ ⟨-804542599866722640, 804482087708934600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t1 := traceStep (rowOf 25) steps 10 4544959 111566 96 0x131280000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804542599866722640, 804482087708934600⟩ ⟨-1291626752699020920, 1291500605750870760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t2 := traceStep (rowOf 25) steps 10 4656525 70077 96 0x145d4004000013c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e480000129c80000172a0012e3800 ⟨-1291626752699020920, 1291500605750870760⟩ ⟨-1697972510460726780, 1697776643258875620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t3 := traceStep (rowOf 25) steps 10 4726602 55451 96 0x3910013980012b72b70013a73a70013af0012c82c80012ce2cd0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a8 ⟨-1697972510460726780, 1697776643258875620⟩ ⟨-2077280071218495780, 2076989221118917980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t4 := traceStep (rowOf 25) steps 10 4782053 38404 96 0x22722700122b22b0012e80012ed2ec0011d91d91d91d80012fc2fb00130000139c39b20020020020000131500118c00118d18d0012fb2002002002000011961950011960013310011a61a520020020020000102f2002002002000011a500134e0011a800105d2002002002000011af00123220020020020000109e200200200200001220220200200400001389001392 ⟨-2077280071218495780, 2076989221118917980⟩ ⟨-2367728927891893020, 2367372878936136960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t5 := traceStep (rowOf 25) steps 10 4820457 8414 34 0x100100100200400801002104208310600120f20f00116216216216100121721600121a21a0012d00011f4200200200200001 ⟨-2367728927891893020, 2367372878936136960⟩ ⟨-2434158931343190240, 2433777605659317120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done10 : PLift (Completed (rowOf 25) steps 10 4426465 4828871) :=
  ⟨finishTrace ⟨-461273356135741800, 461244240292224480⟩ (by decide +kernel)
    (Trail.add (Trail.add c10t0.down (Trail.add c10t1.down c10t2.down)) (Trail.add c10t3.down (Trail.add c10t4.down c10t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t0 := traceStep (rowOf 13) steps 11 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461255794147309980, 461227901625276240⟩ ⟨-804528264340887240, 804465494028922320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t1 := traceStep (rowOf 13) steps 11 4544959 111566 96 0x131280000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804528264340887240, 804465494028922320⟩ ⟨-1291626318234209580, 1291502033145595320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t2 := traceStep (rowOf 13) steps 11 4656525 71013 96 0x3a800145d4004000013c43c300171840040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c8000016d70015e440040000129c80000172a0012e3800 ⟨-1291626318234209580, 1291502033145595320⟩ ⟨-1703989097623221780, 1703795244198663840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t3 := traceStep (rowOf 13) steps 11 4727538 55429 96 0x3923910013980012b72b70013a73a70013af0012c82c80012ce2cd0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a8 ⟨-1703989097623221780, 1703795244198663840⟩ ⟨-2083875109342563180, 2083598293766075520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t4 := traceStep (rowOf 13) steps 11 4782967 45641 96 0x10600120f20f0012c42c300121721600121a21a0012d00011f420020020020000122722700122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001 ⟨-2083875109342563180, 2083598293766075520⟩ ⟨-2432023457714730600, 2431648527922607700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t5 := traceStep (rowOf 13) steps 11 4828608 263 10 0x1001001002004008010021042083 ⟨-2432023457714730600, 2431648527922607700⟩ ⟨-2434108788282301200, 2433728202938348400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done11 : PLift (Completed (rowOf 13) steps 11 4426465 4828871) :=
  ⟨finishTrace ⟨-461255794147309980, 461227901625276240⟩ (by decide +kernel)
    (Trail.add (Trail.add c11t0.down (Trail.add c11t1.down c11t2.down)) (Trail.add c11t3.down (Trail.add c11t4.down c11t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t0 := traceStep (rowOf 26) steps 12 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461259683495495220, 461231289926754900⟩ ⟨-804538419861983940, 804475321171341120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t1 := traceStep (rowOf 26) steps 12 4544959 108731 96 0x170a4004000013818000017c60013ec0013f540040040040000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804538419861983940, 804475321171341120⟩ ⟨-1276848953163904680, 1276727337098775240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t2 := traceStep (rowOf 26) steps 12 4653690 67818 96 0x138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400001312400400 ⟨-1276848953163904680, 1276727337098775240⟩ ⟨-1665388183626542340, 1665197087766936780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t3 := traceStep (rowOf 26) steps 12 4721508 57319 96 0x3a73a70013af0012c82c80012ce2cd0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d4004000013c43c3 ⟨-1665388183626542340, 1665197087766936780⟩ ⟨-2053909450477029180, 2053637213541193140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t4 := traceStep (rowOf 26) steps 12 4778827 47047 96 0x21721600121a21a0012d00011f420020020020000122722700122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b20020040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e40040000144040040000138900139239100139800156e001 ⟨-2053909450477029180, 2053637213541193140⟩ ⟨-2410416411039510300, 2410042613483478540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t5 := traceStep (rowOf 26) steps 12 4825874 2997 18 0x100100100200400801002104208310600120f20f0012c42c3001 ⟨-2410416411039510300, 2410042613483478540⟩ ⟨-2434150468809575880, 2433778139879745120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done12 : PLift (Completed (rowOf 26) steps 12 4426465 4828871) :=
  ⟨finishTrace ⟨-461259683495495220, 461231289926754900⟩ (by decide +kernel)
    (Trail.add (Trail.add c12t0.down (Trail.add c12t1.down c12t2.down)) (Trail.add c12t3.down (Trail.add c12t4.down c12t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t0 := traceStep (rowOf 15) steps 13 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461266494313036020, 461237053121812800⟩ ⟨-804551711877194400, 804491486043344400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t1 := traceStep (rowOf 15) steps 13 4544959 104879 96 0x3814004000013e33e30013ec0013f540040040040000144340040000157f4004004004008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804551711877194400, 804491486043344400⟩ ⟨-1257005202804739080, 1256884901584365480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t2 := traceStep (rowOf 15) steps 13 4649838 67805 96 0x40040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e340040000131240040000170a400400001 ⟨-1257005202804739080, 1256884901584365480⟩ ⟨-1641038669842712280, 1640850191412669720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t3 := traceStep (rowOf 15) steps 13 4717643 60249 96 0x3a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900160500140a00144840040000121000131f31f00164c00143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d4004000013c43c300138c38c400400 ⟨-1641038669842712280, 1640850191412669720⟩ ⟨-2047148490914033220, 2046876399341702880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t4 := traceStep (rowOf 15) steps 13 4777892 47982 96 0x21721600121a21a0012d00011f420020020020000122722700122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e40040000144040040000138900139239100139800156e0013a7 ⟨-2047148490914033220, 2046876399341702880⟩ ⟨-2410373655577829760, 2410003905718611300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t5 := traceStep (rowOf 15) steps 13 4825874 2997 18 0x100100100200400801002104208310600120f20f0012c42c3001 ⟨-2410373655577829760, 2410003905718611300⟩ ⟨-2434110314331921540, 2433732900934509720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done13 : PLift (Completed (rowOf 15) steps 13 4426465 4828871) :=
  ⟨finishTrace ⟨-461266494313036020, 461237053121812800⟩ (by decide +kernel)
    (Trail.add (Trail.add c13t0.down (Trail.add c13t1.down c13t2.down)) (Trail.add c13t3.down (Trail.add c13t4.down c13t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t0 := traceStep (rowOf 30) steps 14 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461267754217485600, 461240056884770520⟩ ⟨-804531526446269580, 804470554246691640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t1 := traceStep (rowOf 30) steps 14 4544959 111565 96 0x31280000170a4004000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804531526446269580, 804470554246691640⟩ ⟨-1291626970984156800, 1291502269368170580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t2 := traceStep (rowOf 30) steps 14 4656524 67936 96 0x4000013c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3800001 ⟨-1291626970984156800, 1291502269368170580⟩ ⟨-1684177706790838560, 1683985760811818940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t3 := traceStep (rowOf 30) steps 14 4724460 59413 96 0x38900139239100139800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900160500140a00144840040000121000163e00164c00143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d400 ⟨-1684177706790838560, 1683985760811818940⟩ ⟨-2090477743608384900, 2090193273039655140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t4 := traceStep (rowOf 30) steps 14 4783873 44981 96 0x1002104208310600120f20f0012c42c300121721600121a21a0012d00011f440040000122722700122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001 ⟨-2090477743608384900, 2090193273039655140⟩ ⟨-2433975999481297740, 2433595465350196560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t5 := traceStep (rowOf 30) steps 14 4828854 17 6 0x1001001002004008 ⟨-2433975999481297740, 2433595465350196560⟩ ⟨-2434107935178465420, 2433732338976907080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done14 : PLift (Completed (rowOf 30) steps 14 4426465 4828871) :=
  ⟨finishTrace ⟨-461267754217485600, 461240056884770520⟩ (by decide +kernel)
    (Trail.add (Trail.add c14t0.down (Trail.add c14t1.down c14t2.down)) (Trail.add c14t3.down (Trail.add c14t4.down c14t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t0 := traceStep (rowOf 23) steps 15 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461273465758533960, 461244838886531700⟩ ⟨-804543787837649160, 804482540742403320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t1 := traceStep (rowOf 23) steps 15 4544959 110779 96 0x80000170a4004000013814004000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804543787837649160, 804482540742403320⟩ ⟨-1287498798725375040, 1287373719236169600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t2 := traceStep (rowOf 23) steps 15 4655738 67698 96 0x13c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3800001312 ⟨-1287498798725375040, 1287373719236169600⟩ ⟨-1677651697664420100, 1677460865752301700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t3 := traceStep (rowOf 23) steps 15 4723436 56783 96 0x156e0013a73a70013af0012c82c80012ce2cd0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d400400 ⟨-1677651697664420100, 1677460865752301700⟩ ⟨-2063976484392627000, 2063700467436609960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t4 := traceStep (rowOf 23) steps 15 4780219 47072 96 0x12c42c300121721600121a21a0012d00011f420020020020000122722700122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392391001398 ⟨-2063976484392627000, 2063700467436609960⟩ ⟨-2421627669212716020, 2421253819524094380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t5 := traceStep (rowOf 23) steps 15 4827291 1580 14 0x100100100200400801002104208310600120f20f ⟨-2421627669212716020, 2421253819524094380⟩ ⟨-2434150010127472140, 2433765899805567180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done15 : PLift (Completed (rowOf 23) steps 15 4426465 4828871) :=
  ⟨finishTrace ⟨-461273465758533960, 461244838886531700⟩ (by decide +kernel)
    (Trail.add (Trail.add c15t0.down (Trail.add c15t1.down c15t2.down)) (Trail.add c15t3.down (Trail.add c15t4.down c15t5.down)))⟩
end
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P37
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t0 := traceStep (rowOf 9) steps 16 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461262962748141960, 461235094378004940⟩ ⟨-804536336030293860, 804475209191289300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t1 := traceStep (rowOf 9) steps 16 4544959 111565 96 0x31240040000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804536336030293860, 804475209191289300⟩ ⟨-1291614155951179200, 1291488849970906440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t2 := traceStep (rowOf 9) steps 16 4656524 66912 96 0x13c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400001 ⟨-1291614155951179200, 1291488849970906440⟩ ⟨-1677634056779101260, 1677438471531614400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t3 := traceStep (rowOf 9) steps 16 4723436 56782 96 0x2b72b70013a73a70013af0012c82c80012ce2cd0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d400400 ⟨-1677634056779101260, 1677438471531614400⟩ ⟨-2063945245808193720, 2063665649291581860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t4 := traceStep (rowOf 9) steps 16 4780218 47072 96 0x2c42c300121721600121a21a0012d00011f420020020020000122722700122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392391001398001 ⟨-2063945245808193720, 2063665649291581860⟩ ⟨-2421586734925452360, 2421209811824650140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t5 := traceStep (rowOf 9) steps 16 4827290 1581 15 0x100100100200400801002104208310600120f20f001 ⟨-2421586734925452360, 2421209811824650140⟩ ⟨-2434118908108485360, 2433736870585228320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done16 : PLift (Completed (rowOf 9) steps 16 4426465 4828871) :=
  ⟨finishTrace ⟨-461262962748141960, 461235094378004940⟩ (by decide +kernel)
    (Trail.add (Trail.add c16t0.down (Trail.add c16t1.down c16t2.down)) (Trail.add c16t3.down (Trail.add c16t4.down c16t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t0 := traceStep (rowOf 18) steps 17 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461272820370890220, 461243003651887380⟩ ⟨-804538501618613160, 804477363362667960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t1 := traceStep (rowOf 18) steps 17 4544959 111566 96 0x131280000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804538501618613160, 804477363362667960⟩ ⟨-1291625356759919580, 1291501589926973880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t2 := traceStep (rowOf 18) steps 17 4656525 70076 96 0x45d4004000013c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c80000172a0012e3800 ⟨-1291625356759919580, 1291501589926973880⟩ ⟨-1697979020218041120, 1697784105988332180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t3 := traceStep (rowOf 18) steps 17 4726601 55452 96 0x39100139800156e0013a73a70013af0012c82c80012ce2cd0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a8001 ⟨-1697979020218041120, 1697784105988332180⟩ ⟨-2077247140804051440, 2076969313569719520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t4 := traceStep (rowOf 18) steps 17 4782053 46801 96 0x1002104208310600120f20f0012c42c300142d00121a21a0012d00011f440040000144e0014560012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392 ⟨-2077247140804051440, 2076969313569719520⟩ ⟨-2434000740746616720, 2433623897738861940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t5 := traceStep (rowOf 18) steps 17 4828854 17 6 0x1001001002004008 ⟨-2434000740746616720, 2433623897738861940⟩ ⟨-2434136731674280080, 2433758218974130440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done17 : PLift (Completed (rowOf 18) steps 17 4426465 4828871) :=
  ⟨finishTrace ⟨-461272820370890220, 461243003651887380⟩ (by decide +kernel)
    (Trail.add (Trail.add c17t0.down (Trail.add c17t1.down c17t2.down)) (Trail.add c17t3.down (Trail.add c17t4.down c17t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t0 := traceStep (rowOf 36) steps 18 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461271096949933620, 461241079469297820⟩ ⟨-804539757113037960, 804480044795440440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t1 := traceStep (rowOf 36) steps 18 4544959 111566 96 0x131280000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804539757113037960, 804480044795440440⟩ ⟨-1291619250303021780, 1291497163424208720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t2 := traceStep (rowOf 36) steps 18 4656525 68959 96 0x4004000013c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c8000016d70015e440040000129c40040000172a0012e3400400 ⟨-1291619250303021780, 1291497163424208720⟩ ⟨-1690737161838389280, 1690544037601383300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t3 := traceStep (rowOf 36) steps 18 4725484 58389 96 0x38900139239100139800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900160500140a00144840040000121000163e00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d ⟨-1690737161838389280, 1690544037601383300⟩ ⟨-2090472359734125360, 2090191238481944640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t4 := traceStep (rowOf 36) steps 18 4783873 44997 96 0x100100200400801002104208310600141e0012c42c300142d0014340012d00011f440040000144e0014560012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001 ⟨-2090472359734125360, 2090191238481944640⟩ ⟨-2434120988282298840, 2433742039694843640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t5 := traceStep (rowOf 36) steps 18 4828870 1 1 0x1 ⟨-2434120988282298840, 2433742039694843640⟩ ⟨-2434131692804081760, 2433746951739274920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done18 : PLift (Completed (rowOf 36) steps 18 4426465 4828871) :=
  ⟨finishTrace ⟨-461271096949933620, 461241079469297820⟩ (by decide +kernel)
    (Trail.add (Trail.add c18t0.down (Trail.add c18t1.down c18t2.down)) (Trail.add c18t3.down (Trail.add c18t4.down c18t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t0 := traceStep (rowOf 35) steps 19 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461265303138318000, 461236895615137320⟩ ⟨-804539636206762260, 804477993986541840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t1 := traceStep (rowOf 35) steps 19 4544959 111566 96 0x131280000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804539636206762260, 804477993986541840⟩ ⟨-1291619979142464300, 1291498439888217540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t2 := traceStep (rowOf 35) steps 19 4656525 67935 96 0x4000013c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400 ⟨-1291619979142464300, 1291498439888217540⟩ ⟨-1684166807071799400, 1683974484095993460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t3 := traceStep (rowOf 35) steps 19 4724460 57593 96 0x39100139800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d400 ⟨-1684166807071799400, 1683974484095993460⟩ ⟨-2077235643602927640, 2076955470479909040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t4 := traceStep (rowOf 35) steps 19 4782053 46752 96 0x4208310600120f20f0012c42c300121721600121a21a0012d00011f44004000012272270014560012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392 ⟨-2077235643602927640, 2076955470479909040⟩ ⟨-2433624362292300240, 2433245697371939100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t5 := traceStep (rowOf 35) steps 19 4828805 66 8 0x1001001002004008010021 ⟨-2433624362292300240, 2433245697371939100⟩ ⟨-2434146804819855300, 2433769127727290220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done19 : PLift (Completed (rowOf 35) steps 19 4426465 4828871) :=
  ⟨finishTrace ⟨-461265303138318000, 461236895615137320⟩ (by decide +kernel)
    (Trail.add (Trail.add c19t0.down (Trail.add c19t1.down c19t2.down)) (Trail.add c19t3.down (Trail.add c19t4.down c19t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t0 := traceStep (rowOf 33) steps 20 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461266814679265980, 461237425556414220⟩ ⟨-804541645082222880, 804479945602547340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t1 := traceStep (rowOf 33) steps 20 4544959 111566 96 0x131280000170a8000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804541645082222880, 804479945602547340⟩ ⟨-1291622538549674940, 1291499863000436880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t2 := traceStep (rowOf 33) steps 20 4656525 70077 96 0x145d4004000013c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e480000129c80000172a0012e3800 ⟨-1291622538549674940, 1291499863000436880⟩ ⟨-1697958648730819440, 1697764105714557720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t3 := traceStep (rowOf 33) steps 20 4726602 58296 96 0x40000138900139239100139800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900160500140a00144840040000121000163e00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a8 ⟨-1697958648730819440, 1697764105714557720⟩ ⟨-2097929441261887800, 2097641456536933860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t4 := traceStep (rowOf 33) steps 20 4784898 43907 96 0x4208310600120f20f0012c42c300121721600121a21a0012d00011f420020020020000122722700122b22b0012e80012ed2ec0011d91d93b10012fc2fb00130000139c39b20020040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400 ⟨-2097929441261887800, 2097641456536933860⟩ ⟨-2433618483362950380, 2433240700807756140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t5 := traceStep (rowOf 33) steps 20 4828805 66 8 0x1001001002004008010021 ⟨-2433618483362950380, 2433240700807756140⟩ ⟨-2434141756404873480, 2433764105813221020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done20 : PLift (Completed (rowOf 33) steps 20 4426465 4828871) :=
  ⟨finishTrace ⟨-461266814679265980, 461237425556414220⟩ (by decide +kernel)
    (Trail.add (Trail.add c20t0.down (Trail.add c20t1.down c20t2.down)) (Trail.add c20t3.down (Trail.add c20t4.down c20t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t0 := traceStep (rowOf 29) steps 21 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461266098000778140, 461238110657779140⟩ ⟨-804540770287145220, 804479299862701680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t1 := traceStep (rowOf 29) steps 21 4544959 109755 96 0x40000170a4004000013814004000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804540770287145220, 804479299862701680⟩ ⟨-1282159133977285620, 1282036482586033020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t2 := traceStep (rowOf 29) steps 21 4654714 68722 96 0x13c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e480000129c80000172a0012e3400400001312400 ⟨-1282159133977285620, 1282036482586033020⟩ ⟨-1677662670091339680, 1677468709636790700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t3 := traceStep (rowOf 29) steps 21 4723436 57704 96 0x139800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d400400 ⟨-1677662670091339680, 1677468709636790700⟩ ⟨-2070645166909026960, 2070365972447166240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t4 := traceStep (rowOf 29) steps 21 4781140 47665 96 0x4208310600141e0012c42c300121721600121a21a0012d00011f440040000144e00122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392391 ⟨-2070645166909026960, 2070365972447166240⟩ ⟨-2433606190378749120, 2433228160275396120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t5 := traceStep (rowOf 29) steps 21 4828805 66 8 0x1001001002004008010021 ⟨-2433606190378749120, 2433228160275396120⟩ ⟨-2434130979449010240, 2433752736513848820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done21 : PLift (Completed (rowOf 29) steps 21 4426465 4828871) :=
  ⟨finishTrace ⟨-461266098000778140, 461238110657779140⟩ (by decide +kernel)
    (Trail.add (Trail.add c21t0.down (Trail.add c21t1.down c21t2.down)) (Trail.add c21t3.down (Trail.add c21t4.down c21t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t0 := traceStep (rowOf 21) steps 22 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461276386225301220, 461247566003146020⟩ ⟨-804543985444080840, 804481615924847700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t1 := traceStep (rowOf 21) steps 22 4544959 109755 96 0x40000170a4004000013818000017c60013ec0013f580080000144340040000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804543985444080840, 804481615924847700⟩ ⟨-1282162825828495380, 1282040262434656200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t2 := traceStep (rowOf 21) steps 22 4654714 67757 96 0x3c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400001312400 ⟨-1282162825828495380, 1282040262434656200⟩ ⟨-1671491083618731900, 1671298903036741020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t3 := traceStep (rowOf 21) steps 22 4722471 58668 96 0x39800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900130330200140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a4004000012350014700016b600136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d4004000013c4 ⟨-1671491083618731900, 1671298903036741020⟩ ⟨-2070626718799083480, 2070344992318057980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t4 := traceStep (rowOf 21) steps 22 4781139 47469 96 0x10600120f20f0012c42c300121721600121a21a0012d00011f440040000144e00122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392391001 ⟨-2070626718799083480, 2070344992318057980⟩ ⟨-2432031797456103780, 2431650631550521500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t5 := traceStep (rowOf 21) steps 22 4828608 263 10 0x1001001002004008010021042083 ⟨-2432031797456103780, 2431650631550521500⟩ ⟨-2434117581438057060, 2433734162806743300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done22 : PLift (Completed (rowOf 21) steps 22 4426465 4828871) :=
  ⟨finishTrace ⟨-461276386225301220, 461247566003146020⟩ (by decide +kernel)
    (Trail.add (Trail.add c22t0.down (Trail.add c22t1.down c22t2.down)) (Trail.add c22t3.down (Trail.add c22t4.down c22t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t0 := traceStep (rowOf 5) steps 23 4426465 118494 96 0x60080000171b0014b580080080080000179500174580080000101880080080000108c80080000119980080080000129980080080000111980000176c8008008008008000011e480000169280080080000152a8008000017bb80080080080080080080080080000109a8008008000014a38000012028008008000015628000013651b30d906d03601b00e007003002001 ⟨-461266920837804900, 461238422221807860⟩ ⟨-804535684969957080, 804476625484442400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t1 := traceStep (rowOf 5) steps 23 4544959 110779 96 0x40040000170a4004000013818000017c60013ec0013f580080000144380000157f8008008000010ab80000145f0010d58000017dc8008008000017b48008000014d60011c98000016f280000150e0017658000017c080000101f8008000013c18008008000015af00115a8008000013d28000015fc0014228000015c18008008008000017f88008008008000016e5001 ⟨-804535684969957080, 804476625484442400⟩ ⟨-1287507075678595380, 1287379942990791300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t2 := traceStep (rowOf 5) steps 23 4655738 67697 96 0x3c43c300138c38c40040040040000129d0013f43f340040000101740040000157300130740040000159500134d4004000011514004004004000015df0012f30015f200140e40040000112e40040000163000116440040000132800100640040040040000133f00107c40040040040000157c4004000016d70015e440040000129c40040000172a0012e3400400001312 ⟨-1287507075678595380, 1287379942990791300⟩ ⟨-1677648038595207000, 1677457708646322120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t3 := traceStep (rowOf 5) steps 23 4723435 57705 96 0x139800156e0013a73a70013af00159000159b0013c73c600118e4004000013e03df0011ce4004000013f93f900160500140a00144840040000121000131f31f00132632600143b00121f0012bb40040000151a40040000123500147000135b35b00136436300124500137036f0013783780013ba40040000139139100126400139e39d0013a83a800145d400400001 ⟨-1677648038595207000, 1677457708646322120⟩ ⟨-2070640067402184180, 2070366377101933680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t4 := traceStep (rowOf 5) steps 23 4781140 47665 96 0x4208310600141e0012c42c300142d00121a21a0012d00011f440040000122722700122b22b0012e80012ed2ec0013b23b10012fc2fb00130000139c39b40040000131500118c00131a0012fb40040000132b00119600133100134b40040000102f4004000011a500134e0011a800105d4004000011af00123240040000109e400400001440400400001389001392391 ⟨-2070640067402184180, 2070366377101933680⟩ ⟨-2433604222154434560, 2433227327795357100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t5 := traceStep (rowOf 5) steps 23 4828805 66 8 0x1001001002004008010021 ⟨-2433604222154434560, 2433227327795357100⟩ ⟨-2434129512159352980, 2433749184328251300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done23 : PLift (Completed (rowOf 5) steps 23 4426465 4828871) :=
  ⟨finishTrace ⟨-461266920837804900, 461238422221807860⟩ (by decide +kernel)
    (Trail.add (Trail.add c23t0.down (Trail.add c23t1.down c23t2.down)) (Trail.add c23t3.down (Trail.add c23t4.down c23t5.down)))⟩
end
end Astra.P37
end
