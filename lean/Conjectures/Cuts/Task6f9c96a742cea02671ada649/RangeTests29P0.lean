import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests11P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms29P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows29
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells29P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells29P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells29P2

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P29
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 28 360448 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 28 360448 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 28 360448 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 28 360448 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At8 : PLift (load2 8 20 = reload 28 360448 raw2 8 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 28 360448 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At3 : PLift (load3 3 20 = reload 28 360448 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 28 360448 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 28 360448 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P29

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P29
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan29 Q29.g := by
  refine ⟨?_,rfl,Q29.valid,Q29.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 88 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 28 360448 (shard 360448 0 (series plan29 Q29.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=88) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 28 360448 (shard 360448 0 (series plan29 Q29.g 1)) ∧
    fee1 0 = size 28 360448 (shard 360448 0 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 360448 0 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 88 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 28 360448 (shard 360448 1 (series plan29 Q29.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=88) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 28 360448 (shard 360448 1 (series plan29 Q29.g 1)) ∧
    fee1 1 = size 28 360448 (shard 360448 1 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 360448 1 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 88 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 28 360448 (shard 360448 2 (series plan29 Q29.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=88) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 28 360448 (shard 360448 2 (series plan29 Q29.g 1)) ∧
    fee1 2 = size 28 360448 (shard 360448 2 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 360448 2 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 88 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 28 360448 (shard 360448 3 (series plan29 Q29.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=88) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 28 360448 (shard 360448 3 (series plan29 Q29.g 1)) ∧
    fee1 3 = size 28 360448 (shard 360448 3 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 360448 3 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 88 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 28 360448 (shard 360448 4 (series plan29 Q29.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=88) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 28 360448 (shard 360448 4 (series plan29 Q29.g 1)) ∧
    fee1 4 = size 28 360448 (shard 360448 4 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 360448 4 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 88 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 28 360448 (shard 360448 5 (series plan29 Q29.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=88) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 28 360448 (shard 360448 5 (series plan29 Q29.g 1)) ∧
    fee1 5 = size 28 360448 (shard 360448 5 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 360448 5 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 88 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 28 360448 (shard 360448 6 (series plan29 Q29.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=88) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 28 360448 (shard 360448 6 (series plan29 Q29.g 1)) ∧
    fee1 6 = size 28 360448 (shard 360448 6 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 360448 6 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 88 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 28 360448 (shard 360448 7 (series plan29 Q29.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=88) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 28 360448 (shard 360448 7 (series plan29 Q29.g 1)) ∧
    fee1 7 = size 28 360448 (shard 360448 7 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 360448 7 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 88 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 28 360448 (shard 360448 8 (series plan29 Q29.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=88) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 28 360448 (shard 360448 8 (series plan29 Q29.g 1)) ∧
    fee1 8 = size 28 360448 (shard 360448 8 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 360448 8 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 88 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 28 360448 (shard 360448 9 (series plan29 Q29.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=88) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 28 360448 (shard 360448 9 (series plan29 Q29.g 1)) ∧
    fee1 9 = size 28 360448 (shard 360448 9 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 360448 9 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 88 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 28 360448 (shard 360448 10 (series plan29 Q29.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=88) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 28 360448 (shard 360448 10 (series plan29 Q29.g 1)) ∧
    fee1 10 = size 28 360448 (shard 360448 10 (series plan29 Q29.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 360448 10 (series plan29 Q29.g 1))) (m:=360448) (h:=28) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 360448 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved10.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 28 360448 13 (series plan29 Q29.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=360448) (i:=11) (by decide)
    exact ⟨(past 11 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=360448) (i:=12) (by decide)
    exact ⟨(past 12 (by decide)).trans h.1,h.2⟩
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P29
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 28 360448 7 (series plan29 Q29.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan29 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
  · intro i lt
    interval_cases i
    · exact price0.down
    · exact price1.down
    · exact price2.down
    · exact price3.down
    · exact price4.down
    · exact price5.down
    · exact price6.down
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P29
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
end Astra.P29
namespace Astra.P29
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 28 360448 13 3930732 4439037 11 (series plan29 Q29.g 1) (series plan29 Q29.g 1) raw2 := by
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
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 28 360448 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At2 : PLift (load2 2 20 = reload 28 360448 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At6 : PLift (load2 6 20 = reload 28 360448 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At7 : PLift (load2 7 20 = reload 28 360448 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At9 : PLift (load2 9 20 = reload 28 360448 raw2 9 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At10 : PLift (load2 10 20 = reload 28 360448 raw2 10 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<11, load2 i 20 = reload 28 360448 raw2 i 20 := by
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
theorem available2 : Inventory 28 360448 11 (series plan29 Q29.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 28 360448 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P29
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 28 360448 7 (series plan29 Q29.g 2) book2 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=0) (by decide) bill2C0.property ok2.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=1) (by decide) bill2C1.property ok2.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=2) (by decide) bill2C2.property ok2.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=3) (by decide) bill2C3.property ok2.down.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=4) (by decide) bill2C4.property ok2.down.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=5) (by decide) bill2C5.property ok2.down.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=6) (by decide) bill2C6.property ok2.down.2.2.2.2.2.2
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P29.Half3B1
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
end Astra.P29.Half3B1
namespace Astra.P29.Half3B0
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
end Astra.P29.Half3B0
namespace Astra.P29
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 28 360448 11 3100436 3608742 6
    (partField 360448 7 false (series plan29 Q29.g 1)) (series plan29 Q29.g 2) Half3B0.raw := by
  have l : Inventory 28 360448 11 (series plan29 Q29.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 28 360448 11 (series plan29 Q29.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=28) (s:=6) z3R6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg7) Half3B0.stored7.property Half3B0.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg8) Half3B0.stored8.property Half3B0.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 28 360448 11 3100436 3608742 0
    (partField 360448 7 true (series plan29 Q29.g 1)) (series plan29 Q29.g 2) Half3B1.raw := by
  have l : Inventory 28 360448 11 (series plan29 Q29.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 28 360448 11 (series plan29 Q29.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=28) (s:=6) Half3B1.stored6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg7) Half3B1.stored7.property Half3B1.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg8) Half3B1.stored8.property Half3B1.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 28 360448 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 28 360448 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At4 : PLift (load3 4 20 = reload 28 360448 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<6, load3 i 20 = reload 28 360448 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact joined3At3.down
  · exact branchStamp3At4.down
  · exact joined3At5.down
theorem available3 : Inventory 28 360448 6 (series plan29 Q29.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 28 360448 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P29
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 28 360448 2 (series plan29 Q29.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P29
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P29
namespace Astra.P29
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 28 360448 6 1439844 1948152 0 (series plan29 Q29.g 2) (series plan29 Q29.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=28) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=28) (s:=1) z5R1.property)
    · exact Or.inl (accepted (r:=route5R2) z5R2.property pass5R2.down)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P29
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P29
namespace Astra.P29
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 28 360448 4 609548 1117857 0 (series plan29 Q29.g 3) (series plan29 Q29.g 3) raw6 := by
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
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P29
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P29
namespace Astra.P29
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 28 360448 8 2270140 2778447 1 (series plan29 Q29.g 2) (series plan29 Q29.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=28) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=28) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=28) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=28) (s:=4) z4R4.property)
    · exact Or.inl (accepted (r:=route4R5) z4R5.property pass4R5.down)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)

theorem available4 : Inventory 28 360448 1 (series plan29 Q29.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P29
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P29
namespace Astra.P29
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 28 360448 1 0 287562 0 (series plan29 Q29.g 3) (series plan29 Q29.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P29
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<11, heads 28 360448 20 360448 (load1 i 20)=initialValues i := by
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
theorem response1 : Responds 28 830295 5591323 6099627 (series plan29 Q29.g 1) (steps 1) := by
  refine initialRows (n:=11) (m:=360448) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan29 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 19*(830295+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 28 1660590 5591322 6099627 (series plan29 Q29.g 2) (steps 2) := by
  have bits : ∀ s : Fin 13, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=5591322) (e:=6099627) (b:=1660590) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 28 2490885 5591321 6099627 (series plan29 Q29.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 11, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 11, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 28 (partField 360448 7 false (series plan29 Q29.g 1)) (series plan29 Q29.g 2)) (a:=5591321) (e:=6099627) (b:=2490885) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 28 (partField 360448 7 true (series plan29 Q29.g 1)) (series plan29 Q29.g 2)) (a:=5591321) (e:=6099627) (b:=2490885) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 360448 7 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=5591321) (e:=6099627) (b:=2490885) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=5591321) (e:=6099627) (b:=2490885) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 28 3321180 5591320 6099627 (series plan29 Q29.g 4) (steps 4) := by
  have bits : ∀ s : Fin 8, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=5591320) (e:=6099627) (b:=3321180) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 28 4151475 5591319 6099627 (series plan29 Q29.g 5) (steps 5) := by
  have bits : ∀ s : Fin 6, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=5591319) (e:=6099627) (b:=4151475) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 28 4981770 5591318 6099627 (series plan29 Q29.g 6) (steps 6) := by
  have bits : ∀ s : Fin 4, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=5591318) (e:=6099627) (b:=4981770) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 28 5812065 5591317 6099627 (series plan29 Q29.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=5591317) (e:=6099627) (b:=5812065) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 28 (k*830295) (5591324-k) 6099627 (series plan29 Q29.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P29
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨28,19,160,Q29.budget a,boundary⟩
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P29
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749122231818343320, 749085764562316440⟩ ⟨-1206100096330830960, 1206029685560050680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206100096330830960, 1206029685560050680⟩ ⟨-1849586404827662760, 1849453495862699580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849586404827662760, 1849453495862699580⟩ ⟨-2576853897126071640, 2576629263565091700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 5947933 64274 96 0x13c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417400400400400001239400400 ⟨-2576853897126071640, 2576629263565091700⟩ ⟨-3115792289800504020, 3115482715402673280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 6012207 59951 96 0x1f40013eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b ⟨-3115792289800504020, 3115482715402673280⟩ ⟨-3677745895600168980, 3677320011775032420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 6072158 27469 59 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e4001 ⟨-3677745895600168980, 3677320011775032420⟩ ⟨-3953126641929468780, 3952641534001990200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 5591324 6099627) :=
  ⟨finishTrace ⟨-749122231818343320, 749085764562316440⟩ (by decide +kernel)
    (Trail.add (Trail.add c0t0.down (Trail.add c0t1.down c0t2.down)) (Trail.add c0t3.down (Trail.add c0t4.down c0t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 2) steps 1 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749118900065282880, 749081376067444140⟩ ⟨-1206103611431493180, 1206035244538330500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 2) steps 1 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206103611431493180, 1206035244538330500⟩ ⟨-1849597441836664800, 1849466290051940700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 2) steps 1 5843210 104722 96 0x6e10015ef40040000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849597441836664800, 1849466290051940700⟩ ⟨-2576845680849523440, 2576620118021892180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 2) steps 1 5947932 64275 96 0x13c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417400400800001239400400001 ⟨-2576845680849523440, 2576620118021892180⟩ ⟨-3115801665475422420, 3115490679509013120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 2) steps 1 6012207 59951 96 0x1f40013eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b ⟨-3115801665475422420, 3115490679509013120⟩ ⟨-3677727061763773200, 3677305934360885400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 2) steps 1 6072158 27469 59 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e4001 ⟨-3677727061763773200, 3677305934360885400⟩ ⟨-3953127310311066720, 3952644866578634520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 2) steps 1 5591324 6099627) :=
  ⟨finishTrace ⟨-749118900065282880, 749081376067444140⟩ (by decide +kernel)
    (Trail.add (Trail.add c1t0.down (Trail.add c1t1.down c1t2.down)) (Trail.add c1t3.down (Trail.add c1t4.down c1t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 4) steps 2 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749125284294792300, 749087386921503840⟩ ⟨-1206108827800907520, 1206039029484437400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 4) steps 2 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206108827800907520, 1206039029484437400⟩ ⟨-1849587637870894320, 1849459062993755640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 4) steps 2 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849587637870894320, 1849459062993755640⟩ ⟨-2576851643017085280, 2576621628473582760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 4) steps 2 5947933 64274 96 0x13c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417400400400400001239400400 ⟨-2576851643017085280, 2576621628473582760⟩ ⟨-3115801469871451620, 3115488501710886000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 4) steps 2 6012207 59951 96 0x1f40013eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b ⟨-3115801469871451620, 3115488501710886000⟩ ⟨-3677740650214958880, 3677312573156978280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 4) steps 2 6072158 27469 59 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e4001 ⟨-3677740650214958880, 3677312573156978280⟩ ⟨-3953135148549151320, 3952650680996234700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 4) steps 2 5591324 6099627) :=
  ⟨finishTrace ⟨-749125284294792300, 749087386921503840⟩ (by decide +kernel)
    (Trail.add (Trail.add c2t0.down (Trail.add c2t1.down c2t2.down)) (Trail.add c2t3.down (Trail.add c2t4.down c2t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 8) steps 3 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749113769517869700, 749076097572815460⟩ ⟨-1206104123060757900, 1206035225371158840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 8) steps 3 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206104123060757900, 1206035225371158840⟩ ⟨-1849586429344457160, 1849455898460298240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 8) steps 3 5843210 102961 96 0x15ef40040000170d0016478000015e080080000176a0013bb00178200173a4004000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849586429344457160, 1849455898460298240⟩ ⟨-2563159342708511820, 2562939045436756980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 8) steps 3 5946171 65073 96 0x3c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e1 ⟨-2563159342708511820, 2562939045436756980⟩ ⟨-3107226298209613860, 3106917488899569240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 8) steps 3 6011244 60413 96 0x3eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c2 ⟨-3107226298209613860, 3106917488899569240⟩ ⟨-3672821497160698260, 3672400299256811220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 8) steps 3 6071657 27970 60 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0014924004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f4001 ⟨-3672821497160698260, 3672400299256811220⟩ ⟨-3953110158103679580, 3952623277380624840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 8) steps 3 5591324 6099627) :=
  ⟨finishTrace ⟨-749113769517869700, 749076097572815460⟩ (by decide +kernel)
    (Trail.add (Trail.add c3t0.down (Trail.add c3t1.down c3t2.down)) (Trail.add c3t3.down (Trail.add c3t4.down c3t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 16) steps 4 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749119857634840440, 749084883929718840⟩ ⟨-1206117033814953540, 1206046702312006380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 16) steps 4 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206117033814953540, 1206046702312006380⟩ ⟨-1849587191405763180, 1849456547624714700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 16) steps 4 5843210 94955 96 0x4000015e040040040040000176a0013bb00178200173a8000013998000017d10013dd4004000013fd00143d40040040040000141b0014d34004004004000011084004008000010a440040000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849587191405763180, 1849456547624714700⟩ ⟨-2501529683844114000, 2501316877329119640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 16) steps 4 5938165 67381 96 0x3fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef40040000170d001647400 ⟨-2501529683844114000, 2501316877329119640⟩ ⟨-3057207639392058180, 3056903792948662860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 16) steps 4 6005546 60529 96 0x20200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c140040000129c0013f13f1001 ⟨-3057207639392058180, 3056903792948662860⟩ ⟨-3618328485833960220, 3617917237605969060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 16) steps 4 6066075 33552 95 0x100100100300500a0150290530a614b00129a29a0011bf1bf1bf1bf0011521522a30012a82a70011c71c700124924920020020020000115d15c15c15c00115f15f15f15e0011d61d50011d91d91d91d90011542002002002000011e31e21e21e20011e51e500119d19d2002002002002002002002000011f21f20011f40011f61f50012f02f0400400001400001 ⟨-3618328485833960220, 3617917237605969060⟩ ⟨-3953138695674985320, 3952652612943388200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 16) steps 4 5591324 6099627) :=
  ⟨finishTrace ⟨-749119857634840440, 749084883929718840⟩ (by decide +kernel)
    (Trail.add (Trail.add c4t0.down (Trail.add c4t1.down c4t2.down)) (Trail.add c4t3.down (Trail.add c4t4.down c4t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 3) steps 5 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749118776868753480, 749083145628542340⟩ ⟨-1206100799921863020, 1206033110331787920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 3) steps 5 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206100799921863020, 1206033110331787920⟩ ⟨-1849579368385244580, 1849446739264521600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 3) steps 5 5843210 100417 96 0x40000170d0016474004000015e040040040040000176a0013bb00178200173a4004000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849579368385244580, 1849446739264521600⟩ ⟨-2543454663598283820, 2543238537730921800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 3) steps 5 5943627 64608 96 0x129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef400 ⟨-2543454663598283820, 2543238537730921800⟩ ⟨-3080788558802878140, 3080479187034050760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 3) steps 5 6008235 61666 96 0x2f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c1400400 ⟨-3080788558802878140, 3080479187034050760⟩ ⟨-3655576507767277800, 3655167830679947400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t5 := traceStep (rowOf 3) steps 5 6069901 29726 64 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f40013eb0012f0 ⟨-3655576507767277800, 3655167830679947400⟩ ⟨-3953118666579449640, 3952637204109412560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 3) steps 5 5591324 6099627) :=
  ⟨finishTrace ⟨-749118776868753480, 749083145628542340⟩ (by decide +kernel)
    (Trail.add (Trail.add c5t0.down (Trail.add c5t1.down c5t2.down)) (Trail.add c5t3.down (Trail.add c5t4.down c5t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 6) steps 6 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749131768977668160, 749094043005415800⟩ ⟨-1206119113821625920, 1206049173794957940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 6) steps 6 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206119113821625920, 1206049173794957940⟩ ⟨-1849603779562846860, 1849470789641806800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 6) steps 6 5843210 93931 96 0x15e040040040040000176a0013bb00178200173a4004000013994004000017d10013dd4004000013fd00143d40040040040000141b0014d34004008000011088004004000010a480000118d40040080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849603779562846860, 1849470789641806800⟩ ⟨-2493752598694554960, 2493538526482702860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 6) steps 6 5937141 66368 96 0x15580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c440040000136836840040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef40040000170d001647400400 ⟨-2493752598694554960, 2493538526482702860⟩ ⟨-3039412101862297560, 3039114599225950980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 6) steps 6 6003509 62051 96 0x40800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa ⟨-3039412101862297560, 3039114599225950980⟩ ⟨-3613297229123705760, 3612885337575841320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t5 := traceStep (rowOf 6) steps 6 6065560 34067 72 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f40013eb0012f02f0400400001400001202001 ⟨-3613297229123705760, 3612885337575841320⟩ ⟨-3953127954340650120, 3952635104489789760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 6) steps 6 5591324 6099627) :=
  ⟨finishTrace ⟨-749131768977668160, 749094043005415800⟩ (by decide +kernel)
    (Trail.add (Trail.add c6t0.down (Trail.add c6t1.down c6t2.down)) (Trail.add c6t3.down (Trail.add c6t4.down c6t5.down)))⟩
end
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P29
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 12) steps 7 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749111114173393860, 749074200743740200⟩ ⟨-1206094653979936980, 1206025026203041800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 12) steps 7 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206094653979936980, 1206025026203041800⟩ ⟨-1849590677657761500, 1849459709943451620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 12) steps 7 5843210 102960 96 0x5ef40040000170d0016474004000015e040040080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849590677657761500, 1849459709943451620⟩ ⟨-2563162273050073380, 2562943304431814640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 12) steps 7 5946170 64113 96 0x40040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e1001 ⟨-2563162273050073380, 2562943304431814640⟩ ⟨-3098760553056346500, 3098452477826497260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 12) steps 7 6010283 60371 96 0x12f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c1 ⟨-3098760553056346500, 3098452477826497260⟩ ⟨-3662983572151775340, 3662562157087476300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t5 := traceStep (rowOf 12) steps 7 6070654 28973 61 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0014924004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f40013eb ⟨-3662983572151775340, 3662562157087476300⟩ ⟨-3953124470354793300, 3952635670776912000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 12) steps 7 5591324 6099627) :=
  ⟨finishTrace ⟨-749111114173393860, 749074200743740200⟩ (by decide +kernel)
    (Trail.add (Trail.add c7t0.down (Trail.add c7t1.down c7t2.down)) (Trail.add c7t3.down (Trail.add c7t4.down c7t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 24) steps 8 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749125606100177880, 749089425343573020⟩ ⟨-1206110038157686620, 1206042060381439680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 24) steps 8 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206110038157686620, 1206042060381439680⟩ ⟨-1849593650320981740, 1849460468950001460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 24) steps 8 5843210 99392 96 0x70d0016474004000015e040040080000176a0013bb00178200173a8000013994004000017d10013dd4004000013fd00143d40040040040000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849593650320981740, 1849460468950001460⟩ ⟨-2535568761779998140, 2535345657430465740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 24) steps 8 5942602 65632 96 0x29c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef800001 ⟨-2535568761779998140, 2535345657430465740⟩ ⟨-3080776309768671780, 3080472772406733060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 24) steps 8 6008234 57842 96 0x12020012042040013223222002004000012564004000012140012172170012180012904004000012200012712714004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c1400400001 ⟨-3080776309768671780, 3080472772406733060⟩ ⟨-3618284807801955480, 3617874988690931220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t5 := traceStep (rowOf 24) steps 8 6066076 33551 95 0x100100100300500a0150290530a614b00114d14d14d14d0011bf0e00df1bf1bf0011521521521510012a82a70011c71c70012492492002002002000012b92b80012be2bd0011d61d50011d91d91d91d90011542002002002000011e31e21e21e20013ca00133a2002002002002002002002000011f21f20011f40011f61f50012f02f0200200200200001200200 ⟨-3618284807801955480, 3617874988690931220⟩ ⟨-3953082780544336740, 3952587035909130360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 24) steps 8 5591324 6099627) :=
  ⟨finishTrace ⟨-749125606100177880, 749089425343573020⟩ (by decide +kernel)
    (Trail.add (Trail.add c8t0.down (Trail.add c8t1.down c8t2.down)) (Trail.add c8t3.down (Trail.add c8t4.down c8t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 19) steps 9 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749116169897087160, 749079937493695080⟩ ⟨-1206116539380978960, 1206045573793042080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 19) steps 9 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206116539380978960, 1206045573793042080⟩ ⟨-1849587468727507320, 1849453936410088680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 19) steps 9 5843210 101441 96 0x40040000170d0016474004000015e040040080000176a0013bb00178200173a8000013994004000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849587468727507320, 1849453936410088680⟩ ⟨-2551368568976752140, 2551144668061955280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 19) steps 9 5944651 64608 96 0x40000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef ⟨-2551368568976752140, 2551144668061955280⟩ ⟨-3089748078460475880, 3089443330075040400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 19) steps 9 6009259 61394 96 0x2f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c1400 ⟨-3089748078460475880, 3089443330075040400⟩ ⟨-3662960896349686680, 3662536337628755160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 19) steps 9 6070653 28974 64 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494002002000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f40013eb001 ⟨-3662960896349686680, 3662536337628755160⟩ ⟨-3953106516622053420, 3952620542773654080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 19) steps 9 5591324 6099627) :=
  ⟨finishTrace ⟨-749116169897087160, 749079937493695080⟩ (by decide +kernel)
    (Trail.add (Trail.add c9t0.down (Trail.add c9t1.down c9t2.down)) (Trail.add c9t3.down (Trail.add c9t4.down c9t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t0 := traceStep (rowOf 9) steps 10 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749113308995476320, 749075956421387280⟩ ⟨-1206100790294584800, 1206029555719580760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t1 := traceStep (rowOf 9) steps 10 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206100790294584800, 1206029555719580760⟩ ⟨-1849596522485889240, 1849460283273758400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t2 := traceStep (rowOf 9) steps 10 5843210 101441 96 0x40040000170d0016478000015e040040040040000176a0013bb00178200173a8000013998000017d10013dd4004000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849596522485889240, 1849460283273758400⟩ ⟨-2551353540147748140, 2551134737618157180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t3 := traceStep (rowOf 9) steps 10 5944651 64608 96 0x40000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef ⟨-2551353540147748140, 2551134737618157180⟩ ⟨-3089761162063146060, 3089452029732056100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t4 := traceStep (rowOf 9) steps 10 6009259 61394 96 0x2f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c1400 ⟨-3089761162063146060, 3089452029732056100⟩ ⟨-3662974528924953060, 3662543144633900940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t5 := traceStep (rowOf 9) steps 10 6070653 28974 63 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f40013eb001 ⟨-3662974528924953060, 3662543144633900940⟩ ⟨-3953119832071087020, 3952626354582971100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done10 : PLift (Completed (rowOf 9) steps 10 5591324 6099627) :=
  ⟨finishTrace ⟨-749113308995476320, 749075956421387280⟩ (by decide +kernel)
    (Trail.add (Trail.add c10t0.down (Trail.add c10t1.down c10t2.down)) (Trail.add c10t3.down (Trail.add c10t4.down c10t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t0 := traceStep (rowOf 18) steps 11 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749136785577132540, 749097434547387240⟩ ⟨-1206103596164705700, 1206033891520302600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t1 := traceStep (rowOf 18) steps 11 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206103596164705700, 1206033891520302600⟩ ⟨-1849579735817808960, 1849448103045287640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t2 := traceStep (rowOf 18) steps 11 5843210 102960 96 0x5ef40040000170d0016474004000015e040040080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849579735817808960, 1849448103045287640⟩ ⟨-2563148902450508820, 2562922204463078640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t3 := traceStep (rowOf 18) steps 11 5946170 64113 96 0x40040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e1001 ⟨-2563148902450508820, 2562922204463078640⟩ ⟨-3098745093996393660, 3098440118602389120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t4 := traceStep (rowOf 18) steps 11 6010283 60371 96 0x12f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c1 ⟨-3098745093996393660, 3098440118602389120⟩ ⟨-3662956526581955400, 3662536845201908100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t5 := traceStep (rowOf 18) steps 11 6070654 28973 80 0x100100100300500a0150290530a614b00129a29a0011bf1bf1bf1bf0012a42a30012a81541530011c71c70012492492002002002000012b92b800115f15f2bd0011d61d50011d91d91d91d90011542002002002000011e31e21e21e20011e51e500133a2002002002002002004000013e40011f40013eb ⟨-3662956526581955400, 3662536845201908100⟩ ⟨-3953093322299034480, 3952602480913003680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done11 : PLift (Completed (rowOf 18) steps 11 5591324 6099627) :=
  ⟨finishTrace ⟨-749136785577132540, 749097434547387240⟩ (by decide +kernel)
    (Trail.add (Trail.add c11t0.down (Trail.add c11t1.down c11t2.down)) (Trail.add c11t3.down (Trail.add c11t4.down c11t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t0 := traceStep (rowOf 7) steps 12 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749115899566449240, 749077795530784860⟩ ⟨-1206110582073808320, 1206041874150723960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t1 := traceStep (rowOf 7) steps 12 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206110582073808320, 1206041874150723960⟩ ⟨-1849574231405511660, 1849440961709921160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t2 := traceStep (rowOf 7) steps 12 5843210 102960 96 0x5ef40040000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd4004000013fd00143d40040080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849574231405511660, 1849440961709921160⟩ ⟨-2563156165375589700, 2562930016792635840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t3 := traceStep (rowOf 7) steps 12 5946170 64113 96 0x40040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e1001 ⟨-2563156165375589700, 2562930016792635840⟩ ⟨-3098783835881451900, 3098474695397871720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t4 := traceStep (rowOf 7) steps 12 6010283 60371 96 0x12f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c1 ⟨-3098783835881451900, 3098474695397871720⟩ ⟨-3662992762686733560, 3662574707999987220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t5 := traceStep (rowOf 7) steps 12 6070654 28973 74 0x100100100300500a0150290530a614b00129a29a0011bf1bf37e0012a42a30012a82a700138e0012492492002002002000012b92b80012be2bd0011d61d50011d91d91d91d90011542002002002000011e31e21e21e20013ca00133a2002004004002002000013e40011f40013eb ⟨-3662992762686733560, 3662574707999987220⟩ ⟨-3953133923396798700, 3952638639743477460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done12 : PLift (Completed (rowOf 7) steps 12 5591324 6099627) :=
  ⟨finishTrace ⟨-749115899566449240, 749077795530784860⟩ (by decide +kernel)
    (Trail.add (Trail.add c12t0.down (Trail.add c12t1.down c12t2.down)) (Trail.add c12t3.down (Trail.add c12t4.down c12t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t0 := traceStep (rowOf 14) steps 13 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749118422888170860, 749081509478580180⟩ ⟨-1206103714466190540, 1206034766347200720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t1 := traceStep (rowOf 14) steps 13 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206103714466190540, 1206034766347200720⟩ ⟨-1849605655261060620, 1849479927177358980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t2 := traceStep (rowOf 14) steps 13 5843210 86430 96 0x3bb0013c13c100139d39d4004000013994004000013e93e80013dd4004000013fd00143d40040040040000141b0014d34004004004000011084004004004000010a440040000118d80040040000156640040000110d4004000015c14004000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849605655261060620, 1849479927177358980⟩ ⟨-2437418215645223580, 2437212371869083480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t3 := traceStep (rowOf 14) steps 13 5929640 66151 96 0x4004000012ca00159a00107b4004000010904004000012de0010ae4004000010c440040000136836840040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000013713700015ef4004000013873860016474004000015e04004004004000013b53b5001 ⟨-2437418215645223580, 2437212371869083480⟩ ⟨-2972216689024058700, 2971931475349076100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t4 := traceStep (rowOf 14) steps 13 5995791 60833 96 0x12180012904004000012200012712714004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b40040000125325300138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d400400 ⟨-2972216689024058700, 2971931475349076100⟩ ⟨-3526885824382082400, 3526499009001009300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t5 := traceStep (rowOf 14) steps 13 6056624 43002 96 0x100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492492002002002000012b92b80012be2bd0011d61d50011d91d91d91d90011542002002002000011e31e23c40013ca00133a2002004002002004000013e40011f40013eb0012f02f040020020000140000120200140800132232240040000125640040000121400142e ⟨-3526885824382082400, 3526499009001009300⟩ ⟨-3953111250154589040, 3952633036228744560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t6 := traceStep (rowOf 14) steps 13 6099626 1 1 0x1 ⟨-3953111250154589040, 3952633036228744560⟩ ⟨-3953125673407152900, 3952639187137900560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done13 : PLift (Completed (rowOf 14) steps 13 5591324 6099627) :=
  ⟨finishTrace ⟨-749118422888170860, 749081509478580180⟩ (by decide +kernel)
    (Trail.add (Trail.add c13t0.down (Trail.add c13t1.down c13t2.down)) (Trail.add (Trail.add c13t3.down c13t4.down) (Trail.add c13t5.down c13t6.down)))⟩
end
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P29
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t0 := traceStep (rowOf 28) steps 14 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749123644385925900, 749085791611662960⟩ ⟨-1206113664668856720, 1206043361952292920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t1 := traceStep (rowOf 28) steps 14 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206113664668856720, 1206043361952292920⟩ ⟨-1849600646471377800, 1849468336338278040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t2 := traceStep (rowOf 28) steps 14 5843210 101441 96 0x40040000170d0016474004000015e040040040040000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849600646471377800, 1849468336338278040⟩ ⟨-2551331074608503040, 2551113635349856920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t3 := traceStep (rowOf 28) steps 14 5944651 62914 96 0x3f13f10013fb3fa0012ac2ac0012af0012c72c740040000108d4004004004000012ca0012cd2cd00107b4004000010904004000012de0010ae4004000010c440040000136836840040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef ⟨-2551331074608503040, 2551113635349856920⟩ ⟨-3074872058950638240, 3074564307639094620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t4 := traceStep (rowOf 28) steps 14 6007565 55358 96 0x40040000125640040000121400142e0012180012904004000012200012712714004000012e24002002000013bd3bd40020020000123c23c00110320020020020000124624500136e36e00113b40040000125325300138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00128e28d0013c23c140040000129c001 ⟨-3074872058950638240, 3074564307639094620⟩ ⟨-3587523638927634420, 3587123023264404960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t5 := traceStep (rowOf 28) steps 14 6062923 36704 80 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f40013eb0012f02f0200200200200001200200001202001204204001322322 ⟨-3587523638927634420, 3587123023264404960⟩ ⟨-3953115165367577580, 3952623148131508620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done14 : PLift (Completed (rowOf 28) steps 14 5591324 6099627) :=
  ⟨finishTrace ⟨-749123644385925900, 749085791611662960⟩ (by decide +kernel)
    (Trail.add (Trail.add c14t0.down (Trail.add c14t1.down c14t2.down)) (Trail.add c14t3.down (Trail.add c14t4.down c14t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t0 := traceStep (rowOf 27) steps 15 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749131301593708320, 749094606541740900⟩ ⟨-1206112849409507760, 1206046800222574380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t1 := traceStep (rowOf 27) steps 15 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206112849409507760, 1206046800222574380⟩ ⟨-1849593600131662140, 1849464188367802020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t2 := traceStep (rowOf 27) steps 15 5843210 104722 96 0x6e10015ef40040000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849593600131662140, 1849464188367802020⟩ ⟨-2576835613718443980, 2576612004424210200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t3 := traceStep (rowOf 27) steps 15 5947932 64274 96 0x3c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417400400400400001239400400001 ⟨-2576835613718443980, 2576612004424210200⟩ ⟨-3115777417204610760, 3115470772040838540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t4 := traceStep (rowOf 27) steps 15 6012206 59452 96 0x13eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b001 ⟨-3115777417204610760, 3115470772040838540⟩ ⟨-3672829461888013560, 3672406053009282960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t5 := traceStep (rowOf 27) steps 15 6071658 27969 60 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f4 ⟨-3672829461888013560, 3672406053009282960⟩ ⟨-3953129759305529880, 3952633315149235500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done15 : PLift (Completed (rowOf 27) steps 15 5591324 6099627) :=
  ⟨finishTrace ⟨-749131301593708320, 749094606541740900⟩ (by decide +kernel)
    (Trail.add (Trail.add c15t0.down (Trail.add c15t1.down c15t2.down)) (Trail.add c15t3.down (Trail.add c15t4.down c15t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t0 := traceStep (rowOf 25) steps 16 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749119076979688800, 749082520486791960⟩ ⟨-1206090030596852940, 1206019694274945480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t1 := traceStep (rowOf 25) steps 16 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206090030596852940, 1206019694274945480⟩ ⟨-1849572602835017340, 1849439998179552240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t2 := traceStep (rowOf 25) steps 16 5843210 104722 96 0x6e10015ef40040000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849572602835017340, 1849439998179552240⟩ ⟨-2576859023163512220, 2576633120583581640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t3 := traceStep (rowOf 25) steps 16 5947932 64274 96 0x3c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417400400400400001239400400001 ⟨-2576859023163512220, 2576633120583581640⟩ ⟨-3115787553531698220, 3115479464012263740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t4 := traceStep (rowOf 25) steps 16 6012206 59452 96 0x13eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b001 ⟨-3115787553531698220, 3115479464012263740⟩ ⟨-3672826404227225280, 3672402549017322540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t5 := traceStep (rowOf 25) steps 16 6071658 27969 60 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f4 ⟨-3672826404227225280, 3672402549017322540⟩ ⟨-3953105346078460740, 3952622405437701660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done16 : PLift (Completed (rowOf 25) steps 16 5591324 6099627) :=
  ⟨finishTrace ⟨-749119076979688800, 749082520486791960⟩ (by decide +kernel)
    (Trail.add (Trail.add c16t0.down (Trail.add c16t1.down c16t2.down)) (Trail.add c16t3.down (Trail.add c16t4.down c16t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t0 := traceStep (rowOf 21) steps 17 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749129658942208740, 749092212426743640⟩ ⟨-1206112362204736560, 1206040618490064840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t1 := traceStep (rowOf 21) steps 17 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206112362204736560, 1206040618490064840⟩ ⟨-1849600538135794080, 1849470458828573280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t2 := traceStep (rowOf 21) steps 17 5843210 86431 96 0x13bb0013c13c100139d39d4004000013994004000013e93e80013dd4004000013fd00143d40040040040000141b0014d34004004004000011084004004004000010a440040000118d40040040040000156640040000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849600538135794080, 1849470458828573280⟩ ⟨-2437417981336999080, 2437210307030429280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t3 := traceStep (rowOf 21) steps 17 5929641 68198 96 0x4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c440040000136836840040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef4004000013873860016474004000015e04004004004000013b53b5 ⟨-2437417981336999080, 2437210307030429280⟩ ⟨-2989932946428389640, 2989645314273324000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t4 := traceStep (rowOf 21) steps 17 5997839 60388 96 0x21400142e0012180012904004000012200012712714004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d ⟨-2989932946428389640, 2989645314273324000⟩ ⟨-3542305395455368500, 3541917001623926100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t5 := traceStep (rowOf 21) steps 17 6058227 41400 91 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544002002000013c51e21e20013ca00133a2002002002002002002002000013e40011f40013eb0012f02f0200200200200001400001202001408001322322400400001256400400001 ⟨-3542305395455368500, 3541917001623926100⟩ ⟨-3953122538184416940, 3952630351837484100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done17 : PLift (Completed (rowOf 21) steps 17 5591324 6099627) :=
  ⟨finishTrace ⟨-749129658942208740, 749092212426743640⟩ (by decide +kernel)
    (Trail.add (Trail.add c17t0.down (Trail.add c17t1.down c17t2.down)) (Trail.add c17t3.down (Trail.add c17t4.down c17t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t0 := traceStep (rowOf 13) steps 18 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749126788581997560, 749091199610848500⟩ ⟨-1206100722240998220, 1206030030442004880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t1 := traceStep (rowOf 13) steps 18 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206100722240998220, 1206030030442004880⟩ ⟨-1849572548286177540, 1849439695756957920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t2 := traceStep (rowOf 13) steps 18 5843210 92426 96 0x40040040040000176a0013bb0013c13c100173a4004000013994004000013e93e80013dd4004000013fd00143d40040040040000141b0014d38008000011084004008000010a440040000118d40040080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849572548286177540, 1849439695756957920⟩ ⟨-2482272773027797260, 2482063367193714360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t3 := traceStep (rowOf 13) steps 18 5935636 67872 96 0x5580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef40040000170d0016474004000015e0 ⟨-2482272773027797260, 2482063367193714360⟩ ⟨-3039378033941801580, 3039074555618516100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t4 := traceStep (rowOf 13) steps 18 6003508 61019 96 0x32232240040000125640040000121400142e0012180012904004000012200012712714004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa001 ⟨-3039378033941801580, 3039074555618516100⟩ ⟨-3603174115520660520, 3602770802623458060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t5 := traceStep (rowOf 13) steps 18 6064527 35100 90 0x100100100300500a0150290530a614b00114d14d14d14d0011bf1bf1bf1bf0012a41521510011541541541530011c71c70012492492002002002000012b92b80012be2bd0011d61d50011d91d91d91d90011542002004000013c53c40013ca00133a4004004004000013e40011f40013eb0012f02f0400400001200200001202001204204001 ⟨-3603174115520660520, 3602770802623458060⟩ ⟨-3953080366146308880, 3952600343422348380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done18 : PLift (Completed (rowOf 13) steps 18 5591324 6099627) :=
  ⟨finishTrace ⟨-749126788581997560, 749091199610848500⟩ (by decide +kernel)
    (Trail.add (Trail.add c18t0.down (Trail.add c18t1.down c18t2.down)) (Trail.add c18t3.down (Trail.add c18t4.down c18t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t0 := traceStep (rowOf 26) steps 19 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749117494038137700, 749081317996952220⟩ ⟨-1206107406108263820, 1206039240974203020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t1 := traceStep (rowOf 26) steps 19 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206107406108263820, 1206039240974203020⟩ ⟨-1849575900302339580, 1849451053223697000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t2 := traceStep (rowOf 26) steps 19 5843210 104722 96 0x6e10015ef40040000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849575900302339580, 1849451053223697000⟩ ⟨-2576839839540897420, 2576607691717311000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t3 := traceStep (rowOf 26) steps 19 5947932 64274 96 0x3c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417400400400400001239400400001 ⟨-2576839839540897420, 2576607691717311000⟩ ⟨-3115793167377137520, 3115474535437328820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t4 := traceStep (rowOf 26) steps 19 6012206 59452 96 0x13eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b001 ⟨-3115793167377137520, 3115474535437328820⟩ ⟨-3672824103816291900, 3672399019556757420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t5 := traceStep (rowOf 26) steps 19 6071658 27969 64 0x100100100300500a0150290530a614b00129a29a0011bf1bf1bf1bf0012a42a30012a82a70011c71c70012492492002004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f4 ⟨-3672824103816291900, 3672399019556757420⟩ ⟨-3953136738579989100, 3952650833915678160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done19 : PLift (Completed (rowOf 26) steps 19 5591324 6099627) :=
  ⟨finishTrace ⟨-749117494038137700, 749081317996952220⟩ (by decide +kernel)
    (Trail.add (Trail.add c19t0.down (Trail.add c19t1.down c19t2.down)) (Trail.add c19t3.down (Trail.add c19t4.down c19t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t0 := traceStep (rowOf 23) steps 20 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-749125868670705120, 749089058574793440⟩ ⟨-1206105464667896520, 1206032241422991780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t1 := traceStep (rowOf 23) steps 20 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1206105464667896520, 1206032241422991780⟩ ⟨-1849573006492079820, 1849441636327266240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t2 := traceStep (rowOf 23) steps 20 5843210 99393 96 0x170d0016474004000015e040040040040000176a0013bb00178200173a8000013998000017d10013dd4004000013fd00143d80080000141b0014d38008000011088008000010a480000118d80040040000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1849573006492079820, 1849441636327266240⟩ ⟨-2535565995387061140, 2535347091557807520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t3 := traceStep (rowOf 23) steps 20 5942603 65631 96 0x29c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef400400 ⟨-2535565995387061140, 2535347091557807520⟩ ⟨-3080791576377279240, 3080490095611327980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t4 := traceStep (rowOf 23) steps 20 6008234 60915 96 0x40040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c1400400001 ⟨-3080791576377279240, 3080490095611327980⟩ ⟨-3648192015496504140, 3647779906865428740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t5 := traceStep (rowOf 23) steps 20 6069149 30478 65 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0012492494004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f40013eb0012f02f0 ⟨-3648192015496504140, 3647779906865428740⟩ ⟨-3953112347220503460, 3952627679884716840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done20 : PLift (Completed (rowOf 23) steps 20 5591324 6099627) :=
  ⟨finishTrace ⟨-749125868670705120, 749089058574793440⟩ (by decide +kernel)
    (Trail.add (Trail.add c20t0.down (Trail.add c20t1.down c20t2.down)) (Trail.add c20t3.down (Trail.add c20t4.down c20t5.down)))⟩
end
end Astra.P29
end
