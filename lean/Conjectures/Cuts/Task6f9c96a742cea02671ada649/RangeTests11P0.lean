import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests7P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms11P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows11
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells11P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells11P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells11P3

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P11
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 10 1044480 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 10 1044480 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 10 1044480 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 10 1044480 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At9 : PLift (load2 9 20 = reload 10 1044480 raw2 9 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0 ∧ bill2C7.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 10 1044480 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 10 1044480 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 10 1044480 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P11

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P11
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan11 Q11.g := by
  refine ⟨?_,rfl,Q11.valid,Q11.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 255 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 10 1044480 (shard 1044480 0 (series plan11 Q11.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=255) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 10 1044480 (shard 1044480 0 (series plan11 Q11.g 1)) ∧
    fee1 0 = size 10 1044480 (shard 1044480 0 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 1044480 0 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 255 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 10 1044480 (shard 1044480 1 (series plan11 Q11.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=255) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 10 1044480 (shard 1044480 1 (series plan11 Q11.g 1)) ∧
    fee1 1 = size 10 1044480 (shard 1044480 1 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 1044480 1 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 255 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 10 1044480 (shard 1044480 2 (series plan11 Q11.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=255) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 10 1044480 (shard 1044480 2 (series plan11 Q11.g 1)) ∧
    fee1 2 = size 10 1044480 (shard 1044480 2 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 1044480 2 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 255 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 10 1044480 (shard 1044480 3 (series plan11 Q11.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=255) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 10 1044480 (shard 1044480 3 (series plan11 Q11.g 1)) ∧
    fee1 3 = size 10 1044480 (shard 1044480 3 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 1044480 3 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 255 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 10 1044480 (shard 1044480 4 (series plan11 Q11.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=255) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 10 1044480 (shard 1044480 4 (series plan11 Q11.g 1)) ∧
    fee1 4 = size 10 1044480 (shard 1044480 4 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 1044480 4 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 255 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 10 1044480 (shard 1044480 5 (series plan11 Q11.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=255) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 10 1044480 (shard 1044480 5 (series plan11 Q11.g 1)) ∧
    fee1 5 = size 10 1044480 (shard 1044480 5 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 1044480 5 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 255 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 10 1044480 (shard 1044480 6 (series plan11 Q11.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=255) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 10 1044480 (shard 1044480 6 (series plan11 Q11.g 1)) ∧
    fee1 6 = size 10 1044480 (shard 1044480 6 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 1044480 6 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 255 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 10 1044480 (shard 1044480 7 (series plan11 Q11.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=255) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 10 1044480 (shard 1044480 7 (series plan11 Q11.g 1)) ∧
    fee1 7 = size 10 1044480 (shard 1044480 7 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 1044480 7 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 255 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 10 1044480 (shard 1044480 8 (series plan11 Q11.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=255) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 10 1044480 (shard 1044480 8 (series plan11 Q11.g 1)) ∧
    fee1 8 = size 10 1044480 (shard 1044480 8 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 1044480 8 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 255 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 10 1044480 (shard 1044480 9 (series plan11 Q11.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=255) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 10 1044480 (shard 1044480 9 (series plan11 Q11.g 1)) ∧
    fee1 9 = size 10 1044480 (shard 1044480 9 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 1044480 9 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 255 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 10 1044480 (shard 1044480 10 (series plan11 Q11.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=255) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 10 1044480 (shard 1044480 10 (series plan11 Q11.g 1)) ∧
    fee1 10 = size 10 1044480 (shard 1044480 10 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 1044480 10 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved10.trans h.1,h.2⟩

theorem onPage11 : source 11 = panel 255 11 plate11 := rfl
theorem atomPage11 : source 11 20 = plate 20 10 1044480 (shard 1044480 11 (series plan11 Q11.g 1)) :=
  (congrFun onPage11 20).trans (sourceBlock aligns (n:=255) (i:=11) plate11)
theorem rootPage11 : load1 11 20 = plate 20 10 1044480 (shard 1044480 11 (series plan11 Q11.g 1)) ∧
    fee1 11 = size 10 1044480 (shard 1044480 11 (series plan11 Q11.g 1)) := by
  have h := inventory_item (z:=root11.val) (x:=source 11 20) (f:=(shard 1044480 11 (series plan11 Q11.g 1))) (m:=1044480) (h:=10) (fee:=fee1 11)
    (by decide) (by unfold Room; decide) (oneBound aligns 1044480 11) key11
    atomPage11 root11.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved11.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 10 1044480 14 (series plan11 Q11.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=1044480) (i:=12) (by decide)
    exact ⟨(past 12 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=1044480) (i:=13) (by decide)
    exact ⟨(past 13 (by decide)).trans h.1,h.2⟩
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P11
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 10 1044480 8 (series plan11 Q11.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan11 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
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
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P11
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
end Astra.P11
namespace Astra.P11
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 10 1044480 14 12447320 14056946 11 (series plan11 Q11.g 1) (series plan11 Q11.g 1) raw2 := by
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 10 1044480 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At2 : PLift (load2 2 20 = reload 10 1044480 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At6 : PLift (load2 6 20 = reload 10 1044480 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At7 : PLift (load2 7 20 = reload 10 1044480 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At8 : PLift (load2 8 20 = reload 10 1044480 raw2 8 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At10 : PLift (load2 10 20 = reload 10 1044480 raw2 10 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<11, load2 i 20 = reload 10 1044480 raw2 i 20 := by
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
  · exact branchStamp2At8.down
  · exact joined2At9.down
  · exact branchStamp2At10.down
theorem available2 : Inventory 10 1044480 11 (series plan11 Q11.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 10 1044480 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P11
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 10 1044480 8 (series plan11 Q11.g 2) book2 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=0) (by decide) bill2C0.property ok2.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=1) (by decide) bill2C1.property ok2.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=2) (by decide) bill2C2.property ok2.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=3) (by decide) bill2C3.property ok2.down.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=4) (by decide) bill2C4.property ok2.down.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=5) (by decide) bill2C5.property ok2.down.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=6) (by decide) bill2C6.property ok2.down.2.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=7) (by decide) bill2C7.property ok2.down.2.2.2.2.2.2.2
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P11.Half3B1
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
end Astra.P11.Half3B1
namespace Astra.P11.Half3B0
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
end Astra.P11.Half3B0
namespace Astra.P11
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 10 1044480 11 9818050 11427677 6
    (partField 1044480 7 false (series plan11 Q11.g 1)) (series plan11 Q11.g 2) Half3B0.raw := by
  have l : Inventory 10 1044480 11 (series plan11 Q11.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 10 1044480 11 (series plan11 Q11.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=10) (s:=6) z3R6.property)
    · exact onlyPrice (v:=Half3B0.raw 7) (s:=7) (e:=8)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=10) (s:=7) Half3B0.stored7.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg8) Half3B0.stored8.property Half3B0.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 10 1044480 11 9818050 11427677 0
    (partField 1044480 7 true (series plan11 Q11.g 1)) (series plan11 Q11.g 2) Half3B1.raw := by
  have l : Inventory 10 1044480 11 (series plan11 Q11.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 10 1044480 11 (series plan11 Q11.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=10) (s:=6) Half3B1.stored6.property)
    · exact onlyPrice (v:=Half3B1.raw 7) (s:=7) (e:=8)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=10) (s:=7) Half3B1.stored7.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg8) Half3B1.stored8.property Half3B1.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 10 1044480 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 10 1044480 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 10 1044480 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At4 : PLift (load3 4 20 = reload 10 1044480 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<6, load3 i 20 = reload 10 1044480 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact branchStamp3At3.down
  · exact branchStamp3At4.down
  · exact joined3At5.down
theorem available3 : Inventory 10 1044480 6 (series plan11 Q11.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 10 1044480 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P11
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 10 1044480 3 (series plan11 Q11.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P11
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P11
namespace Astra.P11
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 10 1044480 6 4559510 6169139 0 (series plan11 Q11.g 2) (series plan11 Q11.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=10) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=10) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=10) (s:=2) z5R2.property)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P11
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P11
namespace Astra.P11
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 10 1044480 4 1930240 3539870 0 (series plan11 Q11.g 3) (series plan11 Q11.g 3) raw6 := by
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
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P11
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R8 : PLift (z4R8.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P11
namespace Astra.P11
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 10 1044480 9 7188780 8798408 1 (series plan11 Q11.g 2) (series plan11 Q11.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=10) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=10) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=10) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=10) (s:=4) z4R4.property)
    · exact Or.inl (accepted (r:=route4R5) z4R5.property pass4R5.down)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)
    · exact Or.inl (accepted (r:=route4R8) z4R8.property pass4R8.down)

theorem available4 : Inventory 10 1044480 1 (series plan11 Q11.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P11
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P11
namespace Astra.P11
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 10 1044480 1 0 910601 0 (series plan11 Q11.g 3) (series plan11 Q11.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P11
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<12, heads 10 1044480 20 1044480 (load1 i 20)=initialValues i := by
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response1 : Responds 10 2629269 17705859 19315484 (series plan11 Q11.g 1) (steps 1) := by
  refine initialRows (n:=12) (m:=1044480) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan11 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 6*(2629269+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 10 5258538 17705858 19315484 (series plan11 Q11.g 2) (steps 2) := by
  have bits : ∀ s : Fin 14, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=17705858) (e:=19315484) (b:=5258538) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 10 7887807 17705857 19315484 (series plan11 Q11.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 11, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 11, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 10 (partField 1044480 7 false (series plan11 Q11.g 1)) (series plan11 Q11.g 2)) (a:=17705857) (e:=19315484) (b:=7887807) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 10 (partField 1044480 7 true (series plan11 Q11.g 1)) (series plan11 Q11.g 2)) (a:=17705857) (e:=19315484) (b:=7887807) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 1044480 7 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=17705857) (e:=19315484) (b:=7887807) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=17705857) (e:=19315484) (b:=7887807) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 10 10517076 17705856 19315484 (series plan11 Q11.g 4) (steps 4) := by
  have bits : ∀ s : Fin 9, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=17705856) (e:=19315484) (b:=10517076) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 10 13146345 17705855 19315484 (series plan11 Q11.g 5) (steps 5) := by
  have bits : ∀ s : Fin 6, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=17705855) (e:=19315484) (b:=13146345) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 10 15775614 17705854 19315484 (series plan11 Q11.g 6) (steps 6) := by
  have bits : ∀ s : Fin 4, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=17705854) (e:=19315484) (b:=15775614) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 10 18404883 17705853 19315484 (series plan11 Q11.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=17705853) (e:=19315484) (b:=18404883) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 10 (k*2629269) (17705860-k) 19315484 (series plan11 Q11.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P11
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨10,6,221,Q11.budget a,boundary⟩
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P11
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 17705860 130493 83 0x80080080080080080080080080080080080080080080080080080080080080080000126980080080080080080080080080080080080000129180080080080080080000100880080080080080080080080080080080080080000158b80080080080080080000132b800800400200100080040020010008004002001001 ⟨-6642127454517353400, 6642026781835603620⟩ ⟨-7777843361723017800, 7777715250150914460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 17836353 130428 69 0x8008008008008008008008008008008008008008008000017938008008008000012498008008008008008008008008008008008008008008000014ac8008008008008008008008008008000016f0800800800800800800800800800800800800800800800800800 ⟨-7777843361723017800, 7777715250150914460⟩ ⟨-9082575323372368440, 9082426585885282140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 17966781 130436 73 0x8008008008000010628008008008008008008008008008008008000012328008008008008008008008000016698008008008008008008008008008008008000012668008008008008008008008008008008008008000014688008008008000015b3800800800800800800800800 ⟨-9082575323372368440, 9082426585885282140⟩ ⟨-10557966917231609400, 10557777482128125060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 18097217 130616 74 0x17e28008008008008008008008008008008008008008008008008008008000013958008008000010038008008008008008008000014708008008000012d8800800800800800800800800800800800800800800800800800800001656800800800001519800800800800800800800 ⟨-10557966917231609400, 10557777482128125060⟩ ⟨-12212800551805102620, 12212557986049620360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 18227833 129544 72 0x8008008008000017048008008008008008008008008008008008008000016c080080000156d8008008008008008008008000017488008008008008000017f380080000108b80080080080080080000170a800800800800800800800800800800800800800800800800800800 ⟨-12212800551805102620, 12212557986049620360⟩ ⟨-14063210508954546240, 14062922944259480340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 18357377 130685 75 0x8008008008008008008008008008008008008008008000016d280080080080080080080080080080080000135d8008000017268008008008000013cb800800800800800800800001439800800001598800800800800800800800001703800800800800800800800001081800800800800 ⟨-14063210508954546240, 14062922944259480340⟩ ⟨-16137405885968948280, 16137051106416904860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t6 := traceStep (rowOf 1) steps 0 18488062 130794 79 0x80080000142d80080080080080080080000160580080080080080000171e8008008000017b08000017d980080080080080080080080080000110d8008008008008008000016028008008008008008008008008008008008008008000012ac800800800800001180800800001358800800800800001773 ⟨-16137405885968948280, 16137051106416904860⟩ ⟨-18462413330703370560, 18461973667223337300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t7 := traceStep (rowOf 1) steps 0 18618856 129519 83 0x8000010c38008008000015938008008008000014a48000010198008008008008008008008000015008000011f58008008008008008008008000015f080080080080080080000135f8008008000017968008008008008008000012718008008008008000014aa800800800001392800800800800800001448800800800 ⟨-18462413330703370560, 18461973667223337300⟩ ⟨-21012057550128762600, 21011512858240519020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t8 := traceStep (rowOf 1) steps 0 18748375 130387 82 0x8008008008008008008008000012758000017a18008008008008008008000010608008008008000015cc80080000142180080080080080000165680080000153980080080080080000154780080080080080080080080000177d8008000013d18000017cb8008000010388008008008008008000014bc800800800 ⟨-21012057550128762600, 21011512858240519020⟩ ⟨-23814565308886725240, 23813898348547799100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t9 := traceStep (rowOf 1) steps 0 18878762 130062 92 0x8000010818000012ee80080080080080000146d8008008008008008000010d68000011c18008000012db80080080000132080080080000111980000137c8008008000013c48008008000016eb80080080080080000148a8008008000011948000014f180080080000154180080080000117880080080080080080000161d800800800001465800800800 ⟨-23814565308886725240, 23813898348547799100⟩ ⟨-26892325575566319960, 26891501345333593500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t10 := traceStep (rowOf 1) steps 0 19008824 130767 93 0x80080000162980000148e8008008000016638000015ba80080000153d8008008000016bd80000164280080000167080080000163680080080000163e8008008008000016fc80080080000173b8008008008000017cb80080080000101780080080000102e8008000011208008008008008008000010458000010f98008008000011348008008000010ee800 ⟨-26892325575566319960, 26891501345333593500⟩ ⟨-30208574065003105800, 30207558973864940220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t11 := traceStep (rowOf 1) steps 0 19139591 130405 95 0x176980080000158d8008008000017df8008000014038000014e280080080080080080080000145780000163000146c8000013f08008008008008000014af80000165c0014c680000152f8008008008008000010bd80080080080000169800153c8000016a40011768008008008000016bd0010ce800800800800800001279800800800800001103800800800800 ⟨-30208574065003105800, 30207558973864940220⟩ ⟨-33760141305744308700, 33758885114325076860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t12 := traceStep (rowOf 1) steps 0 19269996 45488 46 0x100100200300600d01a40040000107b4004008000016218008000010b78008000010d18008000013458000017d180080080080000113e80080000115b8008000013a0800 ⟨-33760141305744308700, 33758885114325076860⟩ ⟨-35049450682674302700, 35048059619723806320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 17705860 19315484) :=
  ⟨finishTrace ⟨-6642127454517353400, 6642026781835603620⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c0t0.down (Trail.add c0t1.down c0t2.down)) (Trail.add c0t3.down (Trail.add c0t4.down c0t5.down))) (Trail.add (Trail.add c0t6.down (Trail.add c0t7.down c0t8.down)) (Trail.add (Trail.add c0t9.down c0t10.down) (Trail.add c0t11.down c0t12.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 2) steps 1 17705860 130493 83 0x80080080080080080080080080080080080080080080080080080080080080080000126980080080080080080080080080080080080000129180080080080080080000100880080080080080080080080080080080080080000158b80080080080080080000132b800800400200100080040020010008004002001001 ⟨-6642146648068632120, 6642042874386029460⟩ ⟨-7777837217370006360, 7777709420436358620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 2) steps 1 17836353 130428 69 0x8008008008008008008008008008008008008008008000017938008008008000012498008008008008008008008008008008008008008008000014ac8008008008008008008008008008000016f0800800800800800800800800800800800800800800800800800 ⟨-7777837217370006360, 7777709420436358620⟩ ⟨-9082554401936976240, 9082395937602605940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 2) steps 1 17966781 130436 73 0x8008008008000010628008008008008008008008008008008008000012328008008008008008008008000016698008008008008008008008008008008008000012668008008008008008008008008008008008008000014688008008008000015b3800800800800800800800800 ⟨-9082554401936976240, 9082395937602605940⟩ ⟨-10557939305179023240, 10557752598763671840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 2) steps 1 18097217 130616 74 0x17e28008008008008008008008008008008008008008008008008008008000013958008008000010038008008008008008008000014708008008000012d8800800800800800800800800800800800800800800800800800800001656800800800001519800800800800800800800 ⟨-10557939305179023240, 10557752598763671840⟩ ⟨-12212739626321410680, 12212501891350936980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 2) steps 1 18227833 129544 72 0x8008008008000017048008008008008008008008008008008008008000016c080080000156d8008008008008008008008000017488008008008008000017f380080000108b80080080080080080000170a800800800800800800800800800800800800800800800800800800 ⟨-12212739626321410680, 12212501891350936980⟩ ⟨-14063152689971067900, 14062853799133037220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 2) steps 1 18357377 130685 75 0x8008008008008008008008008008008008008008008000016d280080080080080080080080080080080000135d8008000017268008008008000013cb800800800800800800800001439800800001598800800800800800800800001703800800800800800800800001081800800800800 ⟨-14063152689971067900, 14062853799133037220⟩ ⟨-16137348899500037580, 16136986875223176480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t6 := traceStep (rowOf 2) steps 1 18488062 130794 79 0x80080000142d80080080080080080080000160580080080080080000171e8008008000017b08000017d980080080080080080080080080000110d8008008008008008000016028008008008008008008008008008008008008008000012ac800800800800001180800800001358800800800800001773 ⟨-16137348899500037580, 16136986875223176480⟩ ⟨-18462403435260149400, 18461952010590960060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t7 := traceStep (rowOf 2) steps 1 18618856 129519 83 0x8000010c38008008000015938008008008000014a48000010198008008008008008008008000015008000011f58008008008008008008008000015f080080080080080080000135f8008008000017968008008008008008000012718008008008008000014aa800800800001392800800800800800001448800800800 ⟨-18462403435260149400, 18461952010590960060⟩ ⟨-21011984334321646260, 21011436240746862540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t8 := traceStep (rowOf 2) steps 1 18748375 130387 82 0x8008008008008008008008000012758000017a18008008008008008008000010608008008008000015cc80080000142180080080080080000165680080000153980080080080080000154780080080080080080080080000177d8008000013d18000017cb8008000010388008008008008008000014bc800800800 ⟨-21011984334321646260, 21011436240746862540⟩ ⟨-23814572288792958540, 23813900769235396260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t9 := traceStep (rowOf 2) steps 1 18878762 130062 92 0x8000010818000012ee80080080080080000146d8008008008008008000010d68000011c18008000012db80080080000132080080080000111980000137c8008008000013c48008008000016eb80080080080080000148a8008008000011948000014f180080080000154180080080000117880080080080080080000161d800800800001465800800800 ⟨-23814572288792958540, 23813900769235396260⟩ ⟨-26892346201442717940, 26891517093153439020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t10 := traceStep (rowOf 2) steps 1 19008824 130767 93 0x80080000162980000148e8008008000016638000015ba80080000153d8008008000016bd80000164280080000167080080000163680080080000163e8008008008000016fc80080080000173b8008008008000017cb80080080000101780080080000102e8008000011208008008008008008000010458000010f98008008000011348008008000010ee800 ⟨-26892346201442717940, 26891517093153439020⟩ ⟨-30208622781349236000, 30207593952162324600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t11 := traceStep (rowOf 2) steps 1 19139591 128507 96 0x80080000158d8008008000017df4004004004000014034004000014e280080080080080080080000145780000163000146c8000013f08008008008008000014af80000165c0014c680000152f8008008008008000010bd80080080080000169800153c8000016a40011768008008008000016bd0010ce800800800800800001279800800800800001103800800800800 ⟨-30208622781349236000, 30207593952162324600⟩ ⟨-33706663955761491240, 33705396351146099160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t12 := traceStep (rowOf 2) steps 1 19268098 47386 60 0x100100200300600d01a40040000107b4004004004000016214004004004000010b78004004000010d18004004000013454004000013e93e840040040040040040040040000113e40040080000115b8008000013a0800001769 ⟨-33706663955761491240, 33705396351146099160⟩ ⟨-35049520962459654840, 35048153028166597200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 2) steps 1 17705860 19315484) :=
  ⟨finishTrace ⟨-6642146648068632120, 6642042874386029460⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c1t0.down (Trail.add c1t1.down c1t2.down)) (Trail.add c1t3.down (Trail.add c1t4.down c1t5.down))) (Trail.add (Trail.add c1t6.down (Trail.add c1t7.down c1t8.down)) (Trail.add (Trail.add c1t9.down c1t10.down) (Trail.add c1t11.down c1t12.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 4) steps 2 17705860 130493 83 0x80080080080080080080080080080080080080080080080080080080080080080000126980080080080080080080080080080080080000129180080080080080080000100880080080080080080080080080080080080080000158b80080080080080080000132b800800400200100080040020010008004002001001 ⟨-6642082529391019200, 6641982615232188840⟩ ⟨-7777810266394444500, 7777690462627021440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 4) steps 2 17836353 130428 69 0x8008008008008008008008008008008008008008008000017938008008008000012498008008008008008008008008008008008008008008000014ac8008008008008008008008008008000016f0800800800800800800800800800800800800800800800800800 ⟨-7777810266394444500, 7777690462627021440⟩ ⟨-9082587090095093820, 9082432006399823820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 4) steps 2 17966781 130436 73 0x8008008008000010628008008008008008008008008008008008000012328008008008008008008008000016698008008008008008008008008008008008000012668008008008008008008008008008008008008000014688008008008000015b3800800800800800800800800 ⟨-9082587090095093820, 9082432006399823820⟩ ⟨-10557978544076209680, 10557788090456031600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 4) steps 2 18097217 130616 74 0x17e28008008008008008008008008008008008008008008008008008008000013958008008000010038008008008008008008000014708008008000012d8800800800800800800800800800800800800800800800800800800001656800800800001519800800800800800800800 ⟨-10557978544076209680, 10557788090456031600⟩ ⟨-12212767560920303580, 12212529734049679860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 4) steps 2 18227833 129544 72 0x8008008008000017048008008008008008008008008008008008008000016c080080000156d8008008008008008008008000017488008008008008000017f380080000108b80080080080080080000170a800800800800800800800800800800800800800800800800800800 ⟨-12212767560920303580, 12212529734049679860⟩ ⟨-14063177886832575480, 14062890160199516580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 4) steps 2 18357377 130685 75 0x8008008008008008008008008008008008008008008000016d280080080080080080080080080080080000135d8008000017268008008008000013cb800800800800800800800001439800800001598800800800800800800800001703800800800800800800800001081800800800800 ⟨-14063177886832575480, 14062890160199516580⟩ ⟨-16137324804077120700, 16136967733858124160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t6 := traceStep (rowOf 4) steps 2 18488062 130794 79 0x80080000142d80080080080080080080000160580080080080080000171e8008008000017b08000017d980080080080080080080080080000110d8008008008008008000016028008008008008008008008008008008008008008000012ac800800800800001180800800001358800800800800001773 ⟨-16137324804077120700, 16136967733858124160⟩ ⟨-18462341602786117260, 18461902643096617320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t7 := traceStep (rowOf 4) steps 2 18618856 129519 83 0x8000010c38008008000015938008008008000014a48000010198008008008008008008008000015008000011f58008008008008008008008000015f080080080080080080000135f8008008000017968008008008008008000012718008008008008000014aa800800800001392800800800800800001448800800800 ⟨-18462341602786117260, 18461902643096617320⟩ ⟨-21011990254900122660, 21011451815248813800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t8 := traceStep (rowOf 4) steps 2 18748375 130387 82 0x8008008008008008008008000012758000017a18008008008008008008000010608008008008000015cc80080000142180080080080080000165680080000153980080080080080000154780080080080080080080080000177d8008000013d18000017cb8008000010388008008008008008000014bc800800800 ⟨-21011990254900122660, 21011451815248813800⟩ ⟨-23814599608444341900, 23813932410223935000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t9 := traceStep (rowOf 4) steps 2 18878762 130062 92 0x8000010818000012ee80080080080080000146d8008008008008008000010d68000011c18008000012db80080080000132080080080000111980000137c8008008000013c48008008000016eb80080080080080000148a8008008000011948000014f180080080000154180080080000117880080080080080080000161d800800800001465800800800 ⟨-23814599608444341900, 23813932410223935000⟩ ⟨-26892352031007308160, 26891523186120449220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t10 := traceStep (rowOf 4) steps 2 19008824 130767 93 0x80080000162980000148e8008008000016638000015ba80080000153d8008008000016bd80000164280080000167080080000163680080080000163e8008008008000016fc80080080000173b8008008008000017cb80080080000101780080080000102e8008000011208008008008008008000010458000010f98008008000011348008008000010ee800 ⟨-26892352031007308160, 26891523186120449220⟩ ⟨-30208604884455052020, 30207579455589084780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t11 := traceStep (rowOf 4) steps 2 19139591 124411 96 0x158d8008008000017df8004004000014034004000014e240040080080040040080080080000145780000163000146c8000013f08008008004004008000014af80000165c0014c680000152f8008008008008000010bd80080080080000169800153c8000016a40011768008008008000016bd0010ce800800800800800001279800800800800001103800800800800 ⟨-30208604884455052020, 30207579455589084780⟩ ⟨-33591738294309191640, 33590482617530614440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t12 := traceStep (rowOf 4) steps 2 19264002 51482 67 0x100100200300600d01a40040000107b4004004004000016214004004004000010b74004004004000010d14004004004000013454004000013e93e840040040040040040040040000113e40040040040000115b8004004000013a0400400001769800800 ⟨-33591738294309191640, 33590482617530614440⟩ ⟨-35049540785466091500, 35048181328773989040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 4) steps 2 17705860 19315484) :=
  ⟨finishTrace ⟨-6642082529391019200, 6641982615232188840⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c2t0.down (Trail.add c2t1.down c2t2.down)) (Trail.add c2t3.down (Trail.add c2t4.down c2t5.down))) (Trail.add (Trail.add c2t6.down (Trail.add c2t7.down c2t8.down)) (Trail.add (Trail.add c2t9.down c2t10.down) (Trail.add c2t11.down c2t12.down))))⟩
end
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P11
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 8) steps 3 17705860 130493 83 0x80080080080080080080080080080080080080080080080080080080080080080000126980080080080080080080080080080080080000129180080080080080080000100880080080080080080080080080080080080080000158b80080080080080080000132b800800400200100080040020010008004002001001 ⟨-6642115860773216040, 6642010532873020200⟩ ⟨-7777840142258333280, 7777711146728903520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 8) steps 3 17836353 130428 69 0x8008008008008008008008008008008008008008008000017938008008008000012498008008008008008008008008008008008008008008000014ac8008008008008008008008008008000016f0800800800800800800800800800800800800800800800800800 ⟨-7777840142258333280, 7777711146728903520⟩ ⟨-9082583225321799900, 9082432193808827700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 8) steps 3 17966781 130436 73 0x8008008008000010628008008008008008008008008008008008000012328008008008008008008008000016698008008008008008008008008008008008000012668008008008008008008008008008008008008000014688008008008000015b3800800800800800800800800 ⟨-9082583225321799900, 9082432193808827700⟩ ⟨-10557975863163661800, 10557787720237343460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 8) steps 3 18097217 130616 74 0x17e28008008008008008008008008008008008008008008008008008008000013958008008000010038008008008008008008000014708008008000012d8800800800800800800800800800800800800800800800800800800001656800800800001519800800800800800800800 ⟨-10557975863163661800, 10557787720237343460⟩ ⟨-12212759406380612100, 12212525415010766580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 8) steps 3 18227833 129544 72 0x8008008008000017048008008008008008008008008008008008008000016c080080000156d8008008008008008008008000017488008008008008000017f380080000108b80080080080080080000170a800800800800800800800800800800800800800800800800800800 ⟨-12212759406380612100, 12212525415010766580⟩ ⟨-14063154025832932860, 14062867447998780600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 8) steps 3 18357377 130685 75 0x8008008008008008008008008008008008008008008000016d280080080080080080080080080080080000135d8008000017268008008008000013cb800800800800800800800001439800800001598800800800800800800800001703800800800800800800800001081800800800800 ⟨-14063154025832932860, 14062867447998780600⟩ ⟨-16137331148255305800, 16136973713076467580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t6 := traceStep (rowOf 8) steps 3 18488062 130794 79 0x80080000142d80080080080080080080000160580080080080080000171e8008008000017b08000017d980080080080080080080080080000110d8008008008008008000016028008008008008008008008008008008008008008000012ac800800800800001180800800001358800800800800001773 ⟨-16137331148255305800, 16136973713076467580⟩ ⟨-18462403500436672980, 18461962922067717780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t7 := traceStep (rowOf 8) steps 3 18618856 129519 83 0x8000010c38008008000015938008008008000014a48000010198008008008008008008008000015008000011f58008008008008008008008000015f080080080080080080000135f8008008000017968008008008008008000012718008008008008000014aa800800800001392800800800800800001448800800800 ⟨-18462403500436672980, 18461962922067717780⟩ ⟨-21012064883977600440, 21011515050134413140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t8 := traceStep (rowOf 8) steps 3 18748375 130387 82 0x8008008008008008008008000012758000017a18008008008008008008000010608008008008000015cc80080000142180080080080080000165680080000153980080080080080000154780080080080080080080080000177d8008000013d18000017cb8008000010388008008008008008000014bc800800800 ⟨-21012064883977600440, 21011515050134413140⟩ ⟨-23814641399299761780, 23813969316820398660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t9 := traceStep (rowOf 8) steps 3 18878762 130062 92 0x8000010818000012ee80080080080080000146d8008008008008008000010d68000011c18008000012db80080080000132080080080000111980000137c8008008000013c48008008000016eb80080080080080000148a8008008000011948000014f180080080000154180080080000117880080080080080080000161d800800800001465800800800 ⟨-23814641399299761780, 23813969316820398660⟩ ⟨-26892397428420541920, 26891578890475714800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t10 := traceStep (rowOf 8) steps 3 19008824 119830 96 0x4004004004000016634004000015ba40040040040000153d4004004004004004000016bd40040000164240040040040000167080080000163680080080000163e8008008008000016fc80080080000173b8008008008000017cb80080080000101780080080000102e8008000011208008008008008008000010458000010f98008008000011348008008000010ee800 ⟨-26892397428420541920, 26891578890475714800⟩ ⟨-29922506977657699860, 29921496961919575320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t11 := traceStep (rowOf 8) steps 3 19128654 97129 96 0x4004000013f04004004004004004004004004004000014af80000165c0014c640040000152f4004004004004004004004004004000010bd40040040040040040040040000169800153c4004000016a40011768004004008008000016bd0010ce40040080040040040040040040000127940040080040040040040000110380080080080080080000162980000148e800 ⟨-29922506977657699860, 29921496961919575320⟩ ⟨-32533438387351526940, 32532250473295093080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t12 := traceStep (rowOf 8) steps 3 19225783 80787 96 0x4004004000010b74004004004000010d14004004004000013454004000013e93e840040040040040040040040000113e40040040040000115b4004004004000013a04004000013b53b440040040040000158d4004004004004004000013f03ef4004004004000014034004000014e240040040040040040040040040040040040040040000145740040000163000146c ⟨-32533438387351526940, 32532250473295093080⟩ ⟨-34795160835531054420, 34793842380108708540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t13 := traceStep (rowOf 8) steps 3 19306570 8914 19 0x100100200300600d01a40040000107b400400400400001311310400 ⟨-34795160835531054420, 34793842380108708540⟩ ⟨-35049523833841001100, 35048176399854668400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 8) steps 3 17705860 19315484) :=
  ⟨finishTrace ⟨-6642115860773216040, 6642010532873020200⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c3t0.down (Trail.add c3t1.down c3t2.down)) (Trail.add (Trail.add c3t3.down c3t4.down) (Trail.add c3t5.down c3t6.down))) (Trail.add (Trail.add c3t7.down (Trail.add c3t8.down c3t9.down)) (Trail.add (Trail.add c3t10.down c3t11.down) (Trail.add c3t12.down c3t13.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 5) steps 4 17705860 130493 83 0x80080080080080080080080080080080080080080080080080080080080080080000126980080080080080080080080080080080080000129180080080080080080000100880080080080080080080080080080080080080000158b80080080080080080000132b800800400200100080040020010008004002001001 ⟨-6642140844141620160, 6642029671195981440⟩ ⟨-7777857437252376600, 7777730119740495600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 5) steps 4 17836353 130428 69 0x8008008008008008008008008008008008008008008000017938008008008000012498008008008008008008008008008008008008008008000014ac8008008008008008008008008008000016f0800800800800800800800800800800800800800800800800800 ⟨-7777857437252376600, 7777730119740495600⟩ ⟨-9082575092228835540, 9082418997335453700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 5) steps 4 17966781 130436 73 0x8008008008000010628008008008008008008008008008008008000012328008008008008008008008000016698008008008008008008008008008008008000012668008008008008008008008008008008008008000014688008008008000015b3800800800800800800800800 ⟨-9082575092228835540, 9082418997335453700⟩ ⟨-10557961730942705940, 10557766503989050920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 5) steps 4 18097217 130616 74 0x17e28008008008008008008008008008008008008008008008008008008000013958008008000010038008008008008008008000014708008008000012d8800800800800800800800800800800800800800800800800800800001656800800800001519800800800800800800800 ⟨-10557961730942705940, 10557766503989050920⟩ ⟨-12212765046642481860, 12212526691555441020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 5) steps 4 18227833 129544 72 0x8008008008000017048008008008008008008008008008008008008000016c080080000156d8008008008008008008008000017488008008008008000017f380080000108b80080080080080080000170a800800800800800800800800800800800800800800800800800800 ⟨-12212765046642481860, 12212526691555441020⟩ ⟨-14063180537367358320, 14062886110629543180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 5) steps 4 18357377 130685 75 0x8008008008008008008008008008008008008008008000016d280080080080080080080080080080080000135d8008000017268008008008000013cb800800800800800800800001439800800001598800800800800800800800001703800800800800800800800001081800800800800 ⟨-14063180537367358320, 14062886110629543180⟩ ⟨-16137327697503051900, 16136963662132551840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t6 := traceStep (rowOf 5) steps 4 18488062 130794 79 0x80080000142d80080080080080080080000160580080080080080000171e8008008000017b08000017d980080080080080080080080080000110d8008008008008008000016028008008008008008008008008008008008008008000012ac800800800800001180800800001358800800800800001773 ⟨-16137327697503051900, 16136963662132551840⟩ ⟨-18462397717477528920, 18461964528882375480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t7 := traceStep (rowOf 5) steps 4 18618856 129519 83 0x8000010c38008008000015938008008008000014a48000010198008008008008008008008000015008000011f58008008008008008008008000015f080080080080080080000135f8008008000017968008008008008008000012718008008008008000014aa800800800001392800800800800800001448800800800 ⟨-18462397717477528920, 18461964528882375480⟩ ⟨-21012041452725048600, 21011482815430172100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t8 := traceStep (rowOf 5) steps 4 18748375 130387 82 0x8008008008008008008008000012758000017a18008008008008008008000010608008008008000015cc80080000142180080080080080000165680080000153980080080080080000154780080080080080080080080000177d8008000013d18000017cb8008000010388008008008008008000014bc800800800 ⟨-21012041452725048600, 21011482815430172100⟩ ⟨-23814616360569222720, 23813958415550809380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t9 := traceStep (rowOf 5) steps 4 18878762 130062 92 0x8000010818000012ee80080080080080000146d8008008008008008000010d68000011c18008000012db80080080000132080080080000111980000137c8008008000013c48008008000016eb80080080080080000148a8008008000011948000014f180080080000154180080080000117880080080080080080000161d800800800001465800800800 ⟨-23814616360569222720, 23813958415550809380⟩ ⟨-26892404539622090280, 26891576149888302720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t10 := traceStep (rowOf 5) steps 4 19008824 130767 93 0x80080000162980000148e8008008000016638000015ba80080000153d8008008000016bd80000164280080000167080080000163680080080000163e8008008008000016fc80080080000173b8008008008000017cb80080080000101780080080000102e8008000011208008008008008008000010458000010f98008008000011348008008000010ee800 ⟨-26892404539622090280, 26891576149888302720⟩ ⟨-30208552473570384060, 30207526369475126280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t11 := traceStep (rowOf 5) steps 4 19139591 130405 95 0x176980080000158d8008008000017df8008000014038000014e280080080080080080080000145780000163000146c8000013f08008008008008000014af80000165c0014c680000152f8008008008008000010bd80080080080000169800153c8000016a40011768008008008000016bd0010ce800800800800800001279800800800800001103800800800800 ⟨-30208552473570384060, 30207526369475126280⟩ ⟨-33760085694185851560, 33758827600871959320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t12 := traceStep (rowOf 5) steps 4 19269996 45488 59 0x100100200300600d01a40040000107b4004004004000016214004004004000010b74004004004000010d14004008000013454004000013e93e840040040040040040040040000113e40040080000115b8008000013a0800 ⟨-33760085694185851560, 33758827600871959320⟩ ⟨-35049429597992622120, 35048078172756530700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 5) steps 4 17705860 19315484) :=
  ⟨finishTrace ⟨-6642140844141620160, 6642029671195981440⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c4t0.down (Trail.add c4t1.down c4t2.down)) (Trail.add c4t3.down (Trail.add c4t4.down c4t5.down))) (Trail.add (Trail.add c4t6.down (Trail.add c4t7.down c4t8.down)) (Trail.add (Trail.add c4t9.down c4t10.down) (Trail.add c4t11.down c4t12.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 10) steps 5 17705860 130493 83 0x80080080080080080080080080080080080080080080080080080080080080080000126980080080080080080080080080080080080000129180080080080080080000100880080080080080080080080080080080080080000158b80080080080080080000132b800800400200100080040020010008004002001001 ⟨-6642106806883326240, 6642004208166460980⟩ ⟨-7777820759888993940, 7777695674788378080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 10) steps 5 17836353 130428 69 0x8008008008008008008008008008008008008008008000017938008008008000012498008008008008008008008008008008008008008008000014ac8008008008008008008008008008000016f0800800800800800800800800800800800800800800800800800 ⟨-7777820759888993940, 7777695674788378080⟩ ⟨-9082521817735592940, 9082360946222025000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 10) steps 5 17966781 130436 73 0x8008008008000010628008008008008008008008008008008008000012328008008008008008008008000016698008008008008008008008008008008008000012668008008008008008008008008008008008008000014688008008008000015b3800800800800800800800800 ⟨-9082521817735592940, 9082360946222025000⟩ ⟨-10557947193635995440, 10557751723471834980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 10) steps 5 18097217 130616 74 0x17e28008008008008008008008008008008008008008008008008008008000013958008008000010038008008008008008008000014708008008000012d8800800800800800800800800800800800800800800800800800800001656800800800001519800800800800800800800 ⟨-10557947193635995440, 10557751723471834980⟩ ⟨-12212742939906014940, 12212508741848630880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 10) steps 5 18227833 129544 72 0x8008008008000017048008008008008008008008008008008008008000016c080080000156d8008008008008008008008000017488008008008008000017f380080000108b80080080080080080000170a800800800800800800800800800800800800800800800800800800 ⟨-12212742939906014940, 12212508741848630880⟩ ⟨-14063178071895169140, 14062876351446032460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t5 := traceStep (rowOf 10) steps 5 18357377 130685 75 0x8008008008008008008008008008008008008008008000016d280080080080080080080080080080080000135d8008000017268008008008000013cb800800800800800800800001439800800001598800800800800800800800001703800800800800800800800001081800800800800 ⟨-14063178071895169140, 14062876351446032460⟩ ⟨-16137332412043754100, 16136980754005027140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t6 := traceStep (rowOf 10) steps 5 18488062 130794 79 0x80080000142d80080080080080080080000160580080080080080000171e8008008000017b08000017d980080080080080080080080080000110d8008008008008008000016028008008008008008008008008008008008008008000012ac800800800800001180800800001358800800800800001773 ⟨-16137332412043754100, 16136980754005027140⟩ ⟨-18462339141759087960, 18461908768347409260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t7 := traceStep (rowOf 10) steps 5 18618856 129519 83 0x8000010c38008008000015938008008008000014a48000010198008008008008008008008000015008000011f58008008008008008008008000015f080080080080080080000135f8008008000017968008008008008008000012718008008008008000014aa800800800001392800800800800800001448800800800 ⟨-18462339141759087960, 18461908768347409260⟩ ⟨-21011942358494911320, 21011395264917075900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t8 := traceStep (rowOf 10) steps 5 18748375 130387 82 0x8008008008008008008008000012758000017a18008008008008008008000010608008008008000015cc80080000142180080080080080000165680080000153980080080080080000154780080080080080080080080000177d8008000013d18000017cb8008000010388008008008008008000014bc800800800 ⟨-21011942358494911320, 21011395264917075900⟩ ⟨-23814531098265489960, 23813850269928739860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t9 := traceStep (rowOf 10) steps 5 18878762 130062 92 0x8000010818000012ee80080080080080000146d8008008008008008000010d68000011c18008000012db80080080000132080080080000111980000137c8008008000013c48008008000016eb80080080080080000148a8008008000011948000014f180080080000154180080080000117880080080080080080000161d800800800001465800800800 ⟨-23814531098265489960, 23813850269928739860⟩ ⟨-26892393335566782660, 26891572889581925280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t10 := traceStep (rowOf 10) steps 5 19008824 130767 93 0x80080000162980000148e8008008000016638000015ba80080000153d8008008000016bd80000164280080000167080080000163680080080000163e8008008008000016fc80080080000173b8008008008000017cb80080080000101780080080000102e8008000011208008008008008008000010458000010f98008008000011348008008000010ee800 ⟨-26892393335566782660, 26891572889581925280⟩ ⟨-30208639636722032640, 30207632335024096260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t11 := traceStep (rowOf 10) steps 5 19139591 122989 96 0x4004004004004004000013f03ef4004004004000014034004000014e280080080080080080080000145780000163000146c8000013f08008008008008000014af80000165c0014c680000152f8008008008008000010bd80080080080000169800153c8000016a40011768008008008000016bd0010ce800800800800800001279800800800800001103800800800800 ⟨-30208639636722032640, 30207632335024096260⟩ ⟨-33551644300582443000, 33550384167280656480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t12 := traceStep (rowOf 10) steps 5 19262580 52904 63 0x100100200300600d01a40040000107b4004008000016214004004004000010b74004008000010d18008000013458000013e93e840040040040040040040040000113e80080000115b4004008000013a080000176940040040040000158d ⟨-33551644300582443000, 33550384167280656480⟩ ⟨-35049460897135814220, 35048113471219715160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 10) steps 5 17705860 19315484) :=
  ⟨finishTrace ⟨-6642106806883326240, 6642004208166460980⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c5t0.down (Trail.add c5t1.down c5t2.down)) (Trail.add c5t3.down (Trail.add c5t4.down c5t5.down))) (Trail.add (Trail.add c5t6.down (Trail.add c5t7.down c5t8.down)) (Trail.add (Trail.add c5t9.down c5t10.down) (Trail.add c5t11.down c5t12.down))))⟩
end
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P11
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 9) steps 6 17705860 130493 83 0x80080080080080080080080080080080080080080080080080080080080080080000126980080080080080080080080080080080080000129180080080080080080000100880080080080080080080080080080080080080000158b80080080080080080000132b800800400200100080040020010008004002001001 ⟨-6642094951302707400, 6641991541974391260⟩ ⟨-7777816969989576300, 7777687480009480740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 9) steps 6 17836353 130428 69 0x8008008008008008008008008008008008008008008000017938008008008000012498008008008008008008008008008008008008008008000014ac8008008008008008008008008008000016f0800800800800800800800800800800800800800800800800800 ⟨-7777816969989576300, 7777687480009480740⟩ ⟨-9082547429990227200, 9082397371936558740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 9) steps 6 17966781 130436 73 0x8008008008000010628008008008008008008008008008008008000012328008008008008008008008000016698008008008008008008008008008008008000012668008008008008008008008008008008008008000014688008008008000015b3800800800800800800800800 ⟨-9082547429990227200, 9082397371936558740⟩ ⟨-10557958551458788680, 10557767079322879920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 9) steps 6 18097217 130616 74 0x17e28008008008008008008008008008008008008008008008008008008000013958008008000010038008008008008008008000014708008008000012d8800800800800800800800800800800800800800800800800800800001656800800800001519800800800800800800800 ⟨-10557958551458788680, 10557767079322879920⟩ ⟨-12212797756602068220, 12212555765035812060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 9) steps 6 18227833 129544 72 0x8008008008000017048008008008008008008008008008008008008000016c080080000156d8008008008008008008008000017488008008008008000017f380080000108b80080080080080080000170a800800800800800800800800800800800800800800800800800800 ⟨-12212797756602068220, 12212555765035812060⟩ ⟨-14063169436691681040, 14062878510398068680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t5 := traceStep (rowOf 9) steps 6 18357377 130685 75 0x8008008008008008008008008008008008008008008000016d280080080080080080080080080080080000135d8008000017268008008008000013cb800800800800800800800001439800800001598800800800800800800800001703800800800800800800800001081800800800800 ⟨-14063169436691681040, 14062878510398068680⟩ ⟨-16137384491328644880, 16137014049772904820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t6 := traceStep (rowOf 9) steps 6 18488062 130794 79 0x80080000142d80080080080080080080000160580080080080080000171e8008008000017b08000017d980080080080080080080080080000110d8008008008008008000016028008008008008008008008008008008008008008000012ac800800800800001180800800001358800800800800001773 ⟨-16137384491328644880, 16137014049772904820⟩ ⟨-18462371321468849040, 18461927873176140360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t7 := traceStep (rowOf 9) steps 6 18618856 129519 83 0x8000010c38008008000015938008008008000014a48000010198008008008008008008008000015008000011f58008008008008008008008000015f080080080080080080000135f8008008000017968008008008008008000012718008008008008000014aa800800800001392800800800800800001448800800800 ⟨-18462371321468849040, 18461927873176140360⟩ ⟨-21012055821434485920, 21011521429139017980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t8 := traceStep (rowOf 9) steps 6 18748375 130387 82 0x8008008008008008008008000012758000017a18008008008008008008000010608008008008000015cc80080000142180080080080080000165680080000153980080080080080000154780080080080080080080080000177d8008000013d18000017cb8008000010388008008008008008000014bc800800800 ⟨-21012055821434485920, 21011521429139017980⟩ ⟨-23814607818979965960, 23813927292038814840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t9 := traceStep (rowOf 9) steps 6 18878762 130062 92 0x8000010818000012ee80080080080080000146d8008008008008008000010d68000011c18008000012db80080080000132080080080000111980000137c8008008000013c48008008000016eb80080080080080000148a8008008000011948000014f180080080000154180080080000117880080080080080080000161d800800800001465800800800 ⟨-23814607818979965960, 23813927292038814840⟩ ⟨-26892340852763189580, 26891507113885097040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t10 := traceStep (rowOf 9) steps 6 19008824 130767 93 0x80080000162980000148e8008008000016638000015ba80080000153d8008008000016bd80000164280080000167080080000163680080080000163e8008008008000016fc80080080000173b8008008008000017cb80080080000101780080080000102e8008000011208008008008008008000010458000010f98008008000011348008008000010ee800 ⟨-26892340852763189580, 26891507113885097040⟩ ⟨-30208636299596691300, 30207582044122715400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t11 := traceStep (rowOf 9) steps 6 19139591 129455 96 0x3b440040040040000158d8008008000017df8008000014038000014e280080080080080080080000145780000163000146c8000013f08008008008008000014af80000165c0014c680000152f8008008008008000010bd80080080080000169800153c8000016a40011768008008008000016bd0010ce800800800800800001279800800800800001103800800800800 ⟨-30208636299596691300, 30207582044122715400⟩ ⟨-33733412615393954820, 33732153477071680260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t12 := traceStep (rowOf 9) steps 6 19269046 46438 66 0x100100200300600d01a40040000107b4004004004000016214004004004000010b74004004004000010d14004004004000013454004000013e93e840040040040040040040040000113e40040040040000115b4004004004000013a04004000013b5 ⟨-33733412615393954820, 33732153477071680260⟩ ⟨-35049551723938895640, 35048176739887904040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 9) steps 6 17705860 19315484) :=
  ⟨finishTrace ⟨-6642094951302707400, 6641991541974391260⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c6t0.down (Trail.add c6t1.down c6t2.down)) (Trail.add c6t3.down (Trail.add c6t4.down c6t5.down))) (Trail.add (Trail.add c6t6.down (Trail.add c6t7.down c6t8.down)) (Trail.add (Trail.add c6t9.down c6t10.down) (Trail.add c6t11.down c6t12.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 7) steps 7 17705860 130493 83 0x80080080080080080080080080080080080080080080080080080080080080080000126980080080080080080080080080080080080000129180080080080080080000100880080080080080080080080080080080080080000158b80080080080080080000132b800800400200100080040020010008004002001001 ⟨-6642108286706417700, 6642001523571338820⟩ ⟨-7777829576808649260, 7777705765204581780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 7) steps 7 17836353 130428 69 0x8008008008008008008008008008008008008008008000017938008008008000012498008008008008008008008008008008008008008008000014ac8008008008008008008008008008000016f0800800800800800800800800800800800800800800800800800 ⟨-7777829576808649260, 7777705765204581780⟩ ⟨-9082581740792870520, 9082424687576057160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 7) steps 7 17966781 130436 73 0x8008008008000010628008008008008008008008008008008008000012328008008008008008008008000016698008008008008008008008008008008008000012668008008008008008008008008008008008008000014688008008008000015b3800800800800800800800800 ⟨-9082581740792870520, 9082424687576057160⟩ ⟨-10557933437611023660, 10557739799241933060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 7) steps 7 18097217 130616 74 0x17e28008008008008008008008008008008008008008008008008008008000013958008008000010038008008008008008008000014708008008000012d8800800800800800800800800800800800800800800800800800800001656800800800001519800800800800800800800 ⟨-10557933437611023660, 10557739799241933060⟩ ⟨-12212735805902443560, 12212504379205872840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 7) steps 7 18227833 129544 72 0x8008008008000017048008008008008008008008008008008008008000016c080080000156d8008008008008008008008000017488008008008008000017f380080000108b80080080080080080000170a800800800800800800800800800800800800800800800800800800 ⟨-12212735805902443560, 12212504379205872840⟩ ⟨-14063182872598369440, 14062885331009243400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t5 := traceStep (rowOf 7) steps 7 18357377 130685 75 0x8008008008008008008008008008008008008008008000016d280080080080080080080080080080080000135d8008000017268008008008000013cb800800800800800800800001439800800001598800800800800800800800001703800800800800800800800001081800800800800 ⟨-14063182872598369440, 14062885331009243400⟩ ⟨-16137435992522949300, 16137078937843797780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t6 := traceStep (rowOf 7) steps 7 18488062 130794 79 0x80080000142d80080080080080080080000160580080080080080000171e8008008000017b08000017d980080080080080080080080080000110d8008008008008008000016028008008008008008008008008008008008008008000012ac800800800800001180800800001358800800800800001773 ⟨-16137435992522949300, 16137078937843797780⟩ ⟨-18462396884307856620, 18461963445466647960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t7 := traceStep (rowOf 7) steps 7 18618856 129519 83 0x8000010c38008008000015938008008008000014a48000010198008008008008008008008000015008000011f58008008008008008008008000015f080080080080080080000135f8008008000017968008008008008008000012718008008008008000014aa800800800001392800800800800800001448800800800 ⟨-18462396884307856620, 18461963445466647960⟩ ⟨-21012063467137924020, 21011519153194454640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t8 := traceStep (rowOf 7) steps 7 18748375 130387 82 0x8008008008008008008008000012758000017a18008008008008008008000010608008008008000015cc80080000142180080080080080000165680080000153980080080080080000154780080080080080080080080000177d8008000013d18000017cb8008000010388008008008008008000014bc800800800 ⟨-21012063467137924020, 21011519153194454640⟩ ⟨-23814663704478618720, 23813987554327841640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t9 := traceStep (rowOf 7) steps 7 18878762 130062 92 0x8000010818000012ee80080080080080000146d8008008008008008000010d68000011c18008000012db80080080000132080080080000111980000137c8008008000013c48008008000016eb80080080080080000148a8008008000011948000014f180080080000154180080080000117880080080080080080000161d800800800001465800800800 ⟨-23814663704478618720, 23813987554327841640⟩ ⟨-26892390482845101900, 26891562316621249380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t10 := traceStep (rowOf 7) steps 7 19008824 130767 93 0x80080000162980000148e8008008000016638000015ba80080000153d8008008000016bd80000164280080000167080080000163680080080000163e8008008008000016fc80080080000173b8008008008000017cb80080080000101780080080000102e8008000011208008008008008008000010458000010f98008008000011348008008000010ee800 ⟨-26892390482845101900, 26891562316621249380⟩ ⟨-30208535020006812000, 30207507669908454060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t11 := traceStep (rowOf 7) steps 7 19139591 130405 95 0x176980080000158d8008008000017df8008000014038000014e280080080080080080080000145780000163000146c8000013f08008008008008000014af80000165c0014c680000152f8008008008008000010bd80080080080000169800153c8000016a40011768008008008000016bd0010ce800800800800800001279800800800800001103800800800800 ⟨-30208535020006812000, 30207507669908454060⟩ ⟨-33760125465929687580, 33758858745078244680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t12 := traceStep (rowOf 7) steps 7 19269996 45488 49 0x100100200300600d01a40040000107b4004008000016218008000010b78008000010d18008000013458000017d140040080040040040040000113e80080000115b8008000013a0800 ⟨-33760125465929687580, 33758858745078244680⟩ ⟨-35049513636046088340, 35048154666093545760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 7) steps 7 17705860 19315484) :=
  ⟨finishTrace ⟨-6642108286706417700, 6642001523571338820⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c7t0.down (Trail.add c7t1.down c7t2.down)) (Trail.add c7t3.down (Trail.add c7t4.down c7t5.down))) (Trail.add (Trail.add c7t6.down (Trail.add c7t7.down c7t8.down)) (Trail.add (Trail.add c7t9.down c7t10.down) (Trail.add c7t11.down c7t12.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 3) steps 8 17705860 130493 83 0x80080080080080080080080080080080080080080080080080080080080080080000126980080080080080080080080080080080080000129180080080080080080000100880080080080080080080080080080080080080000158b80080080080080080000132b800800400200100080040020010008004002001001 ⟨-6642128978235398760, 6642028826130417720⟩ ⟨-7777866673585471260, 7777734936241084920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 3) steps 8 17836353 130428 69 0x8008008008008008008008008008008008008008008000017938008008008000012498008008008008008008008008008008008008008008000014ac8008008008008008008008008008000016f0800800800800800800800800800800800800800800800800800 ⟨-7777866673585471260, 7777734936241084920⟩ ⟨-9082571920210503120, 9082418202348293460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 3) steps 8 17966781 130436 73 0x8008008008000010628008008008008008008008008008008008000012328008008008008008008008000016698008008008008008008008008008008008000012668008008008008008008008008008008008008000014688008008008000015b3800800800800800800800800 ⟨-9082571920210503120, 9082418202348293460⟩ ⟨-10557925447378300740, 10557739501044701280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 3) steps 8 18097217 130616 74 0x17e28008008008008008008008008008008008008008008008008008008000013958008008000010038008008008008008008000014708008008000012d8800800800800800800800800800800800800800800800800800800001656800800800001519800800800800800800800 ⟨-10557925447378300740, 10557739501044701280⟩ ⟨-12212726362180039080, 12212495509644786720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 3) steps 8 18227833 129544 72 0x8008008008000017048008008008008008008008008008008008008000016c080080000156d8008008008008008008008000017488008008008008000017f380080000108b80080080080080080000170a800800800800800800800800800800800800800800800800800800 ⟨-12212726362180039080, 12212495509644786720⟩ ⟨-14063170740265737300, 14062884493976529120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t5 := traceStep (rowOf 3) steps 8 18357377 130685 75 0x8008008008008008008008008008008008008008008000016d280080080080080080080080080080080000135d8008000017268008008008000013cb800800800800800800800001439800800001598800800800800800800800001703800800800800800800800001081800800800800 ⟨-14063170740265737300, 14062884493976529120⟩ ⟨-16137351474370882560, 16136992307582742540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t6 := traceStep (rowOf 3) steps 8 18488062 130794 79 0x80080000142d80080080080080080080000160580080080080080000171e8008008000017b08000017d980080080080080080080080080000110d8008008008008008000016028008008008008008008008008008008008008008000012ac800800800800001180800800001358800800800800001773 ⟨-16137351474370882560, 16136992307582742540⟩ ⟨-18462397265696566980, 18461959549386149580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t7 := traceStep (rowOf 3) steps 8 18618856 129519 83 0x8000010c38008008000015938008008008000014a48000010198008008008008008008008000015008000011f58008008008008008008008000015f080080080080080080000135f8008008000017968008008008008008000012718008008008008000014aa800800800001392800800800800800001448800800800 ⟨-18462397265696566980, 18461959549386149580⟩ ⟨-21011982282255814080, 21011427015142940040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t8 := traceStep (rowOf 3) steps 8 18748375 130387 82 0x8008008008008008008008000012758000017a18008008008008008008000010608008008008000015cc80080000142180080080080080000165680080000153980080080080080000154780080080080080080080080000177d8008000013d18000017cb8008000010388008008008008008000014bc800800800 ⟨-21011982282255814080, 21011427015142940040⟩ ⟨-23814594519963789780, 23813911304976485280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t9 := traceStep (rowOf 3) steps 8 18878762 130062 92 0x8000010818000012ee80080080080080000146d8008008008008008000010d68000011c18008000012db80080080000132080080080000111980000137c8008008000013c48008008000016eb80080080080080000148a8008008000011948000014f180080080000154180080080000117880080080080080080000161d800800800001465800800800 ⟨-23814594519963789780, 23813911304976485280⟩ ⟨-26892223899077396160, 26891396259741071940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t10 := traceStep (rowOf 3) steps 8 19008824 126671 96 0x162940040000148e8004004004004000016638000015ba40040040040000153d8008008000016bd80000164280080000167080080000163680080080000163e8008008008000016fc80080080000173b8008008008000017cb80080080000101780080080000102e8008000011208008008008008008000010458000010f98008008000011348008008000010ee800 ⟨-26892223899077396160, 26891396259741071940⟩ ⟨-30101310369195415140, 30100300642316930760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t11 := traceStep (rowOf 3) steps 8 19135495 120941 96 0x13f03ef4004004004000014034004000014e240040040040080080080080080000145780000163000146c8000013f08008008008008000014af80000165c0014c680000152f8008008008008000010bd80080080080000169800153c8000016a40011768008008008000016bd0010ce800800800800800001279800800800800001103800800800800400400400400 ⟨-30101310369195415140, 30100300642316930760⟩ ⟨-33379939552125684840, 33378703347161019960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t12 := traceStep (rowOf 3) steps 8 19256436 59048 76 0x100100200300600d01a40040000107b4004004004000016214004004004000010b74004004004000010d14004004004000013454004000017d180080040040040040000113e40040040040000115b4004004004000013a04004000013b53b440040040040000158d400400400400400400 ⟨-33379939552125684840, 33378703347161019960⟩ ⟨-35049455083898536680, 35048108039310119040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 3) steps 8 17705860 19315484) :=
  ⟨finishTrace ⟨-6642128978235398760, 6642028826130417720⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c8t0.down (Trail.add c8t1.down c8t2.down)) (Trail.add c8t3.down (Trail.add c8t4.down c8t5.down))) (Trail.add (Trail.add c8t6.down (Trail.add c8t7.down c8t8.down)) (Trail.add (Trail.add c8t9.down c8t10.down) (Trail.add c8t11.down c8t12.down))))⟩
end
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P11
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 6) steps 9 17705860 130493 83 0x80080080080080080080080080080080080080080080080080080080080080080000126980080080080080080080080080080080080000129180080080080080080000100880080080080080080080080080080080080080000158b80080080080080080000132b800800400200100080040020010008004002001001 ⟨-6642092746392741120, 6641991999360330060⟩ ⟨-7777827398029702440, 7777702230504273480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 6) steps 9 17836353 130428 69 0x8008008008008008008008008008008008008008008000017938008008008000012498008008008008008008008008008008008008008008000014ac8008008008008008008008008008000016f0800800800800800800800800800800800800800800800800800 ⟨-7777827398029702440, 7777702230504273480⟩ ⟨-9082544635315647300, 9082388246126217540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 6) steps 9 17966781 130436 73 0x8008008008000010628008008008008008008008008008008008000012328008008008008008008008000016698008008008008008008008008008008008000012668008008008008008008008008008008008008000014688008008008000015b3800800800800800800800800 ⟨-9082544635315647300, 9082388246126217540⟩ ⟨-10557895748848218960, 10557702125693876580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 6) steps 9 18097217 130616 74 0x17e28008008008008008008008008008008008008008008008008008008000013958008008000010038008008008008008008000014708008008000012d8800800800800800800800800800800800800800800800800800800001656800800800001519800800800800800800800 ⟨-10557895748848218960, 10557702125693876580⟩ ⟨-12212698779092037240, 12212457223925550480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 6) steps 9 18227833 129544 72 0x8008008008000017048008008008008008008008008008008008008000016c080080000156d8008008008008008008008000017488008008008008000017f380080000108b80080080080080080000170a800800800800800800800800800800800800800800800800800800 ⟨-12212698779092037240, 12212457223925550480⟩ ⟨-14063086326662837520, 14062796957759340000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 6) steps 9 18357377 130685 75 0x8008008008008008008008008008008008008008008000016d280080080080080080080080080080080000135d8008000017268008008008000013cb800800800800800800800001439800800001598800800800800800800800001703800800800800800800800001081800800800800 ⟨-14063086326662837520, 14062796957759340000⟩ ⟨-16137358688671043460, 16136995421971625880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t6 := traceStep (rowOf 6) steps 9 18488062 130794 79 0x80080000142d80080080080080080080000160580080080080080000171e8008008000017b08000017d980080080080080080080080080000110d8008008008008008000016028008008008008008008008008008008008008008000012ac800800800800001180800800001358800800800800001773 ⟨-16137358688671043460, 16136995421971625880⟩ ⟨-18462431640980662020, 18461993596247030760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t7 := traceStep (rowOf 6) steps 9 18618856 129519 83 0x8000010c38008008000015938008008008000014a48000010198008008008008008008008000015008000011f58008008008008008008008000015f080080080080080080000135f8008008000017968008008008008008000012718008008008008000014aa800800800001392800800800800800001448800800800 ⟨-18462431640980662020, 18461993596247030760⟩ ⟨-21012081809923236060, 21011536495996278540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t8 := traceStep (rowOf 6) steps 9 18748375 130387 82 0x8008008008008008008008000012758000017a18008008008008008008000010608008008008000015cc80080000142180080080080080000165680080000153980080080080080000154780080080080080080080080000177d8008000013d18000017cb8008000010388008008008008008000014bc800800800 ⟨-21012081809923236060, 21011536495996278540⟩ ⟨-23814630082393019100, 23813963629511202000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t9 := traceStep (rowOf 6) steps 9 18878762 130062 92 0x8000010818000012ee80080080080080000146d8008008008008008000010d68000011c18008000012db80080080000132080080080000111980000137c8008008000013c48008008000016eb80080080080080000148a8008008000011948000014f180080080000154180080080000117880080080080080080000161d800800800001465800800800 ⟨-23814630082393019100, 23813963629511202000⟩ ⟨-26892445985380847760, 26891618825128021860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t10 := traceStep (rowOf 6) steps 9 19008824 130767 93 0x80080000162980000148e8008008000016638000015ba80080000153d8008008000016bd80000164280080000167080080000163680080080000163e8008008008000016fc80080080000173b8008008008000017cb80080080000101780080080000102e8008000011208008008008008008000010458000010f98008008000011348008008000010ee800 ⟨-26892445985380847760, 26891618825128021860⟩ ⟨-30208693366122638640, 30207670887373500780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t11 := traceStep (rowOf 6) steps 9 19139591 130405 96 0x176980040040000158d8008008000017df8008000014038000014e280080080080080080080000145780000163000146c8000013f08008008008008000014af80000165c0014c680000152f8008008008008000010bd80080080080000169800153c8000016a40011768008008008000016bd0010ce800800800800800001279800800800800001103800800800800 ⟨-30208693366122638640, 30207670887373500780⟩ ⟨-33760177075996042560, 33758921645342855220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t12 := traceStep (rowOf 6) steps 9 19269996 45488 48 0x100100200300600d01a40040000107b8008000016218008000010b78008000010d18008000013458000017d180080080080000113e80080000115b4004004004000013a0400400 ⟨-33760177075996042560, 33758921645342855220⟩ ⟨-35049510402446629320, 35048159715387727020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 6) steps 9 17705860 19315484) :=
  ⟨finishTrace ⟨-6642092746392741120, 6641991999360330060⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c9t0.down (Trail.add c9t1.down c9t2.down)) (Trail.add c9t3.down (Trail.add c9t4.down c9t5.down))) (Trail.add (Trail.add c9t6.down (Trail.add c9t7.down c9t8.down)) (Trail.add (Trail.add c9t9.down c9t10.down) (Trail.add c9t11.down c9t12.down))))⟩
end
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to conclude the uniform inequality for all units of the prime modulus 11. -/

namespace Astra.P11
open Goldbach.PrimePilot Astra.Law Astra.Meter Astra.Final

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem all_rows : ∀ c<10, Completed (rowOf (Q11.g.residue c)) steps c 17705860 19315484 := by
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bound : ∀ a : ℕ, a<11 → a.Coprime 11 → ∀ x : ℕ, 10^11<x → x≤10^12 →
    |Abel.psi 11 a x - (x:ℝ)/↑(Nat.totient 11)|≤4*Real.sqrt x := by
  letI : NeZero plan11.q := ⟨by decide⟩
  exact finish_prime (s:=plan11) (g:=Q11.g) (f:=Q11.fast) (ρ:=Q11.rho) (E:=221)
    (first:=17705860) (limit:=19315484) aligns (by decide) Q11.correct Q11.uniform
    Q11.budget Q11.table_ok (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) steps ready all_rows

end Astra.P11
end
