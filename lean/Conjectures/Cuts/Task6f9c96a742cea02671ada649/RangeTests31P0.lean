import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms31P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows31
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells31P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells31P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells31P2

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P31
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 30 335872 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 30 335872 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 30 335872 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At9 : PLift (load2 9 20 = reload 30 335872 raw2 9 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0 ∧ bill2C7.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 30 335872 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 30 335872 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 30 335872 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P31

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P31
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan31 Q31.g := by
  refine ⟨?_,rfl,Q31.valid,Q31.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 82 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 30 335872 (shard 335872 0 (series plan31 Q31.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=82) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 30 335872 (shard 335872 0 (series plan31 Q31.g 1)) ∧
    fee1 0 = size 30 335872 (shard 335872 0 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 335872 0 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 82 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 30 335872 (shard 335872 1 (series plan31 Q31.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=82) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 30 335872 (shard 335872 1 (series plan31 Q31.g 1)) ∧
    fee1 1 = size 30 335872 (shard 335872 1 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 335872 1 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 82 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 30 335872 (shard 335872 2 (series plan31 Q31.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=82) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 30 335872 (shard 335872 2 (series plan31 Q31.g 1)) ∧
    fee1 2 = size 30 335872 (shard 335872 2 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 335872 2 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 82 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 30 335872 (shard 335872 3 (series plan31 Q31.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=82) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 30 335872 (shard 335872 3 (series plan31 Q31.g 1)) ∧
    fee1 3 = size 30 335872 (shard 335872 3 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 335872 3 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 82 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 30 335872 (shard 335872 4 (series plan31 Q31.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=82) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 30 335872 (shard 335872 4 (series plan31 Q31.g 1)) ∧
    fee1 4 = size 30 335872 (shard 335872 4 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 335872 4 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 82 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 30 335872 (shard 335872 5 (series plan31 Q31.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=82) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 30 335872 (shard 335872 5 (series plan31 Q31.g 1)) ∧
    fee1 5 = size 30 335872 (shard 335872 5 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 335872 5 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 82 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 30 335872 (shard 335872 6 (series plan31 Q31.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=82) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 30 335872 (shard 335872 6 (series plan31 Q31.g 1)) ∧
    fee1 6 = size 30 335872 (shard 335872 6 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 335872 6 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 82 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 30 335872 (shard 335872 7 (series plan31 Q31.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=82) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 30 335872 (shard 335872 7 (series plan31 Q31.g 1)) ∧
    fee1 7 = size 30 335872 (shard 335872 7 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 335872 7 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 82 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 30 335872 (shard 335872 8 (series plan31 Q31.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=82) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 30 335872 (shard 335872 8 (series plan31 Q31.g 1)) ∧
    fee1 8 = size 30 335872 (shard 335872 8 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 335872 8 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 82 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 30 335872 (shard 335872 9 (series plan31 Q31.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=82) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 30 335872 (shard 335872 9 (series plan31 Q31.g 1)) ∧
    fee1 9 = size 30 335872 (shard 335872 9 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 335872 9 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 82 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 30 335872 (shard 335872 10 (series plan31 Q31.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=82) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 30 335872 (shard 335872 10 (series plan31 Q31.g 1)) ∧
    fee1 10 = size 30 335872 (shard 335872 10 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 335872 10 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved10.trans h.1,h.2⟩

theorem onPage11 : source 11 = panel 82 11 plate11 := rfl
theorem atomPage11 : source 11 20 = plate 20 30 335872 (shard 335872 11 (series plan31 Q31.g 1)) :=
  (congrFun onPage11 20).trans (sourceBlock aligns (n:=82) (i:=11) plate11)
theorem rootPage11 : load1 11 20 = plate 20 30 335872 (shard 335872 11 (series plan31 Q31.g 1)) ∧
    fee1 11 = size 30 335872 (shard 335872 11 (series plan31 Q31.g 1)) := by
  have h := inventory_item (z:=root11.val) (x:=source 11 20) (f:=(shard 335872 11 (series plan31 Q31.g 1))) (m:=335872) (h:=30) (fee:=fee1 11)
    (by decide) (by unfold Room; decide) (oneBound aligns 335872 11) key11
    atomPage11 root11.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved11.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 30 335872 14 (series plan31 Q31.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=335872) (i:=12) (by decide)
    exact ⟨(past 12 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=335872) (i:=13) (by decide)
    exact ⟨(past 13 (by decide)).trans h.1,h.2⟩
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P31
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 30 335872 8 (series plan31 Q31.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan31 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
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
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P31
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
end Astra.P31
namespace Astra.P31
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 30 335872 14 3930732 4439037 11 (series plan31 Q31.g 1) (series plan31 Q31.g 1) raw2 := by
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
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 30 335872 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At2 : PLift (load2 2 20 = reload 30 335872 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At5 : PLift (load2 5 20 = reload 30 335872 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At6 : PLift (load2 6 20 = reload 30 335872 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At7 : PLift (load2 7 20 = reload 30 335872 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At8 : PLift (load2 8 20 = reload 30 335872 raw2 8 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At10 : PLift (load2 10 20 = reload 30 335872 raw2 10 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<11, load2 i 20 = reload 30 335872 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact branchStamp2At2.down
  · exact joined2At3.down
  · exact joined2At4.down
  · exact branchStamp2At5.down
  · exact branchStamp2At6.down
  · exact branchStamp2At7.down
  · exact branchStamp2At8.down
  · exact joined2At9.down
  · exact branchStamp2At10.down
theorem available2 : Inventory 30 335872 11 (series plan31 Q31.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 30 335872 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P31
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 30 335872 8 (series plan31 Q31.g 2) book2 := by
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
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P31.Half3B1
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
end Astra.P31.Half3B1
namespace Astra.P31.Half3B0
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
end Astra.P31.Half3B0
namespace Astra.P31
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 30 335872 11 3100436 3608742 6
    (partField 335872 7 false (series plan31 Q31.g 1)) (series plan31 Q31.g 2) Half3B0.raw := by
  have l : Inventory 30 335872 11 (series plan31 Q31.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 30 335872 11 (series plan31 Q31.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=30) (s:=6) z3R6.property)
    · exact onlyPrice (v:=Half3B0.raw 7) (s:=7) (e:=8)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=30) (s:=7) Half3B0.stored7.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg8) Half3B0.stored8.property Half3B0.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 30 335872 11 3100436 3608742 0
    (partField 335872 7 true (series plan31 Q31.g 1)) (series plan31 Q31.g 2) Half3B1.raw := by
  have l : Inventory 30 335872 11 (series plan31 Q31.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 30 335872 11 (series plan31 Q31.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=30) (s:=6) Half3B1.stored6.property)
    · exact onlyPrice (v:=Half3B1.raw 7) (s:=7) (e:=8)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=30) (s:=7) Half3B1.stored7.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg8) Half3B1.stored8.property Half3B1.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 30 335872 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 30 335872 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 30 335872 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At4 : PLift (load3 4 20 = reload 30 335872 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<6, load3 i 20 = reload 30 335872 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact branchStamp3At3.down
  · exact branchStamp3At4.down
  · exact joined3At5.down
theorem available3 : Inventory 30 335872 6 (series plan31 Q31.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 30 335872 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P31
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 30 335872 3 (series plan31 Q31.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P31
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P31
namespace Astra.P31
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 30 335872 6 1439844 1948152 0 (series plan31 Q31.g 2) (series plan31 Q31.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=30) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=30) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=30) (s:=2) z5R2.property)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P31
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P31
namespace Astra.P31
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 30 335872 4 609548 1117857 0 (series plan31 Q31.g 3) (series plan31 Q31.g 3) raw6 := by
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
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P31
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R8 : PLift (z4R8.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P31
namespace Astra.P31
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 30 335872 9 2270140 2778447 1 (series plan31 Q31.g 2) (series plan31 Q31.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=30) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=30) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=30) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=30) (s:=4) z4R4.property)
    · exact Or.inl (accepted (r:=route4R5) z4R5.property pass4R5.down)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)
    · exact Or.inl (accepted (r:=route4R8) z4R8.property pass4R8.down)

theorem available4 : Inventory 30 335872 1 (series plan31 Q31.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P31
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P31
namespace Astra.P31
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 30 335872 1 0 287562 0 (series plan31 Q31.g 3) (series plan31 Q31.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P31
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<12, heads 30 335872 20 335872 (load1 i 20)=initialValues i := by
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
theorem response1 : Responds 30 830295 5591323 6099627 (series plan31 Q31.g 1) (steps 1) := by
  refine initialRows (n:=12) (m:=335872) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan31 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 19*(830295+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 30 1660590 5591322 6099627 (series plan31 Q31.g 2) (steps 2) := by
  have bits : ∀ s : Fin 14, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=5591322) (e:=6099627) (b:=1660590) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 30 2490885 5591321 6099627 (series plan31 Q31.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 11, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 11, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 30 (partField 335872 7 false (series plan31 Q31.g 1)) (series plan31 Q31.g 2)) (a:=5591321) (e:=6099627) (b:=2490885) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 30 (partField 335872 7 true (series plan31 Q31.g 1)) (series plan31 Q31.g 2)) (a:=5591321) (e:=6099627) (b:=2490885) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 335872 7 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=5591321) (e:=6099627) (b:=2490885) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=5591321) (e:=6099627) (b:=2490885) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 30 3321180 5591320 6099627 (series plan31 Q31.g 4) (steps 4) := by
  have bits : ∀ s : Fin 9, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=5591320) (e:=6099627) (b:=3321180) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 30 4151475 5591319 6099627 (series plan31 Q31.g 5) (steps 5) := by
  have bits : ∀ s : Fin 6, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=5591319) (e:=6099627) (b:=4151475) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 30 4981770 5591318 6099627 (series plan31 Q31.g 6) (steps 6) := by
  have bits : ∀ s : Fin 4, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=5591318) (e:=6099627) (b:=4981770) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 30 5812065 5591317 6099627 (series plan31 Q31.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=5591317) (e:=6099627) (b:=5812065) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 30 (k*830295) (5591324-k) 6099627 (series plan31 Q31.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P31
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨30,19,141,Q31.budget a,boundary⟩
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P31
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699185231372624220, 699150083735707800⟩ ⟨-1125703952168255460, 1125639169101785100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125703952168255460, 1125639169101785100⟩ ⟨-1726283672244259380, 1726163627430814740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726283672244259380, 1726163627430814740⟩ ⟨-2405073877440320520, 2404867020853194240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 5947933 70100 96 0x12094004000013ce3cd00151b00178340040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c80000179f80000118180000152d80080080000134d001417400400400400001239800 ⟨-2405073877440320520, 2404867020853194240⟩ ⟨-2956426367697110280, 2956131075348177300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 6018033 61981 96 0x3c40013ca00133a4004004004000013e40011f40013eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b0016dc00113b4004000014a600170700171500118a4004000014134004000011c8400400001463400400 ⟨-2956426367697110280, 2956131075348177300⟩ ⟨-3504847559699994480, 3504435408829052040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 6080014 19613 41 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e00149240040000157100157b0013ab0013b23b20011544004000013c5 ⟨-3504847559699994480, 3504435408829052040⟩ ⟨-3689566270164360180, 3689113163099527380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 5591324 6099627) :=
  ⟨finishTrace ⟨-699185231372624220, 699150083735707800⟩ (by decide +kernel)
    (Trail.add (Trail.add c0t0.down (Trail.add c0t1.down c0t2.down)) (Trail.add c0t3.down (Trail.add c0t4.down c0t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 3) steps 1 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699179577575763060, 699145087465833540⟩ ⟨-1125710158854835680, 1125645253282897200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 3) steps 1 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125710158854835680, 1125645253282897200⟩ ⟨-1726292462917896300, 1726172027886197220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 3) steps 1 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726292462917896300, 1726172027886197220⟩ ⟨-2405070527465534040, 2404862017064824380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 3) steps 1 5947933 67530 96 0x13ce3cd00151b00178340040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040080000134d001417800800001239800 ⟨-2405070527465534040, 2404862017064824380⟩ ⟨-2935043255410926240, 2934752186927644860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 3) steps 1 6015463 63586 96 0x3ca00133a4004004004000013e40011f40013eb0015e040040000140000120200140800164440040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b0016dc00113b4004000014a600170700171500118a4004000014134004000011c8400400001463400400001209400400 ⟨-2935043255410926240, 2934752186927644860⟩ ⟨-3495897204595900440, 3495490107565756440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 3) steps 1 6079049 20578 43 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e00149240040000157100157b0013ab0013b23b20011544004000013c53c4001 ⟨-3495897204595900440, 3495490107565756440⟩ ⟨-3689573516874001260, 3689122976665593180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 3) steps 1 5591324 6099627) :=
  ⟨finishTrace ⟨-699179577575763060, 699145087465833540⟩ (by decide +kernel)
    (Trail.add (Trail.add c1t0.down (Trail.add c1t1.down c1t2.down)) (Trail.add c1t3.down (Trail.add c1t4.down c1t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 9) steps 2 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699174298875693900, 699139890952177080⟩ ⟨-1125690872394154500, 1125622784504010660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 9) steps 2 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125690872394154500, 1125622784504010660⟩ ⟨-1726277705662586580, 1726154134216358700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 9) steps 2 5843210 104722 96 0x6e10015ef40040000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726277705662586580, 1726154134216358700⟩ ⟨-2405027472284393040, 2404817345716187640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 9) steps 2 5947932 64275 96 0x178340040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417400400400400001239400400001 ⟨-2405027472284393040, 2404817345716187640⟩ ⟨-2908065213826994340, 2907778033992356700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 9) steps 2 6012207 61973 96 0x4000013e40011f40013eb0015e040040000140000120200140800164440040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b0016dc00113b4004000014a600138438300138b38a00118a4004000014134004000011c840040000146340040000120940040000179b00151b ⟨-2908065213826994340, 2907778033992356700⟩ ⟨-3450945986322185820, 3450557253397902900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 9) steps 2 6074180 25447 51 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a300154f00138e00149240040000157100157b0013ab0013b23b20011544004000013c53c40013ca00133a400400400 ⟨-3450945986322185820, 3450557253397902900⟩ ⟨-3689562942090185160, 3689097553488703020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 9) steps 2 5591324 6099627) :=
  ⟨finishTrace ⟨-699174298875693900, 699139890952177080⟩ (by decide +kernel)
    (Trail.add (Trail.add c2t0.down (Trail.add c2t1.down c2t2.down)) (Trail.add c2t3.down (Trail.add c2t4.down c2t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 27) steps 3 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699185930073650880, 699150291621019140⟩ ⟨-1125705175850348520, 1125639530554473900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 27) steps 3 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125705175850348520, 1125639530554473900⟩ ⟨-1726291610351088900, 1726173327625068420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 27) steps 3 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726291610351088900, 1726173327625068420⟩ ⟨-2405077607350068840, 2404869349291330740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 27) steps 3 5947933 67530 96 0x13ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c48000016d080000110240040000130600112340040000113c40040000179f40040000118180000152d40040040040040040000134d001417800400400001239400400 ⟨-2405077607350068840, 2404869349291330740⟩ ⟨-2935043799041120760, 2934749057034131400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 27) steps 3 6015463 60765 96 0x4004004000013e40011f40013eb0015e040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c8400400001463400400001209400400 ⟨-2935043799041120760, 2934749057034131400⟩ ⟨-3469764706363637640, 3469363474011337140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 27) steps 3 6076228 23399 47 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e00149240040000157100157b0013ab0013b23b20011544004000013c53c40013ca00133a400 ⟨-3469764706363637640, 3469363474011337140⟩ ⟨-3689587564713217020, 3689128514087570820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 27) steps 3 5591324 6099627) :=
  ⟨finishTrace ⟨-699185930073650880, 699150291621019140⟩ (by decide +kernel)
    (Trail.add (Trail.add c3t0.down (Trail.add c3t1.down c3t2.down)) (Trail.add c3t3.down (Trail.add c3t4.down c3t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 19) steps 4 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699178840155508020, 699145021679622000⟩ ⟨-1125707537557691760, 1125640871501183940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 19) steps 4 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125707537557691760, 1125640871501183940⟩ ⟨-1726285511774301240, 1726164075489389760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 19) steps 4 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726285511774301240, 1726164075489389760⟩ ⟨-2405060079844553880, 2404850095602694320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 19) steps 4 5947933 74296 96 0x4000014634004000012094004000013ce3cd00151b00178340040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d080000110280000130600112380000113c80000179f80000118180000152d80080080000134d001417800800001239800 ⟨-2405060079844553880, 2404850095602694320⟩ ⟨-2991645876624888000, 2991336943022502900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 19) steps 4 6022229 58751 96 0x13c53c40013ca00133a4004004004000013e40011f40013eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c8400 ⟨-2991645876624888000, 2991336943022502900⟩ ⟨-3513840705191433120, 3513428248778835240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 19) steps 4 6080980 18647 41 0x100100100300500a0150290530a614b00129a29a00137e37e0015470012a82a700138e00149240040000157100157b0013ab0013b23b2001154400400 ⟨-3513840705191433120, 3513428248778835240⟩ ⟨-3689584153755038700, 3689130518880294600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 19) steps 4 5591324 6099627) :=
  ⟨finishTrace ⟨-699178840155508020, 699145021679622000⟩ (by decide +kernel)
    (Trail.add (Trail.add c4t0.down (Trail.add c4t1.down c4t2.down)) (Trail.add c4t3.down (Trail.add c4t4.down c4t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 26) steps 5 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699178292831360160, 699143748712868760⟩ ⟨-1125693137727585000, 1125630936522154860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 26) steps 5 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125693137727585000, 1125630936522154860⟩ ⟨-1726285960277812920, 1726162145900756760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 26) steps 5 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726285960277812920, 1726162145900756760⟩ ⟨-2405069823275884800, 2404862759343826320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 26) steps 5 5947933 74296 96 0x4000014634004000012094004000013ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010908000012de0010ae8000010c48000016d040040000110240040000130600112380000113c80000179f80000118180000152d80080080000134d001417800800001239800 ⟨-2405069823275884800, 2404862759343826320⟩ ⟨-2991631864454102520, 2991324402924856740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 26) steps 5 6022229 60799 96 0x4004000013c53c40013ca00133a4004004004000013e40011f40013eb0012f02f040040000140000120200140800164440040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b0016dc00113b4004000014a600138438300138b38a00118a4004000014134004000011c8400 ⟨-2991631864454102520, 2991324402924856740⟩ ⟨-3532915628173330140, 3532496589093493560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t5 := traceStep (rowOf 26) steps 5 6083028 16599 37 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e00149240040000157100157b0013ab0013b23b2001154 ⟨-3532915628173330140, 3532496589093493560⟩ ⟨-3689577155589177720, 3689124453224260260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 26) steps 5 5591324 6099627) :=
  ⟨finishTrace ⟨-699178292831360160, 699143748712868760⟩ (by decide +kernel)
    (Trail.add (Trail.add c5t0.down (Trail.add c5t1.down c5t2.down)) (Trail.add c5t3.down (Trail.add c5t4.down c5t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 16) steps 6 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699177649550118480, 699143582145340920⟩ ⟨-1125703087716084780, 1125638842614683040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 16) steps 6 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125703087716084780, 1125638842614683040⟩ ⟨-1726280077514822760, 1726157347868993340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 16) steps 6 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726280077514822760, 1726157347868993340⟩ ⟨-2405070329783162160, 2404859393747978580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 16) steps 6 5947933 75320 96 0x4004000014634004000012094004000013ce3cd00151b00178340040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c48000016d080000110280000130600112380000113c80000179f80000118180000152d80080080000134d001417800800001239800 ⟨-2405070329783162160, 2404859393747978580⟩ ⟨-3000311059112039400, 3000000764474104860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 16) steps 6 6023253 60116 96 0x11544004000013c53c40013ca00133a4004004004000013e40011f40013eb0015e040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b0016dc00113b4004000014a600170700138b38a00118a4004000014134004000011c8 ⟨-3000311059112039400, 3000000764474104860⟩ ⟨-3536122942565086860, 3535697401563639060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t5 := traceStep (rowOf 16) steps 6 6083369 16258 40 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0014924004000012b92b80012be2bd0013ab0013b23b2 ⟨-3536122942565086860, 3535697401563639060⟩ ⟨-3689594233790633280, 3689140755214717320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 16) steps 6 5591324 6099627) :=
  ⟨finishTrace ⟨-699177649550118480, 699143582145340920⟩ (by decide +kernel)
    (Trail.add (Trail.add c6t0.down (Trail.add c6t1.down c6t2.down)) (Trail.add c6t3.down (Trail.add c6t4.down c6t5.down)))⟩
end
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P31
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 17) steps 7 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699176710777715520, 699142075080424080⟩ ⟨-1125697764198770700, 1125630413615211840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 17) steps 7 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125697764198770700, 1125630413615211840⟩ ⟨-1726287140415963300, 1726162368928016040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 17) steps 7 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726287140415963300, 1726162368928016040⟩ ⟨-2405045635450752000, 2404836208277711040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 17) steps 7 5947933 67529 96 0x3ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c40040000179f40040000118140040000152d40040080040040000134d001417400400800001239800 ⟨-2405045635450752000, 2404836208277711040⟩ ⟨-2935011352754155500, 2934710686180679280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 17) steps 7 6015462 58718 96 0x4000013e40011f40013eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c8400400001463400400001209400400001 ⟨-2935011352754155500, 2934710686180679280⟩ ⟨-3450944587630921500, 3450548185970839380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t5 := traceStep (rowOf 17) steps 7 6074180 25447 49 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e00149240040000157100157b0013ab0013b23b20011544004000013c53c40013ca00133a400400400 ⟨-3450944587630921500, 3450548185970839380⟩ ⟨-3689573401967779620, 3689119879718180460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 17) steps 7 5591324 6099627) :=
  ⟨finishTrace ⟨-699176710777715520, 699142075080424080⟩ (by decide +kernel)
    (Trail.add (Trail.add c7t0.down (Trail.add c7t1.down c7t2.down)) (Trail.add c7t3.down (Trail.add c7t4.down c7t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 20) steps 8 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699184789001159160, 699149143503941760⟩ ⟨-1125701104277729280, 1125636974484334200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 20) steps 8 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125701104277729280, 1125636974484334200⟩ ⟨-1726287842057994600, 1726165890345285060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 20) steps 8 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726287842057994600, 1726165890345285060⟩ ⟨-2405062067736083700, 2404858736065564380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 20) steps 8 5947933 73271 96 0x4634004000012094004000013ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d080000110280000130600112380000113c80000179f80000118180000152d80040040080000134d001417800800001239800 ⟨-2405062067736083700, 2404858736065564380⟩ ⟨-2983000589593727220, 2982704264954778000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 20) steps 8 6021204 59775 96 0x3c53c40013ca00133a4004004004000013e40011f40013eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600170700138b38a00118a4004000014134004000011c8400400001 ⟨-2983000589593727220, 2982704264954778000⟩ ⟨-3513796487227164600, 3513385371848942520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t5 := traceStep (rowOf 20) steps 8 6080979 18648 42 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e0014924004000012b92b80012be2bd0013ab0013b23b2001154400400001 ⟨-3513796487227164600, 3513385371848942520⟩ ⟨-3689574577186161720, 3689124972074724420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 20) steps 8 5591324 6099627) :=
  ⟨finishTrace ⟨-699184789001159160, 699149143503941760⟩ (by decide +kernel)
    (Trail.add (Trail.add c8t0.down (Trail.add c8t1.down c8t2.down)) (Trail.add c8t3.down (Trail.add c8t4.down c8t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 29) steps 9 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699180524727728820, 699145872594622320⟩ ⟨-1125696933946514160, 1125632338199980380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 29) steps 9 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125696933946514160, 1125632338199980380⟩ ⟨-1726272753398090520, 1726150759996909680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 29) steps 9 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726272753398090520, 1726150759996909680⟩ ⟨-2405086000879324140, 2404879261655563980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 29) steps 9 5947933 64274 96 0x13c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417400400400400001239400400 ⟨-2405086000879324140, 2404879261655563980⟩ ⟨-2908114554195278820, 2907823515961309260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 29) steps 9 6012207 59451 96 0x13eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200012712714004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b ⟨-2908114554195278820, 2907823515961309260⟩ ⟨-3428020223735228520, 3427630561552834560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 29) steps 9 6071658 27969 70 0x100100100300500a0150290530a614b00129a14d14d0011bf1bf1bf1bf0012a42a30012a82a70011c71c70012492492002002002000012b92b80012be2bd0011d61d50011d91d93b20011542002004000013c53c40013ca00133a2002004004004000013e40011f4 ⟨-3428020223735228520, 3427630561552834560⟩ ⟨-3689627642398509840, 3689176761511375680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 29) steps 9 5591324 6099627) :=
  ⟨finishTrace ⟨-699180524727728820, 699145872594622320⟩ (by decide +kernel)
    (Trail.add (Trail.add c9t0.down (Trail.add c9t1.down c9t2.down)) (Trail.add c9t3.down (Trail.add c9t4.down c9t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t0 := traceStep (rowOf 25) steps 10 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699179628546836220, 699142980290647620⟩ ⟨-1125700427967592680, 1125632926094140380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t1 := traceStep (rowOf 25) steps 10 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125700427967592680, 1125632926094140380⟩ ⟨-1726285293042686880, 1726163392894295040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t2 := traceStep (rowOf 25) steps 10 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726285293042686880, 1726163392894295040⟩ ⟨-2405070846168575760, 2404860422247155460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t3 := traceStep (rowOf 25) steps 10 5947933 75320 96 0x4004000014634004000012094004000013ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b8000010908000012de0010ae8000010c48000016d080000110240040000130600112340040000113c80000179f80000118180000152d80080080000134d001417800800001239800 ⟨-2405070846168575760, 2404860422247155460⟩ ⟨-3000288915991182060, 2999986213150025820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t4 := traceStep (rowOf 25) steps 10 6023253 62008 96 0x3b23b20011544004000013c53c40013ca00133a4004004004000013e40011f40013eb0015e040040000140000120200140800164440040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b0016dc00113b4004000014a600170700171500118a4004000014134004000011c8 ⟨-3000288915991182060, 2999986213150025820⟩ ⟨-3553822975518069240, 3553407096444369780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t5 := traceStep (rowOf 25) steps 10 6085261 14366 33 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e00149240040000157100157b0013ab001 ⟨-3553822975518069240, 3553407096444369780⟩ ⟨-3689573928313383180, 3689114048954677140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done10 : PLift (Completed (rowOf 25) steps 10 5591324 6099627) :=
  ⟨finishTrace ⟨-699179628546836220, 699142980290647620⟩ (by decide +kernel)
    (Trail.add (Trail.add c10t0.down (Trail.add c10t1.down c10t2.down)) (Trail.add c10t3.down (Trail.add c10t4.down c10t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t0 := traceStep (rowOf 13) steps 11 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699168818048449140, 699136262985142500⟩ ⟨-1125682052736688440, 1125617420969134800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t1 := traceStep (rowOf 13) steps 11 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125682052736688440, 1125617420969134800⟩ ⟨-1726267646703955320, 1726145214011699460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t2 := traceStep (rowOf 13) steps 11 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726267646703955320, 1726145214011699460⟩ ⟨-2405053674287819100, 2404844819198200260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t3 := traceStep (rowOf 13) steps 11 5947933 73272 96 0x14634004000012094004000013ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d080000110280000130600112380000113c80000179f80000118180000152d80080080000134d001417800800001239800 ⟨-2405053674287819100, 2404844819198200260⟩ ⟨-2983038598716435420, 2982735066587637900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t4 := traceStep (rowOf 13) steps 11 6021205 59774 96 0x3c53c40013ca00133a4004004004000013e40011f40013eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c8400400 ⟨-2983038598716435420, 2982735066587637900⟩ ⟨-3513835112631103260, 3513430111600963260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t5 := traceStep (rowOf 13) steps 11 6080979 18648 45 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0014924004000012b92b80012be2bd0013ab0013b23b2001154400400001 ⟨-3513835112631103260, 3513430111600963260⟩ ⟨-3689595274193261580, 3689134363688754120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done11 : PLift (Completed (rowOf 13) steps 11 5591324 6099627) :=
  ⟨finishTrace ⟨-699168818048449140, 699136262985142500⟩ (by decide +kernel)
    (Trail.add (Trail.add c11t0.down (Trail.add c11t1.down c11t2.down)) (Trail.add c11t3.down (Trail.add c11t4.down c11t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t0 := traceStep (rowOf 8) steps 12 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699182789774200620, 699150333330604260⟩ ⟨-1125699988706991600, 1125634939030604520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t1 := traceStep (rowOf 8) steps 12 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125699988706991600, 1125634939030604520⟩ ⟨-1726302483593198700, 1726177142758543020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t2 := traceStep (rowOf 8) steps 12 5843210 101441 96 0x40040000170d0016474004000015e040040040040000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726302483593198700, 1726177142758543020⟩ ⟨-2381283008608254240, 2381082916868710740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t3 := traceStep (rowOf 8) steps 12 5944651 63584 96 0x129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c440040000136836840040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef ⟨-2381283008608254240, 2381082916868710740⟩ ⟨-2875438437073125420, 2875153867670639100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t4 := traceStep (rowOf 8) steps 12 6008235 61666 96 0x2f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c1400400 ⟨-2875438437073125420, 2875153867670639100⟩ ⟨-3411904042262196180, 3411509015772228420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t5 := traceStep (rowOf 8) steps 12 6069901 29726 59 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e0014924004000015710012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f40013eb0012f0 ⟨-3411904042262196180, 3411509015772228420⟩ ⟨-3689580362991713820, 3689119508794623960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done12 : PLift (Completed (rowOf 8) steps 12 5591324 6099627) :=
  ⟨finishTrace ⟨-699182789774200620, 699150333330604260⟩ (by decide +kernel)
    (Trail.add (Trail.add c12t0.down (Trail.add c12t1.down c12t2.down)) (Trail.add c12t3.down (Trail.add c12t4.down c12t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t0 := traceStep (rowOf 24) steps 13 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699176057882163120, 699140137625166720⟩ ⟨-1125702276237335580, 1125637293816162960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t1 := traceStep (rowOf 24) steps 13 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125702276237335580, 1125637293816162960⟩ ⟨-1726293692085761400, 1726171310961376020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t2 := traceStep (rowOf 24) steps 13 5843210 101441 96 0x40040000170d0016474004000015e040040040040000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726293692085761400, 1726171310961376020⟩ ⟨-2381290159569205500, 2381085169260141540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t3 := traceStep (rowOf 24) steps 13 5944651 64608 96 0x40000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d0014174004004004000012394004000016e10015ef ⟨-2381290159569205500, 2381085169260141540⟩ ⟨-2883782683875915780, 2883497175023069220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t4 := traceStep (rowOf 24) steps 13 6009259 62398 96 0x3eb0015e040040000140000120200140800164440040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b0013c23c1400 ⟨-2883782683875915780, 2883497175023069220⟩ ⟨-3427967454499601580, 3427568624819511480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t5 := traceStep (rowOf 24) steps 13 6071657 27970 55 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e00149240040000157100157b0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e40011f4001 ⟨-3427967454499601580, 3427568624819511480⟩ ⟨-3689580887967970380, 3689121952648333740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done13 : PLift (Completed (rowOf 24) steps 13 5591324 6099627) :=
  ⟨finishTrace ⟨-699176057882163120, 699140137625166720⟩ (by decide +kernel)
    (Trail.add (Trail.add c13t0.down (Trail.add c13t1.down c13t2.down)) (Trail.add c13t3.down (Trail.add c13t4.down c13t5.down)))⟩
end
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P31
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t0 := traceStep (rowOf 10) steps 14 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699184277378380920, 699149080406524440⟩ ⟨-1125696645561457200, 1125631007442472860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t1 := traceStep (rowOf 10) steps 14 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125696645561457200, 1125631007442472860⟩ ⟨-1726275612669713700, 1726152556622935560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t2 := traceStep (rowOf 10) steps 14 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726275612669713700, 1726152556622935560⟩ ⟨-2405066109909047760, 2404856630304244200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t3 := traceStep (rowOf 10) steps 14 5947933 73271 96 0x4634004000012094004000013ce3cd00151b00178340040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112380000113c80000179f80000118180000152d80080080000134d001417800800001239800 ⟨-2405066109909047760, 2404856630304244200⟩ ⟨-2983007104031314080, 2982698263852259400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t4 := traceStep (rowOf 10) steps 14 6021204 60800 96 0x4000013c53c40013ca00133a4004004004000013e40011f40013eb0015e040040000140000120200140800164440040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b0016dc00113b4004000014a600138438300138b38a00118a4004000014134004000011c8400400001 ⟨-2983007104031314080, 2982698263852259400⟩ ⟨-3523338519848035560, 3522920679398441580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t5 := traceStep (rowOf 10) steps 14 6082004 17623 38 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e00149240040000157100157b0013ab0013b23b2001154400 ⟨-3523338519848035560, 3522920679398441580⟩ ⟨-3689567864886698760, 3689108570877262260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done14 : PLift (Completed (rowOf 10) steps 14 5591324 6099627) :=
  ⟨finishTrace ⟨-699184277378380920, 699149080406524440⟩ (by decide +kernel)
    (Trail.add (Trail.add c14t0.down (Trail.add c14t1.down c14t2.down)) (Trail.add c14t3.down (Trail.add c14t4.down c14t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t0 := traceStep (rowOf 30) steps 15 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699188263405551360, 699154059808322160⟩ ⟨-1125702191143628280, 1125636341663190420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t1 := traceStep (rowOf 30) steps 15 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125702191143628280, 1125636341663190420⟩ ⟨-1726263545762462700, 1726144050683304000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t2 := traceStep (rowOf 30) steps 15 5843210 104722 96 0x6e10015ef40040000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726263545762462700, 1726144050683304000⟩ ⟨-2405031481876645020, 2404821627603550680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t3 := traceStep (rowOf 30) steps 15 5947932 64275 96 0x178340040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417400400400400001239400400001 ⟨-2405031481876645020, 2404821627603550680⟩ ⟨-2908075709644806540, 2907782590712915580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t4 := traceStep (rowOf 30) steps 15 6012207 60949 96 0x13e40011f40013eb0015e040040000140000120200140800164440040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b0016dc00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b ⟨-2908075709644806540, 2907782590712915580⟩ ⟨-3441646926277563780, 3441245940364143240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t5 := traceStep (rowOf 30) steps 15 6073156 26471 53 0x100100100300500a0150290530a614b00153400137e37e0012a42a30012a82a700138e0014924004000015710012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a400400400400 ⟨-3441646926277563780, 3441245940364143240⟩ ⟨-3689566243198481520, 3689119917295367100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done15 : PLift (Completed (rowOf 30) steps 15 5591324 6099627) :=
  ⟨finishTrace ⟨-699188263405551360, 699154059808322160⟩ (by decide +kernel)
    (Trail.add (Trail.add c15t0.down (Trail.add c15t1.down c15t2.down)) (Trail.add c15t3.down (Trail.add c15t4.down c15t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t0 := traceStep (rowOf 28) steps 16 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699177667123935300, 699144038835495120⟩ ⟨-1125687215235419340, 1125621063154967400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t1 := traceStep (rowOf 28) steps 16 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125687215235419340, 1125621063154967400⟩ ⟨-1726270172522215740, 1726148601236577000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t2 := traceStep (rowOf 28) steps 16 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726270172522215740, 1726148601236577000⟩ ⟨-2405049388621414500, 2404839752834484840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t3 := traceStep (rowOf 28) steps 16 5947933 70100 96 0x12094004000013ce3cd00151b00178340040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110280000130600112340040000113c40040000179f40040000118140040000152d80080080000134d001417800800001239800 ⟨-2405049388621414500, 2404839752834484840⟩ ⟨-2956424977359896700, 2956121033164293540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t4 := traceStep (rowOf 28) steps 16 6018033 62946 96 0x3c53c40013ca00133a4004004004000013e40011f40013eb0015e040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b0016dc00113b4004000014a600170700171500118a4004000014134004000011c8400400001463400400 ⟨-2956424977359896700, 2956121033164293540⟩ ⟨-3513836660048070300, 3513427340122530600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t5 := traceStep (rowOf 28) steps 16 6080979 18648 45 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0014924004000012b92b80012be2bd0013ab0013b23b2001154400400001 ⟨-3513836660048070300, 3513427340122530600⟩ ⟨-3689605819618183500, 3689150148095081880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done16 : PLift (Completed (rowOf 28) steps 16 5591324 6099627) :=
  ⟨finishTrace ⟨-699177667123935300, 699144038835495120⟩ (by decide +kernel)
    (Trail.add (Trail.add c16t0.down (Trail.add c16t1.down c16t2.down)) (Trail.add c16t3.down (Trail.add c16t4.down c16t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t0 := traceStep (rowOf 22) steps 17 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699198815881136760, 699163470975280080⟩ ⟨-1125716967353960940, 1125652875947028240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t1 := traceStep (rowOf 22) steps 17 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125716967353960940, 1125652875947028240⟩ ⟨-1726300408034878620, 1726179077223315120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t2 := traceStep (rowOf 22) steps 17 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726300408034878620, 1726179077223315120⟩ ⟨-2405084542364525280, 2404878252857078880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t3 := traceStep (rowOf 22) steps 17 5947933 64274 96 0x13c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417400400400400001239400400 ⟨-2405084542364525280, 2404878252857078880⟩ ⟨-2908097426317576920, 2907809069826390660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t4 := traceStep (rowOf 22) steps 17 6012207 59952 96 0x11f40013eb0015e040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c84004000014634004000012094004000013ce3cd00151b ⟨-2908097426317576920, 2907809069826390660⟩ ⟨-3432551549643762420, 3432155000238288660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t5 := traceStep (rowOf 22) steps 17 6072159 27468 52 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e00149240040000157100157b0013ab0013b23b20011544004000013c53c40013ca00133a4004004004000013e4 ⟨-3432551549643762420, 3432155000238288660⟩ ⟨-3689574896369722500, 3689126915510979600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done17 : PLift (Completed (rowOf 22) steps 17 5591324 6099627) :=
  ⟨finishTrace ⟨-699198815881136760, 699163470975280080⟩ (by decide +kernel)
    (Trail.add (Trail.add c17t0.down (Trail.add c17t1.down c17t2.down)) (Trail.add c17t3.down (Trail.add c17t4.down c17t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t0 := traceStep (rowOf 4) steps 18 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699179982547009320, 699146438812497480⟩ ⟨-1125704425107582600, 1125639874996448280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t1 := traceStep (rowOf 4) steps 18 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125704425107582600, 1125639874996448280⟩ ⟨-1726276576675476840, 1726149635693491680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t2 := traceStep (rowOf 4) steps 18 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726276576675476840, 1726149635693491680⟩ ⟨-2405050391841004320, 2404841062094385600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t3 := traceStep (rowOf 4) steps 18 5947933 73272 96 0x14634004000012094004000013ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d080000110280000130600112380000113c80000179f80000118180000152d80080080000134d001417800800001239800 ⟨-2405050391841004320, 2404841062094385600⟩ ⟨-2982995858558176020, 2982692478214682940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t4 := traceStep (rowOf 4) steps 18 6021205 59774 96 0x3c53c40013ca00133a4004004004000013e40011f40013eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c8400400 ⟨-2982995858558176020, 2982692478214682940⟩ ⟨-3513805880354227080, 3513391176627031560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t5 := traceStep (rowOf 4) steps 18 6080979 18648 40 0x100100100300500a0150290530a614b00153400137e37e00154700154f00138e00149240040000157100157b0013ab0013b23b2001154400400001 ⟨-3513805880354227080, 3513391176627031560⟩ ⟨-3689580326538321600, 3689130852179975580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done18 : PLift (Completed (rowOf 4) steps 18 5591324 6099627) :=
  ⟨finishTrace ⟨-699179982547009320, 699146438812497480⟩ (by decide +kernel)
    (Trail.add (Trail.add c18t0.down (Trail.add c18t1.down c18t2.down)) (Trail.add c18t3.down (Trail.add c18t4.down c18t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t0 := traceStep (rowOf 12) steps 19 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699178004874464640, 699141788730460740⟩ ⟨-1125695470890268320, 1125630130603873020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t1 := traceStep (rowOf 12) steps 19 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125695470890268320, 1125630130603873020⟩ ⟨-1726263727538416500, 1726142804124643800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t2 := traceStep (rowOf 12) steps 19 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726263727538416500, 1726142804124643800⟩ ⟨-2405052770962267860, 2404842232148266260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t3 := traceStep (rowOf 12) steps 19 5947933 67529 96 0x3ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c48000016d040040000110240040000130600112340040000113c4004000013d03cf40040000118140040000152d40040040040040040000134d001417800800001239800 ⟨-2405052770962267860, 2404842232148266260⟩ ⟨-2935014698202900600, 2934720211420656120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t4 := traceStep (rowOf 12) steps 19 6015462 61790 96 0x4004004004000013e40011f40013eb0012f02f040040000140000120200140800132232240040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b0016dc00113b4004000014a600170700171500118a4004000014134004000011c8400400001463400400001209400400001 ⟨-2935014698202900600, 2934720211420656120⟩ ⟨-3479212249433370240, 3478803320415061380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t5 := traceStep (rowOf 12) steps 19 6077252 22375 51 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0014924004000012b92b80012be2bd0013ab0013b23b20011544004000013c53c40013ca00133a ⟨-3479212249433370240, 3478803320415061380⟩ ⟨-3689546609193052860, 3689102496727218900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done19 : PLift (Completed (rowOf 12) steps 19 5591324 6099627) :=
  ⟨finishTrace ⟨-699178004874464640, 699141788730460740⟩ (by decide +kernel)
    (Trail.add (Trail.add c19t0.down (Trail.add c19t1.down c19t2.down)) (Trail.add c19t3.down (Trail.add c19t4.down c19t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t0 := traceStep (rowOf 5) steps 20 5591324 127144 96 0x80080080000166f8008008000014e780080000105680080080080000119980080080080000137e8000013e880080080080080080080000147e80000169d8008008008000012bd8008008000014b68008008008008008008008008008008008000017138008008000017f78000010da8008008008000010e8800800001094400200100080040020010008004002001001 ⟨-699182822522678760, 699148816157761200⟩ ⟨-1125700081011164820, 1125636525240124380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t1 := traceStep (rowOf 5) steps 20 5718468 124742 96 0x58600132980000103e8008008008008000015f180080080000161d00145c8000012e18008000016620013738008000013e580080000145e80080000130e80080080080000172f0015eb8008000016ee8000017900017538000017b280080080080080000127d8008008008008008000010b48000011b08008000010fa80000165f800800800800800001194800001565 ⟨-1125700081011164820, 1125636525240124380⟩ ⟨-1726282889895691260, 1726160486648716860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t2 := traceStep (rowOf 5) steps 20 5843210 104723 96 0x16e10015ef80000170d0016478000015e080080000176a0013bb00178200173a8000013998000017d10013dd8000013fd00143d80080000141b0014d38008000011088008000010a480000118d80080000156680000110d8000015c18000015fb8000013018008000016878000011d38000014f400113680080080000177d8000015438008008008000012f2800001 ⟨-1726282889895691260, 1726160486648716860⟩ ⟨-2405067522985338960, 2404858483031303880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t3 := traceStep (rowOf 5) steps 20 5947933 68554 96 0x4000013ce3cd00151b0013c23c140040000129c0013f13f10013fb3fa0015580012af00158e40040000108d4004004004000012ca00159a00107b4004000010904004000012de0010ae4004000010c44004000016d040040000110240040000130600112340040000113c40040000179f40040000118140040000152d80040040080000134d001417800800001239800 ⟨-2405067522985338960, 2404858483031303880⟩ ⟨-2943553462995610500, 2943263240487190740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t4 := traceStep (rowOf 5) steps 20 6016487 61591 96 0x33a4004004004000013e40011f40013eb0015e040040000140000120200140800164440040000125640040000121400142e0012180012904004000012200014e24004000012e24004000013bd3bd40040000147800110340040000148b00136e36e00113b4004000014a600138438300138b38a00118a4004000014134004000011c8400400001463400400001209400 ⟨-2943553462995610500, 2943263240487190740⟩ ⟨-3486906442411555800, 3486506519543697720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t5 := traceStep (rowOf 5) steps 20 6078078 21549 49 0x100100100300500a0150290530a614b00129a29a00137e37e0012a42a30012a82a700138e0014924004000012b92b800157b0013ab0013b23b20011544004000013c53c40013ca001 ⟨-3486906442411555800, 3486506519543697720⟩ ⟨-3689600325053249040, 3689147097548759700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done20 : PLift (Completed (rowOf 5) steps 20 5591324 6099627) :=
  ⟨finishTrace ⟨-699182822522678760, 699148816157761200⟩ (by decide +kernel)
    (Trail.add (Trail.add c20t0.down (Trail.add c20t1.down c20t2.down)) (Trail.add c20t3.down (Trail.add c20t4.down c20t5.down)))⟩
end
end Astra.P31
end
