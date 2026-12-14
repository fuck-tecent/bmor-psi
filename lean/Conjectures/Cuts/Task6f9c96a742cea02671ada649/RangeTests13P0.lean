import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells5P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms13P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows13
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells13P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells13P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells13P3

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P13
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 12 864256 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At2 : PLift (load2 2 20 = reload 12 864256 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 12 864256 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 12 864256 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At6 : PLift (load2 6 20 = reload 12 864256 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At9 : PLift (load2 9 20 = reload 12 864256 raw2 9 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At10 : PLift (load2 10 20 = reload 12 864256 raw2 10 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0 ∧ bill2C7.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 12 864256 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 12 864256 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At6 : PLift (load3 6 20 = reload 12 864256 Half3B0.raw 6 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 12 864256 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P13

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P13
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan13 Q13.g := by
  refine ⟨?_,rfl,Q13.valid,Q13.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 211 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 12 864256 (shard 864256 0 (series plan13 Q13.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=211) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 12 864256 (shard 864256 0 (series plan13 Q13.g 1)) ∧
    fee1 0 = size 12 864256 (shard 864256 0 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 864256 0 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 211 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 12 864256 (shard 864256 1 (series plan13 Q13.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=211) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 12 864256 (shard 864256 1 (series plan13 Q13.g 1)) ∧
    fee1 1 = size 12 864256 (shard 864256 1 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 864256 1 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 211 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 12 864256 (shard 864256 2 (series plan13 Q13.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=211) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 12 864256 (shard 864256 2 (series plan13 Q13.g 1)) ∧
    fee1 2 = size 12 864256 (shard 864256 2 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 864256 2 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 211 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 12 864256 (shard 864256 3 (series plan13 Q13.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=211) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 12 864256 (shard 864256 3 (series plan13 Q13.g 1)) ∧
    fee1 3 = size 12 864256 (shard 864256 3 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 864256 3 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 211 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 12 864256 (shard 864256 4 (series plan13 Q13.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=211) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 12 864256 (shard 864256 4 (series plan13 Q13.g 1)) ∧
    fee1 4 = size 12 864256 (shard 864256 4 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 864256 4 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 211 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 12 864256 (shard 864256 5 (series plan13 Q13.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=211) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 12 864256 (shard 864256 5 (series plan13 Q13.g 1)) ∧
    fee1 5 = size 12 864256 (shard 864256 5 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 864256 5 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 211 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 12 864256 (shard 864256 6 (series plan13 Q13.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=211) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 12 864256 (shard 864256 6 (series plan13 Q13.g 1)) ∧
    fee1 6 = size 12 864256 (shard 864256 6 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 864256 6 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 211 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 12 864256 (shard 864256 7 (series plan13 Q13.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=211) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 12 864256 (shard 864256 7 (series plan13 Q13.g 1)) ∧
    fee1 7 = size 12 864256 (shard 864256 7 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 864256 7 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 211 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 12 864256 (shard 864256 8 (series plan13 Q13.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=211) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 12 864256 (shard 864256 8 (series plan13 Q13.g 1)) ∧
    fee1 8 = size 12 864256 (shard 864256 8 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 864256 8 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 211 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 12 864256 (shard 864256 9 (series plan13 Q13.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=211) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 12 864256 (shard 864256 9 (series plan13 Q13.g 1)) ∧
    fee1 9 = size 12 864256 (shard 864256 9 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 864256 9 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 211 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 12 864256 (shard 864256 10 (series plan13 Q13.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=211) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 12 864256 (shard 864256 10 (series plan13 Q13.g 1)) ∧
    fee1 10 = size 12 864256 (shard 864256 10 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 864256 10 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved10.trans h.1,h.2⟩

theorem onPage11 : source 11 = panel 211 11 plate11 := rfl
theorem atomPage11 : source 11 20 = plate 20 12 864256 (shard 864256 11 (series plan13 Q13.g 1)) :=
  (congrFun onPage11 20).trans (sourceBlock aligns (n:=211) (i:=11) plate11)
theorem rootPage11 : load1 11 20 = plate 20 12 864256 (shard 864256 11 (series plan13 Q13.g 1)) ∧
    fee1 11 = size 12 864256 (shard 864256 11 (series plan13 Q13.g 1)) := by
  have h := inventory_item (z:=root11.val) (x:=source 11 20) (f:=(shard 864256 11 (series plan13 Q13.g 1))) (m:=864256) (h:=12) (fee:=fee1 11)
    (by decide) (by unfold Room; decide) (oneBound aligns 864256 11) key11
    atomPage11 root11.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved11.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 12 864256 14 (series plan13 Q13.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=864256) (i:=12) (by decide)
    exact ⟨(past 12 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=864256) (i:=13) (by decide)
    exact ⟨(past 13 (by decide)).trans h.1,h.2⟩
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P13
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 12 864256 8 (series plan13 Q13.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan13 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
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
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P13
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
end Astra.P13
namespace Astra.P13
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 12 864256 14 10669131 12048811 12 (series plan13 Q13.g 1) (series plan13 Q13.g 1) raw2 := by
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
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 12 864256 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At5 : PLift (load2 5 20 = reload 12 864256 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At7 : PLift (load2 7 20 = reload 12 864256 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At8 : PLift (load2 8 20 = reload 12 864256 raw2 8 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At11 : PLift (load2 11 20 = reload 12 864256 raw2 11 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<12, load2 i 20 = reload 12 864256 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact joined2At2.down
  · exact joined2At3.down
  · exact joined2At4.down
  · exact branchStamp2At5.down
  · exact joined2At6.down
  · exact branchStamp2At7.down
  · exact branchStamp2At8.down
  · exact joined2At9.down
  · exact joined2At10.down
  · exact branchStamp2At11.down
theorem available2 : Inventory 12 864256 12 (series plan13 Q13.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 12 864256 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P13
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 12 864256 8 (series plan13 Q13.g 2) book2 := by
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
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P13.Half3B1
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
end Astra.P13.Half3B1
namespace Astra.P13.Half3B0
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
end Astra.P13.Half3B0
namespace Astra.P13
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 12 864256 12 8415471 9795152 7
    (partField 864256 7 false (series plan13 Q13.g 1)) (series plan13 Q13.g 2) Half3B0.raw := by
  have l : Inventory 12 864256 12 (series plan13 Q13.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 12 864256 12 (series plan13 Q13.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=12) (s:=7) Half3B0.stored7.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg8) Half3B0.stored8.property Half3B0.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg11) Half3B0.stored11.property Half3B0.ok11.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 12 864256 12 8415471 9795152 0
    (partField 864256 7 true (series plan13 Q13.g 1)) (series plan13 Q13.g 2) Half3B1.raw := by
  have l : Inventory 12 864256 12 (series plan13 Q13.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 12 864256 12 (series plan13 Q13.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=12) (s:=7) Half3B1.stored7.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg8) Half3B1.stored8.property Half3B1.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg11) Half3B1.stored11.property Half3B1.ok11.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 12 864256 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 12 864256 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 12 864256 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At4 : PLift (load3 4 20 = reload 12 864256 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<7, load3 i 20 = reload 12 864256 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact branchStamp3At3.down
  · exact branchStamp3At4.down
  · exact joined3At5.down
  · exact joined3At6.down
theorem available3 : Inventory 12 864256 7 (series plan13 Q13.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 12 864256 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P13
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 12 864256 3 (series plan13 Q13.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P13
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R6 : PLift (z5R6.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P13
namespace Astra.P13
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 12 864256 7 3908151 5287834 0 (series plan13 Q13.g 2) (series plan13 Q13.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=12) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=12) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=12) (s:=2) z5R2.property)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
    · exact Or.inl (accepted (r:=route5R6) z5R6.property pass5R6.down)
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P13
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P13
namespace Astra.P13
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 12 864256 4 1654491 3034175 0 (series plan13 Q13.g 3) (series plan13 Q13.g 3) raw6 := by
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
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P13
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R8 : PLift (z4R8.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P13
namespace Astra.P13
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 12 864256 9 6161811 7541493 1 (series plan13 Q13.g 2) (series plan13 Q13.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=12) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=12) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=12) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=12) (s:=4) z4R4.property)
    · exact onlyPrice (v:=raw4 5) (s:=5) (e:=6)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=12) (s:=5) z4R5.property)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)
    · exact Or.inl (accepted (r:=route4R8) z4R8.property pass4R8.down)

theorem available4 : Inventory 12 864256 1 (series plan13 Q13.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P13
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P13
namespace Astra.P13
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 12 864256 1 0 780516 0 (series plan13 Q13.g 3) (series plan13 Q13.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P13
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<12, heads 12 864256 20 864256 (load1 i 20)=initialValues i := by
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
theorem response1 : Responds 12 2253659 15176450 16556129 (series plan13 Q13.g 1) (steps 1) := by
  refine initialRows (n:=12) (m:=864256) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan13 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 7*(2253659+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 12 4507318 15176449 16556129 (series plan13 Q13.g 2) (steps 2) := by
  have bits : ∀ s : Fin 14, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=15176449) (e:=16556129) (b:=4507318) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 12 6760977 15176448 16556129 (series plan13 Q13.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 12, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 12, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 12 (partField 864256 7 false (series plan13 Q13.g 1)) (series plan13 Q13.g 2)) (a:=15176448) (e:=16556129) (b:=6760977) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 12 (partField 864256 7 true (series plan13 Q13.g 1)) (series plan13 Q13.g 2)) (a:=15176448) (e:=16556129) (b:=6760977) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 864256 7 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=15176448) (e:=16556129) (b:=6760977) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=15176448) (e:=16556129) (b:=6760977) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 12 9014636 15176447 16556129 (series plan13 Q13.g 4) (steps 4) := by
  have bits : ∀ s : Fin 9, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=15176447) (e:=16556129) (b:=9014636) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 12 11268295 15176446 16556129 (series plan13 Q13.g 5) (steps 5) := by
  have bits : ∀ s : Fin 7, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=15176446) (e:=16556129) (b:=11268295) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 12 13521954 15176445 16556129 (series plan13 Q13.g 6) (steps 6) := by
  have bits : ∀ s : Fin 4, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=15176445) (e:=16556129) (b:=13521954) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 12 15775613 15176444 16556129 (series plan13 Q13.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=15176444) (e:=16556129) (b:=15775613) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 12 (k*2253659) (15176451-k) 16556129 (series plan13 Q13.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P13
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨12,7,215,Q13.budget a,boundary⟩
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P13
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744370295485178120, 4744286621856436620⟩ ⟨-5703401073934449480, 5703293382427643520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703401073934449480, 5703293382427643520⟩ ⟨-6828657269248632300, 6828517731212008860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828657269248632300, 6828517731212008860⟩ ⟨-8121554500131562140, 8121380309699344380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121554500131562140, 8121380309699344380⟩ ⟨-9597992509295131200, 9597764551465131300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9597992509295131200, 9597764551465131300⟩ ⟨-11274435260571456120, 11274145085245777140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274435260571456120, 11274145085245777140⟩ ⟨-13196549833763305380, 13196178294200433000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t6 := traceStep (rowOf 1) steps 0 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196549833763305380, 13196178294200433000⟩ ⟨-15335831264559293040, 15335359415326449240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t7 := traceStep (rowOf 1) steps 0 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335831264559293040, 15335359415326449240⟩ ⟨-17712585721548993660, 17711999535030657360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t8 := traceStep (rowOf 1) steps 0 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712585721548993660, 17711999535030657360⟩ ⟨-20327580348007134300, 20326815163891887000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t9 := traceStep (rowOf 1) steps 0 16347366 120479 96 0x12df8000015730012f38000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327580348007134300, 20326815163891887000⟩ ⟨-22978280972831352000, 22977321559810474080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t10 := traceStep (rowOf 1) steps 0 16467845 88284 92 0x100100200400700e01c0380700e11c23840016204004000012f740040080000165480000166a8000011a88000012224004008004004004004000016c740040000137036f4004000011f840040000141140040040040000115380080080000147680080000124c80000142f80080080080080080000129380000154e0012a68000015a9800800800800 ⟨-22978280972831352000, 22977321559810474080⟩ ⟨-25035374386032344880, 25034235046992496080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 15176451 16556129) :=
  ⟨finishTrace ⟨-4744370295485178120, 4744286621856436620⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c0t0.down c0t1.down) (Trail.add c0t2.down (Trail.add c0t3.down c0t4.down))) (Trail.add (Trail.add c0t5.down (Trail.add c0t6.down c0t7.down)) (Trail.add c0t8.down (Trail.add c0t9.down c0t10.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 2) steps 1 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744379672114476380, 4744292390744001060⟩ ⟨-5703446357257799220, 5703330996024078060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 2) steps 1 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703446357257799220, 5703330996024078060⟩ ⟨-6828711205101519300, 6828569994240988560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 2) steps 1 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828711205101519300, 6828569994240988560⟩ ⟨-8121601139438663520, 8121419253001028100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 2) steps 1 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121601139438663520, 8121419253001028100⟩ ⟨-9598067340409815960, 9597837674911118220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 2) steps 1 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598067340409815960, 9597837674911118220⟩ ⟨-11274450136635955080, 11274164521862856180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 2) steps 1 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274450136635955080, 11274164521862856180⟩ ⟨-13196572165230835920, 13196199988870612140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t6 := traceStep (rowOf 2) steps 1 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196572165230835920, 13196199988870612140⟩ ⟨-15335821705527927660, 15335357032643473560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t7 := traceStep (rowOf 2) steps 1 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335821705527927660, 15335357032643473560⟩ ⟨-17712558156797896560, 17711970396785770560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t8 := traceStep (rowOf 2) steps 1 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712558156797896560, 17711970396785770560⟩ ⟨-20327633653239655260, 20326870872191642640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t9 := traceStep (rowOf 2) steps 1 16347366 119743 96 0x4004000015730012f34004000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327633653239655260, 20326870872191642640⟩ ⟨-22961650844185681740, 22960691642151779880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t10 := traceStep (rowOf 2) steps 1 16467109 88963 96 0x380700e11c23840016204004000012f780080000165480000166a8000011a88000012228008004004008000016c74004000016df4004000011f840040000141140040040040000115380040040080000147640040040040000124c40040000142f40040040040040040040040080040040000129340040000154e0012a64004000015a98004004004004008000012df ⟨-22961650844185681740, 22960691642151779880⟩ ⟨-25034108879478995520, 25032962608345429080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t11 := traceStep (rowOf 2) steps 1 16556072 57 7 0x100100200400700e01c ⟨-25034108879478995520, 25032962608345429080⟩ ⟨-25035463277220261180, 25034324244106001160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 2) steps 1 15176451 16556129) :=
  ⟨finishTrace ⟨-4744379672114476380, 4744292390744001060⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c1t0.down (Trail.add c1t1.down c1t2.down)) (Trail.add c1t3.down (Trail.add c1t4.down c1t5.down))) (Trail.add (Trail.add c1t6.down (Trail.add c1t7.down c1t8.down)) (Trail.add c1t9.down (Trail.add c1t10.down c1t11.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 4) steps 2 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744358865950268180, 4744275447275613060⟩ ⟨-5703393704875976340, 5703284071833748260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 4) steps 2 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703393704875976340, 5703284071833748260⟩ ⟨-6828661914996561780, 6828524134078699920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 4) steps 2 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828661914996561780, 6828524134078699920⟩ ⟨-8121553408422702360, 8121377020985150160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 4) steps 2 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121553408422702360, 8121377020985150160⟩ ⟨-9598020193652182740, 9597794840196757740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 4) steps 2 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598020193652182740, 9597794840196757740⟩ ⟨-11274436906542018720, 11274148599362793480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 4) steps 2 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274436906542018720, 11274148599362793480⟩ ⟨-13196602725811762740, 13196224617247840140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t6 := traceStep (rowOf 4) steps 2 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196602725811762740, 13196224617247840140⟩ ⟨-15335874461557417740, 15335404119230041560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t7 := traceStep (rowOf 4) steps 2 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335874461557417740, 15335404119230041560⟩ ⟨-17712627609034708980, 17712009169291459260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t8 := traceStep (rowOf 4) steps 2 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712627609034708980, 17712009169291459260⟩ ⟨-20327614144660134900, 20326837254200778000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t9 := traceStep (rowOf 4) steps 2 16347366 120479 96 0x12df8000015730012f38000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327614144660134900, 20326837254200778000⟩ ⟨-22978271563976881740, 22977324133793778840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t10 := traceStep (rowOf 4) steps 2 16467845 88284 85 0x100100200400700e01c0380700e11c23840016204004000012f780040040000165440040000166a8000011a88000012228008008008000016c74004000016df8000011f880000141180080000115380080080000147680080000124c80000142f80080080080080080000129380000154e0012a68000015a9800800800800 ⟨-22978271563976881740, 22977324133793778840⟩ ⟨-25035483772525852500, 25034337351286940880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 4) steps 2 15176451 16556129) :=
  ⟨finishTrace ⟨-4744358865950268180, 4744275447275613060⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c2t0.down c2t1.down) (Trail.add c2t2.down (Trail.add c2t3.down c2t4.down))) (Trail.add (Trail.add c2t5.down (Trail.add c2t6.down c2t7.down)) (Trail.add c2t8.down (Trail.add c2t9.down c2t10.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 8) steps 3 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744382944389375840, 4744298034182038920⟩ ⟨-5703436618435383660, 5703325590298215180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 8) steps 3 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703436618435383660, 5703325590298215180⟩ ⟨-6828667282913794080, 6828525559804276860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 8) steps 3 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828667282913794080, 6828525559804276860⟩ ⟨-8121564361734203100, 8121388588966018380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 8) steps 3 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121564361734203100, 8121388588966018380⟩ ⟨-9598016114196031200, 9597786237699095940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 8) steps 3 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598016114196031200, 9597786237699095940⟩ ⟨-11274465740922072780, 11274178391015092980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 8) steps 3 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274465740922072780, 11274178391015092980⟩ ⟨-13196613621921650340, 13196242357197218760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t6 := traceStep (rowOf 8) steps 3 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196613621921650340, 13196242357197218760⟩ ⟨-15335820469690090020, 15335352411362126220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t7 := traceStep (rowOf 8) steps 3 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335820469690090020, 15335352411362126220⟩ ⟨-17712565174448696160, 17711954002727059320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t8 := traceStep (rowOf 8) steps 3 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712565174448696160, 17711954002727059320⟩ ⟨-20327542907238624540, 20326790926220803080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t9 := traceStep (rowOf 8) steps 3 16347366 120479 96 0x12df8000015730012f38000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327542907238624540, 20326790926220803080⟩ ⟨-22978270024464016080, 22977321729800631480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t10 := traceStep (rowOf 8) steps 3 16467845 88284 81 0x100100200400700e01c0380700e11c23840016208000012f780080000165480000166a8000011a88000012228008008008000016c78000016df8000011f880000141180080000115380080080000147680080000124c80000142f80080080080080080000129380000154e0012a68000015a9800800800800 ⟨-22978270024464016080, 22977321729800631480⟩ ⟨-25035437121617636280, 25034306641306176480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 8) steps 3 15176451 16556129) :=
  ⟨finishTrace ⟨-4744382944389375840, 4744298034182038920⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c3t0.down c3t1.down) (Trail.add c3t2.down (Trail.add c3t3.down c3t4.down))) (Trail.add (Trail.add c3t5.down (Trail.add c3t6.down c3t7.down)) (Trail.add c3t8.down (Trail.add c3t9.down c3t10.down))))⟩
end
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P13
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 3) steps 4 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744351385556779220, 4744266201276758520⟩ ⟨-5703418047609854460, 5703306421579425120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 3) steps 4 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703418047609854460, 5703306421579425120⟩ ⟨-6828673199919606000, 6828535256884381320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 3) steps 4 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828673199919606000, 6828535256884381320⟩ ⟨-8121585634083148500, 8121407572747646520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 3) steps 4 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121585634083148500, 8121407572747646520⟩ ⟨-9598079254014936300, 9597849964295227740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 3) steps 4 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598079254014936300, 9597849964295227740⟩ ⟨-11274506499536381220, 11274207369252077460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 3) steps 4 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274506499536381220, 11274207369252077460⟩ ⟨-13196638595260632120, 13196265956399625960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t6 := traceStep (rowOf 3) steps 4 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196638595260632120, 13196265956399625960⟩ ⟨-15335882077180692300, 15335412660601677000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t7 := traceStep (rowOf 3) steps 4 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335882077180692300, 15335412660601677000⟩ ⟨-17712629892352803240, 17712008380489789380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t8 := traceStep (rowOf 3) steps 4 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712629892352803240, 17712008380489789380⟩ ⟨-20327582381040060000, 20326804646106535080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t9 := traceStep (rowOf 3) steps 4 16347366 120479 96 0x12df8000015730012f38000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327582381040060000, 20326804646106535080⟩ ⟨-22978334239523559960, 22977367304938200420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t10 := traceStep (rowOf 3) steps 4 16467845 88284 91 0x100100200400700e01c0380700e11c23840016208000012f780080000165480000166a8000011a88000012228008008008000016c78000016df8000011f840040000141140040080000115380080040040000147640040040040000124c40040000142f80080040040040040040040040040000129380000154e0012a68000015a9800800800800 ⟨-22978334239523559960, 22977367304938200420⟩ ⟨-25035441764775851640, 25034307348817185720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 3) steps 4 15176451 16556129) :=
  ⟨finishTrace ⟨-4744351385556779220, 4744266201276758520⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c4t0.down c4t1.down) (Trail.add c4t2.down (Trail.add c4t3.down c4t4.down))) (Trail.add (Trail.add c4t5.down (Trail.add c4t6.down c4t7.down)) (Trail.add c4t8.down (Trail.add c4t9.down c4t10.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 6) steps 5 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744353044192027700, 4744268478156250260⟩ ⟨-5703414374604242940, 5703304812280897080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 6) steps 5 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703414374604242940, 5703304812280897080⟩ ⟨-6828678707006675820, 6828542592444129060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 6) steps 5 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828678707006675820, 6828542592444129060⟩ ⟨-8121579539960430600, 8121399072405262140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 6) steps 5 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121579539960430600, 8121399072405262140⟩ ⟨-9598029662754815940, 9597799199400966540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 6) steps 5 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598029662754815940, 9597799199400966540⟩ ⟨-11274434580843328440, 11274152429797132680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t5 := traceStep (rowOf 6) steps 5 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274434580843328440, 11274152429797132680⟩ ⟨-13196596159724520480, 13196224546447521180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t6 := traceStep (rowOf 6) steps 5 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196596159724520480, 13196224546447521180⟩ ⟨-15335834059298034660, 15335362446611984700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t7 := traceStep (rowOf 6) steps 5 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335834059298034660, 15335362446611984700⟩ ⟨-17712455374918528560, 17711853582817559340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t8 := traceStep (rowOf 6) steps 5 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712455374918528560, 17711853582817559340⟩ ⟨-20327496373104490920, 20326728250383077460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t9 := traceStep (rowOf 6) steps 5 16347366 117694 96 0x5730012f38000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080040040040040000142340040000107940040080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327496373104490920, 20326728250383077460⟩ ⟨-22915118072348222700, 22914147697846343820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t10 := traceStep (rowOf 6) steps 5 16465060 91069 87 0x100100200400700e01c0380700e11c23840016208000012f780080000165480000166a8000011a88000012228008008008000016c78000016df8000011f880000141180080000115380080080000147640040040040000124c80000142f80080080080080080000129380000154e0012a68000015a98008008008000012df800001 ⟨-22915118072348222700, 22914147697846343820⟩ ⟨-25035419222830360260, 25034272318246833180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 6) steps 5 15176451 16556129) :=
  ⟨finishTrace ⟨-4744353044192027700, 4744268478156250260⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c5t0.down c5t1.down) (Trail.add c5t2.down (Trail.add c5t3.down c5t4.down))) (Trail.add (Trail.add c5t5.down (Trail.add c5t6.down c5t7.down)) (Trail.add c5t8.down (Trail.add c5t9.down c5t10.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 12) steps 6 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744372555014918000, 4744285732566680580⟩ ⟨-5703448820851878180, 5703343694511364440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 12) steps 6 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703448820851878180, 5703343694511364440⟩ ⟨-6828721583519550960, 6828584386151459400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 12) steps 6 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828721583519550960, 6828584386151459400⟩ ⟨-8121596316174120780, 8121413122030253220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 12) steps 6 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121596316174120780, 8121413122030253220⟩ ⟨-9598048119861577320, 9597825740013495600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 12) steps 6 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598048119861577320, 9597825740013495600⟩ ⟨-11274485227547071740, 11274197598442647960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t5 := traceStep (rowOf 12) steps 6 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274485227547071740, 11274197598442647960⟩ ⟨-13196590835942243940, 13196218404864599580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t6 := traceStep (rowOf 12) steps 6 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196590835942243940, 13196218404864599580⟩ ⟨-15335849769633599220, 15335380826098330200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t7 := traceStep (rowOf 12) steps 6 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335849769633599220, 15335380826098330200⟩ ⟨-17712569242420436580, 17711966939529203040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t8 := traceStep (rowOf 12) steps 6 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712569242420436580, 17711966939529203040⟩ ⟨-20327604301855580100, 20326836913815884340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t9 := traceStep (rowOf 12) steps 6 16347366 120479 96 0x12df8000015730012f38000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327604301855580100, 20326836913815884340⟩ ⟨-22978277538254494680, 22977325785337502460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t10 := traceStep (rowOf 12) steps 6 16467845 88284 81 0x100100200400700e01c0380700e11c23840016208000012f780080000165480000166a8000011a88000012228008008008000016c78000016df8000011f880000141180080000115380080080000147680080000124c80000142f80080080080080080000129380000154e0012a68000015a9800800800800 ⟨-22978277538254494680, 22977325785337502460⟩ ⟨-25035423617944378800, 25034299500255222240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 12) steps 6 15176451 16556129) :=
  ⟨finishTrace ⟨-4744372555014918000, 4744285732566680580⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c6t0.down c6t1.down) (Trail.add c6t2.down (Trail.add c6t3.down c6t4.down))) (Trail.add (Trail.add c6t5.down (Trail.add c6t6.down c6t7.down)) (Trail.add c6t8.down (Trail.add c6t9.down c6t10.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 11) steps 7 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744356323645615880, 4744269947385577140⟩ ⟨-5703396753468183000, 5703288785525937900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 11) steps 7 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703396753468183000, 5703288785525937900⟩ ⟨-6828654766343938920, 6828514242760351680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 11) steps 7 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828654766343938920, 6828514242760351680⟩ ⟨-8121558723425270760, 8121386422708846140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 11) steps 7 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121558723425270760, 8121386422708846140⟩ ⟨-9598005223522728600, 9597778254700302240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 11) steps 7 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598005223522728600, 9597778254700302240⟩ ⟨-11274439720385504880, 11274157708920832740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t5 := traceStep (rowOf 11) steps 7 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274439720385504880, 11274157708920832740⟩ ⟨-13196556962513787240, 13196188942062952140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t6 := traceStep (rowOf 11) steps 7 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196556962513787240, 13196188942062952140⟩ ⟨-15335850686290555680, 15335376262514257740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t7 := traceStep (rowOf 11) steps 7 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335850686290555680, 15335376262514257740⟩ ⟨-17712586786632068520, 17711988373156123200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t8 := traceStep (rowOf 11) steps 7 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712586786632068520, 17711988373156123200⟩ ⟨-20327578574083963140, 20326830046570695060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t9 := traceStep (rowOf 11) steps 7 16347366 120479 96 0x12df8000015730012f38000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327578574083963140, 20326830046570695060⟩ ⟨-22978271219384843460, 22977306006886164780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t10 := traceStep (rowOf 11) steps 7 16467845 88284 89 0x100100200400700e01c0380700e11c23840016204004000012f740040040040000165440040000166a4004000011a84004000012224004008008008000016c78000016df8000011f880000141140040080000115380080080000147680080000124c80000142f80080080080080080000129380000154e0012a68000015a9800800800800 ⟨-22978271219384843460, 22977306006886164780⟩ ⟨-25035471585714719220, 25034331182686703220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 11) steps 7 15176451 16556129) :=
  ⟨finishTrace ⟨-4744356323645615880, 4744269947385577140⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c7t0.down c7t1.down) (Trail.add c7t2.down (Trail.add c7t3.down c7t4.down))) (Trail.add (Trail.add c7t5.down (Trail.add c7t6.down c7t7.down)) (Trail.add c7t8.down (Trail.add c7t9.down c7t10.down))))⟩
end
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P13
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 9) steps 8 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744379730253896180, 4744293162766498320⟩ ⟨-5703449522176344960, 5703339638408366220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 9) steps 8 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703449522176344960, 5703339638408366220⟩ ⟨-6828692963190130200, 6828557373809465700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 9) steps 8 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828692963190130200, 6828557373809465700⟩ ⟨-8121564796373950320, 8121392155634749740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 9) steps 8 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121564796373950320, 8121392155634749740⟩ ⟨-9598074075402878100, 9597850627466702160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 9) steps 8 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598074075402878100, 9597850627466702160⟩ ⟨-11274547427016685140, 11274249264011267520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t5 := traceStep (rowOf 9) steps 8 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274547427016685140, 11274249264011267520⟩ ⟨-13196604893535903420, 13196239943016067560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t6 := traceStep (rowOf 9) steps 8 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196604893535903420, 13196239943016067560⟩ ⟨-15335802083160355440, 15335326814729467560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t7 := traceStep (rowOf 9) steps 8 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335802083160355440, 15335326814729467560⟩ ⟨-17712579827793915960, 17711974813831117680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t8 := traceStep (rowOf 9) steps 8 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712579827793915960, 17711974813831117680⟩ ⟨-20327482943610711960, 20326715988087294660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t9 := traceStep (rowOf 9) steps 8 16347366 120479 96 0x12df8000015730012f38000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327482943610711960, 20326715988087294660⟩ ⟨-22978221692993965020, 22977244438922100600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t10 := traceStep (rowOf 9) steps 8 16467845 88284 82 0x100100200400700e01c0380700e11c23840016204004000012f780080000165480000166a8000011a88000012228008008008000016c78000016df8000011f880000141180080000115380080080000147680080000124c80000142f80080080080080080000129380000154e0012a68000015a9800800800800 ⟨-22978221692993965020, 22977244438922100600⟩ ⟨-25035398898756700020, 25034264044722761640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 9) steps 8 15176451 16556129) :=
  ⟨finishTrace ⟨-4744379730253896180, 4744293162766498320⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c8t0.down c8t1.down) (Trail.add c8t2.down (Trail.add c8t3.down c8t4.down))) (Trail.add (Trail.add c8t5.down (Trail.add c8t6.down c8t7.down)) (Trail.add c8t8.down (Trail.add c8t9.down c8t10.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 5) steps 9 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744388684361873540, 4744299191201217060⟩ ⟨-5703432217108637760, 5703323162657191260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 5) steps 9 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703432217108637760, 5703323162657191260⟩ ⟨-6828710546215945380, 6828570424644863580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 5) steps 9 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828710546215945380, 6828570424644863580⟩ ⟨-8121600835761583800, 8121421028583146760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 5) steps 9 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121600835761583800, 8121421028583146760⟩ ⟨-9598013236733185740, 9597790421753213820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 5) steps 9 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598013236733185740, 9597790421753213820⟩ ⟨-11274431170201210620, 11274149610829166460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 5) steps 9 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274431170201210620, 11274149610829166460⟩ ⟨-13196589362644730280, 13196226550394825280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t6 := traceStep (rowOf 5) steps 9 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196589362644730280, 13196226550394825280⟩ ⟨-15335783952480391680, 15335322719057881680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t7 := traceStep (rowOf 5) steps 9 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335783952480391680, 15335322719057881680⟩ ⟨-17712585137634733080, 17711976315934171740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t8 := traceStep (rowOf 5) steps 9 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712585137634733080, 17711976315934171740⟩ ⟨-20327633087971307700, 20326875758491504860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t9 := traceStep (rowOf 5) steps 9 16347366 117694 96 0x5730012f34004000016ba4004004004004004008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327633087971307700, 20326875758491504860⟩ ⟨-22915263909870846360, 22914304717239339600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t10 := traceStep (rowOf 5) steps 9 16465060 79175 96 0x40040000166a4004000011a84004000012224004004004004004004004000013643634004000016df4004000011f840040000141140040040040000115340040040040040040000147640040040040000124c40040000142f40040040040040040040040040040040040000129340040000154e0012a64004000015a94004004004004004004004000012df400400001 ⟨-22915263909870846360, 22914304717239339600⟩ ⟨-24752951874612604020, 24751818917297018400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t11 := traceStep (rowOf 5) steps 9 16544235 11894 24 0x100100200400700e01c0380700e11c23840016204004000012f7400400400400001654 ⟨-24752951874612604020, 24751818917297018400⟩ ⟨-25035475498881188460, 25034334713592459360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 5) steps 9 15176451 16556129) :=
  ⟨finishTrace ⟨-4744388684361873540, 4744299191201217060⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c9t0.down (Trail.add c9t1.down c9t2.down)) (Trail.add c9t3.down (Trail.add c9t4.down c9t5.down))) (Trail.add (Trail.add c9t6.down (Trail.add c9t7.down c9t8.down)) (Trail.add c9t9.down (Trail.add c9t10.down c9t11.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t0 := traceStep (rowOf 10) steps 10 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744355085540488460, 4744265197168024920⟩ ⟨-5703418698122720820, 5703309058667122980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t1 := traceStep (rowOf 10) steps 10 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703418698122720820, 5703309058667122980⟩ ⟨-6828647179915728720, 6828507220429663020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t2 := traceStep (rowOf 10) steps 10 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828647179915728720, 6828507220429663020⟩ ⟨-8121534119194886040, 8121357182552131140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t3 := traceStep (rowOf 10) steps 10 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121534119194886040, 8121357182552131140⟩ ⟨-9598019910609841620, 9597792697808954100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t4 := traceStep (rowOf 10) steps 10 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598019910609841620, 9597792697808954100⟩ ⟨-11274449178489596820, 11274152920167235560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t5 := traceStep (rowOf 10) steps 10 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274449178489596820, 11274152920167235560⟩ ⟨-13196574002675074620, 13196195418225785700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t6 := traceStep (rowOf 10) steps 10 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196574002675074620, 13196195418225785700⟩ ⟨-15335802610534118160, 15335324463402011460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t7 := traceStep (rowOf 10) steps 10 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335802610534118160, 15335324463402011460⟩ ⟨-17712543366745064040, 17711945627595484020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t8 := traceStep (rowOf 10) steps 10 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712543366745064040, 17711945627595484020⟩ ⟨-20327547334975851600, 20326790966687529660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t9 := traceStep (rowOf 10) steps 10 16347366 120479 96 0x12df8000015730012f38000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327547334975851600, 20326790966687529660⟩ ⟨-22978270555599037980, 22977301435372297440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t10 := traceStep (rowOf 10) steps 10 16467845 88284 83 0x100100200400700e01c0380700e11c23840016204004000012f740040080000165480000166a8000011a88000012228008008008000016c78000016df8000011f880000141180080000115380080080000147680080000124c80000142f80080080080080080000129380000154e0012a68000015a9800800800800 ⟨-22978270555599037980, 22977301435372297440⟩ ⟨-25035370513308040200, 25034250004481712960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done10 : PLift (Completed (rowOf 10) steps 10 15176451 16556129) :=
  ⟨finishTrace ⟨-4744355085540488460, 4744265197168024920⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c10t0.down c10t1.down) (Trail.add c10t2.down (Trail.add c10t3.down c10t4.down))) (Trail.add (Trail.add c10t5.down (Trail.add c10t6.down c10t7.down)) (Trail.add c10t8.down (Trail.add c10t9.down c10t10.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t0 := traceStep (rowOf 7) steps 11 15176451 130576 82 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000145a80080080080080080080080080080000135780080080080080000112c8008008008008008008008008008008000015e480080080080080000174a800400200100080040020010008004002001001 ⟨-4744392317855252580, 4744305482666346660⟩ ⟨-5703396951760274340, 5703290430302847900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t1 := traceStep (rowOf 7) steps 11 15307027 130691 74 0x80080080080080080080000173480080080000129a8008008008008008008008008008008008008008008008008008008008000011eb8008008008000010d0800800800800800800800800800800800800800001094800800800800800800800800800001160800800800800800800 ⟨-5703396951760274340, 5703290430302847900⟩ ⟨-6828693149964508200, 6828547750535515620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t2 := traceStep (rowOf 7) steps 11 15437718 130565 74 0x8008000015dd8008008008008008008008008008008008008008008000012008008008000017cc80080080080080080080080080000129d8008008008008008008008008008000010be8008008008008008008000017c7800800800800800800800800800800001333800800800800 ⟨-6828693149964508200, 6828547750535515620⟩ ⟨-8121597791559281400, 8121414309644423340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t3 := traceStep (rowOf 7) steps 11 15568283 130236 79 0x138180080080080080080080000108780080080080080000148780080000119c80080080080080000117680080080080080080080080080080080080080080080080000110b8008008008008008008008008008008008008008008008008000017a4800800001002800800800800800800001061800 ⟨-8121597791559281400, 8121414309644423340⟩ ⟨-9598005281918907000, 9597786871275324120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t4 := traceStep (rowOf 7) steps 11 15698519 130252 79 0x80080080080000114680080080080080080080080080080000109980080000118e8008008008000013408008008008008008000011558008000014cc800800800800800800001603800800800800800800001749800800800800800800001728800800800800800800800800800800800001380800800 ⟨-9598005281918907000, 9597786871275324120⟩ ⟨-11274463650541993020, 11274171228152931420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t5 := traceStep (rowOf 7) steps 11 15828771 130834 79 0x8008000013958008008008008008000017728008008008000012ab80080080000157380000147080080080080080080080080000120b8008008008008000015268008008008008008008008008008008008000015b880080080000170080000164b80080080000153e800800800800800800800800800 ⟨-11274463650541993020, 11274171228152931420⟩ ⟨-13196637555297190260, 13196257750873720740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t6 := traceStep (rowOf 7) steps 11 15959605 129366 85 0x80000115480080080080080000177c80080080000153a8008000010358008008008000012d58000016f180080080080080080000132480000108980080080080080080080000163b8008008008008000017768008000017a58008008008008000014618008008008000010928008008000015588008008008000015f4800800 ⟨-13196637555297190260, 13196257750873720740⟩ ⟨-15335906713624379400, 15335432330375409420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t7 := traceStep (rowOf 7) steps 11 16088971 129292 88 0x10cf8008008000011128008008000012678008008008008000011cf8008008000017328008008008008008008008008000010f78000016898008008008008008000013c08008008000012af8008000015d38008008008000013258008000016c3800800800800001362800800800800800800800001421800800001221800001465800 ⟨-15335906713624379400, 15335432330375409420⟩ ⟨-17712612384442515120, 17711998740097506600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t8 := traceStep (rowOf 7) steps 11 16218263 129103 93 0x8008000011a08008008008000013418008008000014a68008000015dd80000121c80080080080080000171600156880080000159a8008000016838000017490014cd8008008008000014ef80080080080080000179200173980000170480080000173f8008000017cd00178f8008000017cc800800001037800800800800800001076800800800001036800 ⟨-17712612384442515120, 17711998740097506600⟩ ⟨-20327601870156248220, 20326819898934044580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t9 := traceStep (rowOf 7) steps 11 16347366 120479 96 0x12df8000015730012f38000016ba8008008008000014108008008000015a60013598000015b00014ae8008008000015c70012f980080080080000158d80080080000120280080080080080000142380000107980080080000145580000129f8008000011108008008000014a280000131480080000133b8008000011e68008008000010c780080080080000128e800 ⟨-20327601870156248220, 20326819898934044580⟩ ⟨-22978309869961600140, 22977349257043752900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t10 := traceStep (rowOf 7) steps 11 16467845 88284 82 0x100100200400700e01c0380700e11c23840016208000012f780080000165480000166a8000011a88000012224004008008008000016c78000016df8000011f880000141180080000115380080080000147680080000124c80000142f80080080080080080000129380000154e0012a68000015a9800800800800 ⟨-22978309869961600140, 22977349257043752900⟩ ⟨-25035409132298681760, 25034294930437573620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done11 : PLift (Completed (rowOf 7) steps 11 15176451 16556129) :=
  ⟨finishTrace ⟨-4744392317855252580, 4744305482666346660⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c11t0.down c11t1.down) (Trail.add c11t2.down (Trail.add c11t3.down c11t4.down))) (Trail.add (Trail.add c11t5.down (Trail.add c11t6.down c11t7.down)) (Trail.add c11t8.down (Trail.add c11t9.down c11t10.down))))⟩
end
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to conclude the uniform inequality for all units of the prime modulus 13. -/

namespace Astra.P13
open Goldbach.PrimePilot Astra.Law Astra.Meter Astra.Final

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem all_rows : ∀ c<12, Completed (rowOf (Q13.g.residue c)) steps c 15176451 16556129 := by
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bound : ∀ a : ℕ, a<13 → a.Coprime 13 → ∀ x : ℕ, 10^11<x → x≤10^12 →
    |Abel.psi 13 a x - (x:ℝ)/↑(Nat.totient 13)|≤4*Real.sqrt x := by
  letI : NeZero plan13.q := ⟨by decide⟩
  exact finish_prime (s:=plan13) (g:=Q13.g) (f:=Q13.fast) (ρ:=Q13.rho) (E:=215)
    (first:=15176451) (limit:=16556129) aligns (by decide) Q13.correct Q13.uniform
    Q13.budget Q13.table_ok (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) steps ready all_rows

end Astra.P13
end
