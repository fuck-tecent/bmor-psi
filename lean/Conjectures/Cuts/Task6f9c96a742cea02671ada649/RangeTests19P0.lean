import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests47P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms19P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows19
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells19P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells19P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells19P3

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P19
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 18 565248 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At2 : PLift (load2 2 20 = reload 18 565248 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 18 565248 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 18 565248 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 18 565248 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At6 : PLift (load2 6 20 = reload 18 565248 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At7 : PLift (load2 7 20 = reload 18 565248 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At9 : PLift (load2 9 20 = reload 18 565248 raw2 9 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0 ∧ bill2C7.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 18 565248 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At3 : PLift (load3 3 20 = reload 18 565248 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 18 565248 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 18 565248 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P19

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P19
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan19 Q19.g := by
  refine ⟨?_,rfl,Q19.valid,Q19.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 138 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 18 565248 (shard 565248 0 (series plan19 Q19.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=138) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 18 565248 (shard 565248 0 (series plan19 Q19.g 1)) ∧
    fee1 0 = size 18 565248 (shard 565248 0 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 565248 0 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 138 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 18 565248 (shard 565248 1 (series plan19 Q19.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=138) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 18 565248 (shard 565248 1 (series plan19 Q19.g 1)) ∧
    fee1 1 = size 18 565248 (shard 565248 1 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 565248 1 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 138 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 18 565248 (shard 565248 2 (series plan19 Q19.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=138) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 18 565248 (shard 565248 2 (series plan19 Q19.g 1)) ∧
    fee1 2 = size 18 565248 (shard 565248 2 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 565248 2 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 138 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 18 565248 (shard 565248 3 (series plan19 Q19.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=138) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 18 565248 (shard 565248 3 (series plan19 Q19.g 1)) ∧
    fee1 3 = size 18 565248 (shard 565248 3 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 565248 3 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 138 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 18 565248 (shard 565248 4 (series plan19 Q19.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=138) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 18 565248 (shard 565248 4 (series plan19 Q19.g 1)) ∧
    fee1 4 = size 18 565248 (shard 565248 4 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 565248 4 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 138 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 18 565248 (shard 565248 5 (series plan19 Q19.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=138) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 18 565248 (shard 565248 5 (series plan19 Q19.g 1)) ∧
    fee1 5 = size 18 565248 (shard 565248 5 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 565248 5 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 138 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 18 565248 (shard 565248 6 (series plan19 Q19.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=138) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 18 565248 (shard 565248 6 (series plan19 Q19.g 1)) ∧
    fee1 6 = size 18 565248 (shard 565248 6 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 565248 6 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 138 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 18 565248 (shard 565248 7 (series plan19 Q19.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=138) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 18 565248 (shard 565248 7 (series plan19 Q19.g 1)) ∧
    fee1 7 = size 18 565248 (shard 565248 7 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 565248 7 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 138 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 18 565248 (shard 565248 8 (series plan19 Q19.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=138) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 18 565248 (shard 565248 8 (series plan19 Q19.g 1)) ∧
    fee1 8 = size 18 565248 (shard 565248 8 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 565248 8 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 138 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 18 565248 (shard 565248 9 (series plan19 Q19.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=138) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 18 565248 (shard 565248 9 (series plan19 Q19.g 1)) ∧
    fee1 9 = size 18 565248 (shard 565248 9 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 565248 9 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 138 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 18 565248 (shard 565248 10 (series plan19 Q19.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=138) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 18 565248 (shard 565248 10 (series plan19 Q19.g 1)) ∧
    fee1 10 = size 18 565248 (shard 565248 10 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 565248 10 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved10.trans h.1,h.2⟩

theorem onPage11 : source 11 = panel 138 11 plate11 := rfl
theorem atomPage11 : source 11 20 = plate 20 18 565248 (shard 565248 11 (series plan19 Q19.g 1)) :=
  (congrFun onPage11 20).trans (sourceBlock aligns (n:=138) (i:=11) plate11)
theorem rootPage11 : load1 11 20 = plate 20 18 565248 (shard 565248 11 (series plan19 Q19.g 1)) ∧
    fee1 11 = size 18 565248 (shard 565248 11 (series plan19 Q19.g 1)) := by
  have h := inventory_item (z:=root11.val) (x:=source 11 20) (f:=(shard 565248 11 (series plan19 Q19.g 1))) (m:=565248) (h:=18) (fee:=fee1 11)
    (by decide) (by unfold Room; decide) (oneBound aligns 565248 11) key11
    atomPage11 root11.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved11.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 18 565248 14 (series plan19 Q19.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=565248) (i:=12) (by decide)
    exact ⟨(past 12 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=565248) (i:=13) (by decide)
    exact ⟨(past 13 (by decide)).trans h.1,h.2⟩
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P19
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 18 565248 8 (series plan19 Q19.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan19 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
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
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P19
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
end Astra.P19
namespace Astra.P19
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 18 565248 14 6789447 7667427 12 (series plan19 Q19.g 1) (series plan19 Q19.g 1) raw2 := by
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
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 18 565248 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At8 : PLift (load2 8 20 = reload 18 565248 raw2 8 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At10 : PLift (load2 10 20 = reload 18 565248 raw2 10 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At11 : PLift (load2 11 20 = reload 18 565248 raw2 11 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<12, load2 i 20 = reload 18 565248 raw2 i 20 := by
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
  · exact branchStamp2At11.down
theorem available2 : Inventory 18 565248 12 (series plan19 Q19.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 18 565248 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P19
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 18 565248 8 (series plan19 Q19.g 2) book2 := by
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
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P19.Half3B1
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
end Astra.P19.Half3B1
namespace Astra.P19.Half3B0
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
end Astra.P19.Half3B0
namespace Astra.P19
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 18 565248 12 5355300 6233281 6
    (partField 565248 7 false (series plan19 Q19.g 1)) (series plan19 Q19.g 2) Half3B0.raw := by
  have l : Inventory 18 565248 12 (series plan19 Q19.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 18 565248 12 (series plan19 Q19.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=18) (s:=6) z3R6.property)
    · exact onlyPrice (v:=Half3B0.raw 7) (s:=7) (e:=8)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=18) (s:=7) Half3B0.stored7.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg8) Half3B0.stored8.property Half3B0.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg11) Half3B0.stored11.property Half3B0.ok11.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 18 565248 12 5355300 6233281 0
    (partField 565248 7 true (series plan19 Q19.g 1)) (series plan19 Q19.g 2) Half3B1.raw := by
  have l : Inventory 18 565248 12 (series plan19 Q19.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 18 565248 12 (series plan19 Q19.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=18) (s:=6) Half3B1.stored6.property)
    · exact onlyPrice (v:=Half3B1.raw 7) (s:=7) (e:=8)
        (fun j hj => (cost_part (cut:=7) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=18) (s:=7) Half3B1.stored7.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg8) Half3B1.stored8.property Half3B1.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg11) Half3B1.stored11.property Half3B1.ok11.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 18 565248 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 18 565248 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At4 : PLift (load3 4 20 = reload 18 565248 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<6, load3 i 20 = reload 18 565248 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact joined3At3.down
  · exact branchStamp3At4.down
  · exact joined3At5.down
theorem available3 : Inventory 18 565248 6 (series plan19 Q19.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 18 565248 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P19
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 18 565248 3 (series plan19 Q19.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P19
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P19
namespace Astra.P19
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 18 565248 6 2487006 3364989 0 (series plan19 Q19.g 2) (series plan19 Q19.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=18) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=18) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=18) (s:=2) z5R2.property)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P19
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P19
namespace Astra.P19
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 18 565248 4 1052859 1930843 0 (series plan19 Q19.g 3) (series plan19 Q19.g 3) raw6 := by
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
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P19
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R8 : PLift (z4R8.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P19
namespace Astra.P19
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 18 565248 9 3921153 4799135 1 (series plan19 Q19.g 2) (series plan19 Q19.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=18) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=18) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=18) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=18) (s:=4) z4R4.property)
    · exact Or.inl (accepted (r:=route4R5) z4R5.property pass4R5.down)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)
    · exact Or.inl (accepted (r:=route4R8) z4R8.property pass4R8.down)

theorem available4 : Inventory 18 565248 1 (series plan19 Q19.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P19
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P19
namespace Astra.P19
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 18 565248 1 0 496697 0 (series plan19 Q19.g 3) (series plan19 Q19.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P19
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<12, heads 18 565248 20 565248 (load1 i 20)=initialValues i := by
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
theorem response1 : Responds 18 1434146 9657740 10535719 (series plan19 Q19.g 1) (steps 1) := by
  refine initialRows (n:=12) (m:=565248) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan19 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 11*(1434146+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 18 2868292 9657739 10535719 (series plan19 Q19.g 2) (steps 2) := by
  have bits : ∀ s : Fin 14, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=9657739) (e:=10535719) (b:=2868292) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 18 4302438 9657738 10535719 (series plan19 Q19.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 12, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 12, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 18 (partField 565248 7 false (series plan19 Q19.g 1)) (series plan19 Q19.g 2)) (a:=9657738) (e:=10535719) (b:=4302438) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 18 (partField 565248 7 true (series plan19 Q19.g 1)) (series plan19 Q19.g 2)) (a:=9657738) (e:=10535719) (b:=4302438) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 565248 7 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=9657738) (e:=10535719) (b:=4302438) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=9657738) (e:=10535719) (b:=4302438) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 18 5736584 9657737 10535719 (series plan19 Q19.g 4) (steps 4) := by
  have bits : ∀ s : Fin 9, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=9657737) (e:=10535719) (b:=5736584) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 18 7170730 9657736 10535719 (series plan19 Q19.g 5) (steps 5) := by
  have bits : ∀ s : Fin 6, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=9657736) (e:=10535719) (b:=7170730) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 18 8604876 9657735 10535719 (series plan19 Q19.g 6) (steps 6) := by
  have bits : ∀ s : Fin 4, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=9657735) (e:=10535719) (b:=8604876) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 18 10039022 9657734 10535719 (series plan19 Q19.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=9657734) (e:=10535719) (b:=10039022) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 18 (k*1434146) (9657741-k) 10535719 (series plan19 Q19.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P19
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨18,11,204,Q19.budget a,boundary⟩
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P19
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012782149203510160, 2012725102978517760⟩ ⟨-2678563360527605040, 2678482395588168960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678563360527605040, 2678482395588168960⟩ ⟨-3525225435419622060, 3525103104521094180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525225435419622060, 3525103104521094180⟩ ⟨-4563971165957432460, 4563790795087146000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563971165957432460, 4563790795087146000⟩ ⟨-5827310482538078940, 5827045671977397420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827310482538078940, 5827045671977397420⟩ ⟨-7319020765966048860, 7318646080850809320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 10305568 97767 96 0x4004004000015664004004004000011574004004004000015234004000010d34004000012cb40040080040040000148200159f4004000015bf40040000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7319020765966048860, 7318646080850809320⟩ ⟨-8630527446256213260, 8630013323107025640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t6 := traceStep (rowOf 1) steps 0 10403335 77227 96 0x4000013763750013770016f70010a54004004004004004000011db40040040040000139800173800139f0012404004004004000013ac0016414004004004000012ce4004004004000012bb8004004008000017b90017934004000017d80013d98000013fa3f940040000100980000142440040000143d40040000107a4004004004000014db4004004004000010e6400 ⟨-8630527446256213260, 8630013323107025640⟩ ⟨-9763961130395376240, 9763311103513841580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t7 := traceStep (rowOf 1) steps 0 10480562 55157 90 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000013133120012dc2dc40040040040000116740040000117740040000132c32b0014c540040000101d40040040040000150540040000134734600113540040040040040040040040000135d35d0013600013633630013fc3fb400400400 ⟨-9763961130395376240, 9763311103513841580⟩ ⟨-10621285885185118500, 10620524959439731560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 9657741 10535719) :=
  ⟨finishTrace ⟨-2012782149203510160, 2012725102978517760⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c0t0.down c0t1.down) (Trail.add c0t2.down c0t3.down)) (Trail.add (Trail.add c0t4.down c0t5.down) (Trail.add c0t6.down c0t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 2) steps 1 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012760379278781860, 2012701779513048960⟩ ⟨-2678545991321986380, 2678460262066378860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 2) steps 1 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678545991321986380, 2678460262066378860⟩ ⟨-3525203719906519980, 3525082317948526860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 2) steps 1 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525203719906519980, 3525082317948526860⟩ ⟨-4563936857352365640, 4563761550858796860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 2) steps 1 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563936857352365640, 4563761550858796860⟩ ⟨-5827298445189219600, 5827031565722920980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 2) steps 1 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827298445189219600, 5827031565722920980⟩ ⟨-7318993968507932760, 7318616006833375020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 2) steps 1 10305568 109605 96 0x40000107a8008000014db8008000010e68008000015668008000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7318993968507932760, 7318616006833375020⟩ ⟨-8798812347793789860, 8798288035801372920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t6 := traceStep (rowOf 2) steps 1 10415173 79944 96 0x4004004004004000016ba0013600016c60013fc3fb4004004004000016eb0013770016f70010a54004004004004004000011db40040040040000139800173800139f0012404004004004000013ac0016414004004004000012ce4004004004000012bb4004004004008000017b90017938000017d80013d94004000017f380000100940040000142440040000143d400 ⟨-8798812347793789860, 8798288035801372920⟩ ⟨-9985604368947116700, 9984923555739576780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t7 := traceStep (rowOf 2) steps 1 10495117 40602 67 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000016250015b84004004004000011674004000011774004000016570014c540040000101d40040040040000150540040000168d001135400400400 ⟨-9985604368947116700, 9984923555739576780⟩ ⟨-10621239355187585460, 10620492085025033400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 2) steps 1 9657741 10535719) :=
  ⟨finishTrace ⟨-2012760379278781860, 2012701779513048960⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c1t0.down c1t1.down) (Trail.add c1t2.down c1t3.down)) (Trail.add (Trail.add c1t4.down c1t5.down) (Trail.add c1t6.down c1t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 4) steps 2 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012752360357037880, 2012692632962949000⟩ ⟨-2678537513402832900, 2678454883616691480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 4) steps 2 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678537513402832900, 2678454883616691480⟩ ⟨-3525182705174505480, 3525059070416698080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 4) steps 2 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525182705174505480, 3525059070416698080⟩ ⟨-4563930501347431620, 4563753072052613880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 4) steps 2 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563930501347431620, 4563753072052613880⟩ ⟨-5827286972489663940, 5827023999996488520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 4) steps 2 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827286972489663940, 5827023999996488520⟩ ⟨-7319012065513894620, 7318629204155174220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 4) steps 2 10305568 110629 96 0x80000107a8008000014db8008000010e68008000015668008000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7319012065513894620, 7318629204155174220⟩ ⟨-8813450914761992940, 8812926887521088640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t6 := traceStep (rowOf 4) steps 2 10416197 88338 96 0x4000015054004000013473460011354004004004004004004004000016ba0013600016c60013fc3fb4004004004000016eb0013770016f70010a54004004004004004000011db40040080000139800173800139f0012408008000013ac0016418008000012ce8008000012bb8008008000017b90017938000017d80013d98000017f380000100980000142480000143d ⟨-8813450914761992940, 8812926887521088640⟩ ⟨-10131130636493856780, 10130445451289324700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t7 := traceStep (rowOf 4) steps 2 10504535 31184 57 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000013133120015b840040040040000116740040000117740040000132c32b0014c540040000101d400400400 ⟨-10131130636493856780, 10130445451289324700⟩ ⟨-10621213114082498760, 10620447289896103800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 4) steps 2 9657741 10535719) :=
  ⟨finishTrace ⟨-2012752360357037880, 2012692632962949000⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c2t0.down c2t1.down) (Trail.add c2t2.down c2t3.down)) (Trail.add (Trail.add c2t4.down c2t5.down) (Trail.add c2t6.down c2t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 8) steps 3 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012776707168263400, 2012721311835039960⟩ ⟨-2678559963941287440, 2678472968584072800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 8) steps 3 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678559963941287440, 2678472968584072800⟩ ⟨-3525210686473273140, 3525089788577570640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 8) steps 3 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525210686473273140, 3525089788577570640⟩ ⟨-4563933453404834880, 4563750461762034480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 8) steps 3 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563933453404834880, 4563750461762034480⟩ ⟨-5827277334799866120, 5827014379406162460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 8) steps 3 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827277334799866120, 5827014379406162460⟩ ⟨-7318993793806083060, 7318608919794222540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 8) steps 3 10305568 101070 96 0x4004000010e64004004004000015664004004004000011574004004004000015238000010d34004000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7318993793806083060, 7318608919794222540⟩ ⟨-8677174286815478220, 8676655520999209380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t6 := traceStep (rowOf 8) steps 3 10406638 72899 96 0x6eb00137700137c37b0010a54004004004004004000011db40040040040000139800139c39c00139f0012404004004004000013ac0016414004004004000012ce4004008000012bb4004004004004004000013dd3dc0013ca3c94004000013ec3ec0013d94004000013fa3f940040000100940040000142440040000143d40040000107a4004004004000014db400400 ⟨-8677174286815478220, 8676655520999209380⟩ ⟨-9748488443994826260, 9747840590303463060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t7 := traceStep (rowOf 8) steps 3 10479537 56182 91 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000013133120012dc2dc40040040040000116740040000117740040000132c32b0014c540040000101d40040040040000150540040000134734600113540040040040040040040040000135d35d0013600016c60013fc3fb400400400400001 ⟨-9748488443994826260, 9747840590303463060⟩ ⟨-10621267077746991120, 10620513692286601320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 8) steps 3 9657741 10535719) :=
  ⟨finishTrace ⟨-2012776707168263400, 2012721311835039960⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c3t0.down c3t1.down) (Trail.add c3t2.down c3t3.down)) (Trail.add (Trail.add c3t4.down c3t5.down) (Trail.add c3t6.down c3t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 16) steps 4 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012788259891153220, 2012731558443566100⟩ ⟨-2678545884760606980, 2678460722783632080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 16) steps 4 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678545884760606980, 2678460722783632080⟩ ⟨-3525206680029928320, 3525081458122942200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 16) steps 4 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525206680029928320, 3525081458122942200⟩ ⟨-4563962069489446260, 4563784348963126560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 16) steps 4 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563962069489446260, 4563784348963126560⟩ ⟨-5827316947856165580, 5827051782477726780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 16) steps 4 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827316947856165580, 5827051782477726780⟩ ⟨-7319028590500906860, 7318648313212148220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 16) steps 4 10305568 104362 96 0x14db4004004004000010e64004004004000015664004008000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7319028590500906860, 7318648313212148220⟩ ⟨-8723972091576923160, 8723454757142308260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t6 := traceStep (rowOf 16) steps 4 10409930 69608 96 0x137637500137700137c37b0010a54004004004004004000011db40040040040000139800139c39c00139f0012404004004004000013ac0013213204004004004000012ce4004004004000012bb4004004004004004000013dd3dc0013ca3c94004000013ec3ec0013d94004000013fa3f940040000100940040000142440040000143d40040000107a400400400400 ⟨-8723972091576923160, 8723454757142308260⟩ ⟨-9748540830703503780, 9747903822020744940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t7 := traceStep (rowOf 16) steps 4 10479538 56181 91 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000013133120012dc2dc40040040040000116740040000117740040000132c32b0014c540040000101d40040040040000150540040000134734600113540040040040040040040040000135d35d0013600013633630013fc3fb400400400400 ⟨-9748540830703503780, 9747903822020744940⟩ ⟨-10621254840633303300, 10620497123074144740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 16) steps 4 9657741 10535719) :=
  ⟨finishTrace ⟨-2012788259891153220, 2012731558443566100⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c4t0.down c4t1.down) (Trail.add c4t2.down c4t3.down)) (Trail.add (Trail.add c4t4.down c4t5.down) (Trail.add c4t6.down c4t7.down)))⟩
end
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P19
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 13) steps 5 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012764147684807860, 2012707791021470340⟩ ⟨-2678536122938704980, 2678449230369054660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 13) steps 5 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678536122938704980, 2678449230369054660⟩ ⟨-3525165673057233240, 3525043063077501420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 13) steps 5 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525165673057233240, 3525043063077501420⟩ ⟨-4563943839469533120, 4563767575007431980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 13) steps 5 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563943839469533120, 4563767575007431980⟩ ⟨-5827303153121194080, 5827037953560369000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 13) steps 5 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827303153121194080, 5827037953560369000⟩ ⟨-7319039956805912580, 7318659519314954160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t5 := traceStep (rowOf 13) steps 5 10305568 110629 96 0x80000107a8008000014db8008000010e68008000015668008000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7319039956805912580, 7318659519314954160⟩ ⟨-8813451159892165500, 8812915241911839240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t6 := traceStep (rowOf 13) steps 5 10416197 82302 96 0x11354004004004004004004004000016ba0013600013633630013fc3fb4004004004000016eb0013770016f70010a54004004004004004000011db40040040040000139800173800139f0012404004004004000013ac0016414004004004000012ce4004004004000012bb8008008000017b90017938000017d80013d98000017f380000100980000142480000143d ⟨-8813451159892165500, 8812915241911839240⟩ ⟨-10037768748908529300, 10037092394137599000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t7 := traceStep (rowOf 13) steps 5 10498499 37220 64 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000016250015b840040040040000116740040000117740040000132c32b0014c540040000101d400400400400001505400400001347346 ⟨-10037768748908529300, 10037092394137599000⟩ ⟨-10621226655961479600, 10620454663291662420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 13) steps 5 9657741 10535719) :=
  ⟨finishTrace ⟨-2012764147684807860, 2012707791021470340⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c5t0.down c5t1.down) (Trail.add c5t2.down c5t3.down)) (Trail.add (Trail.add c5t4.down c5t5.down) (Trail.add c5t6.down c5t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 7) steps 6 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012759430197215560, 2012705097605304900⟩ ⟨-2678544778897553580, 2678463053484631560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 7) steps 6 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678544778897553580, 2678463053484631560⟩ ⟨-3525193679283262560, 3525064829049471120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 7) steps 6 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525193679283262560, 3525064829049471120⟩ ⟨-4563934407708833640, 4563754336478515500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 7) steps 6 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563934407708833640, 4563754336478515500⟩ ⟨-5827253286258919200, 5826991895392355940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 7) steps 6 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827253286258919200, 5826991895392355940⟩ ⟨-7318942285328486400, 7318559674962269160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t5 := traceStep (rowOf 7) steps 6 10305568 101070 96 0x4004000010e64004004004000015664004004004000011574004004004000015234004000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7318942285328486400, 7318559674962269160⟩ ⟨-8677056831974903820, 8676541470983877540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t6 := traceStep (rowOf 7) steps 6 10406638 71127 96 0x37700137c37b0010a54004004004004004000011db40040040040000139800139c39c00139f0012404004004004000013ac0013213204004004004000012ce4004004004000012bb4004004004004004000013dd3dc0013ca3c94004000013ec3ec0013d94004000013fa3f940040000100940040000142440040000143d40040000107a4004004004000014db400400 ⟨-8677056831974903820, 8676541470983877540⟩ ⟨-9721610099249658540, 9720981092978079540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t7 := traceStep (rowOf 7) steps 6 10477765 57953 96 0x100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000013133120012dc2dc40040040020020000116720020040000117740040000132c32b0014c540040000101d40040040040000150540040000134734600113540040040040040040040040000135d35d0013600013633630013fc3fb400400400400001376375001 ⟨-9721610099249658540, 9720981092978079540⟩ ⟨-10621158027443262600, 10620401535758318220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t8 := traceStep (rowOf 7) steps 6 10535718 1 1 0x1 ⟨-10621158027443262600, 10620401535758318220⟩ ⟨-10621173209693726400, 10620418209093580860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 7) steps 6 9657741 10535719) :=
  ⟨finishTrace ⟨-2012759430197215560, 2012705097605304900⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c6t0.down c6t1.down) (Trail.add c6t2.down c6t3.down)) (Trail.add (Trail.add c6t4.down c6t5.down) (Trail.add c6t6.down (Trail.add c6t7.down c6t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 14) steps 7 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012754195095343420, 2012697420636231420⟩ ⟨-2678532786266465940, 2678448306653093520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 14) steps 7 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678532786266465940, 2678448306653093520⟩ ⟨-3525208946622843480, 3525085886748721260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 14) steps 7 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525208946622843480, 3525085886748721260⟩ ⟨-4563958749162033900, 4563777183981298920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 14) steps 7 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563958749162033900, 4563777183981298920⟩ ⟨-5827327076132281020, 5827060217990376120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 14) steps 7 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827327076132281020, 5827060217990376120⟩ ⟨-7319025425355126840, 7318639928026831320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t5 := traceStep (rowOf 14) steps 7 10305568 102094 96 0x4004004000010e64004004004000015664004004004000011574004004004000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7319025425355126840, 7318639928026831320⟩ ⟨-8691693850306340160, 8691178854425896920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t6 := traceStep (rowOf 14) steps 7 10407662 70104 96 0x137700137c37b0010a54004004004004004000011db40040040040000139800139c39c00139f0012404004004004000013ac0013213204004004004000012ce4004004004000012bb4004004004004004000013dd3dc0013ca3c94004000013ec3ec0013d94004000013fa3f940040000100940040000142440040000143d40040000107a4004004004000014db400 ⟨-8691693850306340160, 8691178854425896920⟩ ⟨-9721773213385317840, 9721133570608891620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t7 := traceStep (rowOf 14) steps 7 10477766 57950 96 0x200400901202404808f11e23d0010fc20020020020000120920920020040000111d40020020000112c4004000013133120012dc2dc40040040040000116740040000117740040000132c32b0014c540040000101d40040040040000150540040000134734600113540040040040040040040040000135d35d0013600013633630013fc3fb400400400400001376375 ⟨-9721773213385317840, 9721133570608891620⟩ ⟨-10621255096742189340, 10620492543012549540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t8 := traceStep (rowOf 14) steps 7 10535716 3 3 0x1001001 ⟨-10621255096742189340, 10620492543012549540⟩ ⟨-10621303510891341240, 10620539111513210460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 14) steps 7 9657741 10535719) :=
  ⟨finishTrace ⟨-2012754195095343420, 2012697420636231420⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c7t0.down c7t1.down) (Trail.add c7t2.down c7t3.down)) (Trail.add (Trail.add c7t4.down c7t5.down) (Trail.add c7t6.down (Trail.add c7t7.down c7t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 9) steps 8 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012790187210317900, 2012732690741660580⟩ ⟨-2678571196640862180, 2678486791038100140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 9) steps 8 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678571196640862180, 2678486791038100140⟩ ⟨-3525218052426676620, 3525097808527557780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 9) steps 8 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525218052426676620, 3525097808527557780⟩ ⟨-4563975376513342020, 4563798263714484900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 9) steps 8 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563975376513342020, 4563798263714484900⟩ ⟨-5827329546468686340, 5827073926419043620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 9) steps 8 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827329546468686340, 5827073926419043620⟩ ⟨-7318975307900576040, 7318596121286002140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t5 := traceStep (rowOf 9) steps 8 10305568 108580 96 0x7a4004004004000014db8008000010e68008000015668008000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7318975307900576040, 7318596121286002140⟩ ⟨-8784170615295089280, 8783643637026189960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t6 := traceStep (rowOf 9) steps 8 10414148 71526 96 0x13fc3fb40040040040000137637500137700137c37b0010a54004004004004004000011db40040040040000139800139c39c00139f0012404004004004000013ac0016414004004004000012ce4004004004000012bb4004004004004004000013dd3dc0017934004000013ec3ec0013d94004000013fa3f940040000100940040000142440040000143d400400001 ⟨-8784170615295089280, 8783643637026189960⟩ ⟨-9841726472559234120, 9841073270067272940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t7 := traceStep (rowOf 9) steps 8 10485674 50045 81 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000016250015b84004004004000011674004000011774004000016570014c540040000101d40040040040000150540040000134734600113540040040040040040040040000135d35d001360001363363 ⟨-9841726472559234120, 9841073270067272940⟩ ⟨-10621219802169985680, 10620455730262929180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 9) steps 8 9657741 10535719) :=
  ⟨finishTrace ⟨-2012790187210317900, 2012732690741660580⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c8t0.down c8t1.down) (Trail.add c8t2.down c8t3.down)) (Trail.add (Trail.add c8t4.down c8t5.down) (Trail.add c8t6.down c8t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 18) steps 9 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012750730517955820, 2012693096139814200⟩ ⟨-2678525427035915520, 2678442447839466000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 18) steps 9 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678525427035915520, 2678442447839466000⟩ ⟨-3525192366667691580, 3525067619653763400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 18) steps 9 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525192366667691580, 3525067619653763400⟩ ⟨-4563913367881322280, 4563738120443378520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 18) steps 9 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563913367881322280, 4563738120443378520⟩ ⟨-5827279865045547300, 5827018157861975760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 18) steps 9 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827279865045547300, 5827018157861975760⟩ ⟨-7318986693735955980, 7318598711927820240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 18) steps 9 10305568 104361 96 0x4db4004008000010e68004004000015664004008000011578008000015234004000010d34004000012cb40040080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7318986693735955980, 7318598711927820240⟩ ⟨-8723859873159549720, 8723329549064297580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t6 := traceStep (rowOf 18) steps 9 10409929 69609 96 0x137637500137700137c37b0010a54004004004004004000011db40040040040000139800139c39c00139f0012404004004004000013ac0016414004004004000012ce4004004004000012bb4004004004004004000013dd3dc0013ca3c94004000013ec3ec0013d94004000013fa3f940040000100940040000142440040000143d40040000107a400400400400001 ⟨-8723859873159549720, 8723329549064297580⟩ ⟨-9748427687827292100, 9747769772433983640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t7 := traceStep (rowOf 18) steps 9 10479538 56181 94 0x100100100200400901202404808f11e23d0010fc20020020020000141240020020000111d40040000112c4004000013133120012dc2dc40040040040000116740040000117740040000132c32b0014c540040000101d40040040040000150540040000134734600113540040040040040040040040000135d35d0013600013633630013fc3fb400400400400 ⟨-9748427687827292100, 9747769772433983640⟩ ⟨-10621173929006631900, 10620414684814349520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 18) steps 9 9657741 10535719) :=
  ⟨finishTrace ⟨-2012750730517955820, 2012693096139814200⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c9t0.down c9t1.down) (Trail.add c9t2.down c9t3.down)) (Trail.add (Trail.add c9t4.down c9t5.down) (Trail.add c9t6.down c9t7.down)))⟩
end
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P19
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t0 := traceStep (rowOf 17) steps 10 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012777229178540860, 2012719189174559040⟩ ⟨-2678563322735425020, 2678480799819421380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t1 := traceStep (rowOf 17) steps 10 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678563322735425020, 2678480799819421380⟩ ⟨-3525185198611887300, 3525064750631345460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t2 := traceStep (rowOf 17) steps 10 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525185198611887300, 3525064750631345460⟩ ⟨-4563956213409897780, 4563773593137890460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t3 := traceStep (rowOf 17) steps 10 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563956213409897780, 4563773593137890460⟩ ⟨-5827293162735838920, 5827025885691863580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t4 := traceStep (rowOf 17) steps 10 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827293162735838920, 5827025885691863580⟩ ⟨-7319000874321333960, 7318624167851941140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t5 := traceStep (rowOf 17) steps 10 10305568 110629 96 0x80000107a8008000014db8008000010e68008000015668008000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7319000874321333960, 7318624167851941140⟩ ⟨-8813463525879498360, 8812923731847508140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t6 := traceStep (rowOf 17) steps 10 10416197 88338 96 0x40000150540040000168d0011354004004004004004004004000016ba0013600016c60013fc3fb4004004004000016eb0013770016f70010a54004004004004004000011db80040040000139800173800139f0012404004008000013ac0016418008000012ce8008000012bb8008008000017b90017938000017d80013d98000017f380000100980000142480000143d ⟨-8813463525879498360, 8812923731847508140⟩ ⟨-10131154138524897240, 10130461832455875960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t7 := traceStep (rowOf 17) steps 10 10504535 31184 57 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000013133120012dc2dc4004004004000011674004000011774004000016570014c540040000101d400400400 ⟨-10131154138524897240, 10130461832455875960⟩ ⟨-10621186520433605340, 10620435825354776400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done10 : PLift (Completed (rowOf 17) steps 10 9657741 10535719) :=
  ⟨finishTrace ⟨-2012777229178540860, 2012719189174559040⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c10t0.down c10t1.down) (Trail.add c10t2.down c10t3.down)) (Trail.add (Trail.add c10t4.down c10t5.down) (Trail.add c10t6.down c10t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t0 := traceStep (rowOf 15) steps 11 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012790694029598560, 2012733238131294000⟩ ⟨-2678570943886085220, 2678489337687203460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t1 := traceStep (rowOf 15) steps 11 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678570943886085220, 2678489337687203460⟩ ⟨-3525219674579835120, 3525098522554707420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t2 := traceStep (rowOf 15) steps 11 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525219674579835120, 3525098522554707420⟩ ⟨-4563957878929849260, 4563782829828602100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t3 := traceStep (rowOf 15) steps 11 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563957878929849260, 4563782829828602100⟩ ⟨-5827333416262207500, 5827073243760354180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t4 := traceStep (rowOf 15) steps 11 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827333416262207500, 5827073243760354180⟩ ⟨-7318987225709589360, 7318602814817080080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t5 := traceStep (rowOf 15) steps 11 10305568 108581 96 0x107a8008000014db8008000010e68008000015668008000011578008000015238000010d38000012cb80080040040000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7318987225709589360, 7318602814817080080⟩ ⟨-8784167019658161600, 8783641723027472280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t6 := traceStep (rowOf 15) steps 11 10414149 84349 96 0x1354004004004004004004004000016ba0013600016c60013fc3fb4004004004000016eb0013770016f70010a54004004004004004000011db40040040040000139800173800139f0012404004004004000013ac0016418008000012ce4004004004000012bb8008008000017b90017934004000017d80013d94004000017f380000100940040000142480000143d800 ⟨-8784167019658161600, 8783641723027472280⟩ ⟨-10037802907330989420, 10037127430150031400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t7 := traceStep (rowOf 15) steps 11 10498498 37221 63 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000016250015b84004004004000011674004000011774004000016570014c540040000101d40040040040000150540040000168d001 ⟨-10037802907330989420, 10037127430150031400⟩ ⟨-10621250387593477380, 10620496502025101160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done11 : PLift (Completed (rowOf 15) steps 11 9657741 10535719) :=
  ⟨finishTrace ⟨-2012790694029598560, 2012733238131294000⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c11t0.down c11t1.down) (Trail.add c11t2.down c11t3.down)) (Trail.add (Trail.add c11t4.down c11t5.down) (Trail.add c11t6.down c11t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t0 := traceStep (rowOf 11) steps 12 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012771255384575560, 2012711588826747060⟩ ⟨-2678553268732301940, 2678467736792276100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t1 := traceStep (rowOf 11) steps 12 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678553268732301940, 2678467736792276100⟩ ⟨-3525194894552856420, 3525070514146256040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t2 := traceStep (rowOf 11) steps 12 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525194894552856420, 3525070514146256040⟩ ⟨-4563933322634173320, 4563752137266339780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t3 := traceStep (rowOf 11) steps 12 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563933322634173320, 4563752137266339780⟩ ⟨-5827260845398287540, 5827002211742300820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t4 := traceStep (rowOf 11) steps 12 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827260845398287540, 5827002211742300820⟩ ⟨-7318985127890664900, 7318595284926124500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t5 := traceStep (rowOf 11) steps 12 10305568 110629 96 0x80000107a8008000014db8008000010e68008000015668008000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7318985127890664900, 7318595284926124500⟩ ⟨-8813434406114160060, 8812903427256448380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t6 := traceStep (rowOf 11) steps 12 10416197 86028 96 0x40040000168d0011354004004004004004004004000016ba0013600016c60013fc3fb4004004004000016eb0013770016f70010a54004004004004004000011db40040040040000139800173800139f0012404004008000013ac0016418008000012ce8008000012bb8008008000017b90017934004000017d80013d94004000017f380000100980000142480000143d ⟨-8813434406114160060, 8812903427256448380⟩ ⟨-10095395922541012440, 10094695714680730860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t7 := traceStep (rowOf 11) steps 12 10502225 33494 58 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000016250015b84004004004000011674004000011774004000016570014c540040000101d400400400400001505 ⟨-10095395922541012440, 10094695714680730860⟩ ⟨-10621229336714268300, 10620476353856436480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done12 : PLift (Completed (rowOf 11) steps 12 9657741 10535719) :=
  ⟨finishTrace ⟨-2012771255384575560, 2012711588826747060⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c12t0.down c12t1.down) (Trail.add c12t2.down c12t3.down)) (Trail.add (Trail.add c12t4.down c12t5.down) (Trail.add c12t6.down c12t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t0 := traceStep (rowOf 3) steps 13 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012752269528795060, 2012695292253383640⟩ ⟨-2678533908454907160, 2678447180293524780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t1 := traceStep (rowOf 3) steps 13 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678533908454907160, 2678447180293524780⟩ ⟨-3525166921746589560, 3525044711618666040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t2 := traceStep (rowOf 3) steps 13 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525166921746589560, 3525044711618666040⟩ ⟨-4563921028079254380, 4563741678524635740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t3 := traceStep (rowOf 3) steps 13 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563921028079254380, 4563741678524635740⟩ ⟨-5827316651131334520, 5827054559254762680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t4 := traceStep (rowOf 3) steps 13 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827316651131334520, 5827054559254762680⟩ ⟨-7319000781162704340, 7318612444456003740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t5 := traceStep (rowOf 3) steps 13 10305568 110629 96 0x80000107a8008000014db8008000010e68008000015668008000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7319000781162704340, 7318612444456003740⟩ ⟨-8813449732002475140, 8812928115286309140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t6 := traceStep (rowOf 3) steps 13 10416197 88338 96 0x40000150540040000168d0011354004004004004004004004000016ba0013600016c60013fc3fb4004004004000016eb0013770016f70010a54004004004004004000011db40040040040000139800173800139f0012408008000013ac0016418008000012ce8008000012bb8008008000017b90017938000017d80013d98000017f380000100980000142480000143d ⟨-8813449732002475140, 8812928115286309140⟩ ⟨-10131139584293173740, 10130460919793802420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t7 := traceStep (rowOf 3) steps 13 10504535 31184 56 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000013133120015b84004004004000011674004000011774004000016570014c540040000101d400400400 ⟨-10131139584293173740, 10130460919793802420⟩ ⟨-10621225342239212400, 10620467991932843100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done13 : PLift (Completed (rowOf 3) steps 13 9657741 10535719) :=
  ⟨finishTrace ⟨-2012752269528795060, 2012695292253383640⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c13t0.down c13t1.down) (Trail.add c13t2.down c13t3.down)) (Trail.add (Trail.add c13t4.down c13t5.down) (Trail.add c13t6.down c13t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t0 := traceStep (rowOf 6) steps 14 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012775420343616880, 2012717481750672060⟩ ⟨-2678562201437486700, 2678479148256833880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t1 := traceStep (rowOf 6) steps 14 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678562201437486700, 2678479148256833880⟩ ⟨-3525219647300683500, 3525098482810852080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t2 := traceStep (rowOf 6) steps 14 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525219647300683500, 3525098482810852080⟩ ⟨-4563974433923211720, 4563796595258112660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t3 := traceStep (rowOf 6) steps 14 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563974433923211720, 4563796595258112660⟩ ⟨-5827339203390717600, 5827072234110916320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t4 := traceStep (rowOf 6) steps 14 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827339203390717600, 5827072234110916320⟩ ⟨-7318987973366346480, 7318612470202741680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t5 := traceStep (rowOf 6) steps 14 10305568 105386 96 0x4000014db4004004004000010e64004004004000015668008000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7318987973366346480, 7318612470202741680⟩ ⟨-8738423315813331420, 8737891068201726060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t6 := traceStep (rowOf 6) steps 14 10410954 71656 96 0x4004004000013763750013770016f70010a54004004004004004000011db40040040040000139800139c39c00139f0012404004004004000013ac0016414004004004000012ce4004004004000012bb4004004004004004000013dd3dc0013ca3c94004000013ec3ec0013d94004000013fa3f940040000100940040000142440040000143d40040000107a400400400 ⟨-8738423315813331420, 8737891068201726060⟩ ⟨-9794897110455922500, 9794270428301943360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t7 := traceStep (rowOf 6) steps 14 10482610 53109 87 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000013133120012dc2dc40040040040000116740040000117740040000132c32b0014c540040000101d40040040040000150540040000168d00113540040040040040040040040000135d35d0013600013633630013fc3fb400 ⟨-9794897110455922500, 9794270428301943360⟩ ⟨-10621212919576298340, 10620461658063599160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done14 : PLift (Completed (rowOf 6) steps 14 9657741 10535719) :=
  ⟨finishTrace ⟨-2012775420343616880, 2012717481750672060⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c14t0.down c14t1.down) (Trail.add c14t2.down c14t3.down)) (Trail.add (Trail.add c14t4.down c14t5.down) (Trail.add c14t6.down c14t7.down)))⟩
end
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P19
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t0 := traceStep (rowOf 12) steps 15 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012776000951436280, 2012717831134309320⟩ ⟨-2678540024965886760, 2678456429156521440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t1 := traceStep (rowOf 12) steps 15 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678540024965886760, 2678456429156521440⟩ ⟨-3525229815458874600, 3525110146456639860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t2 := traceStep (rowOf 12) steps 15 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525229815458874600, 3525110146456639860⟩ ⟨-4563958419859877640, 4563783248392750200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t3 := traceStep (rowOf 12) steps 15 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563958419859877640, 4563783248392750200⟩ ⟨-5827320868091907240, 5827059237874925400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t4 := traceStep (rowOf 12) steps 15 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827320868091907240, 5827059237874925400⟩ ⟨-7319031175321251960, 7318648798721796900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t5 := traceStep (rowOf 12) steps 15 10305568 96743 96 0x4004000015664004004004000011574004008000015234004000010d34004000012cb40040040040080000148200159f4004000015bf80000113b8000014a300176b4004008000014984004008004004000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7319031175321251960, 7318648798721796900⟩ ⟨-8616096286848543360, 8615579163728317200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t6 := traceStep (rowOf 12) steps 15 10402311 74566 96 0x37c37b0010a54004004004004004000011db40040040040000139800139c39c00139f0012404004004004000013ac0016414004004004000012ce4004004004000012bb4004008004004000017b90017934004000013ec3ec0013d94004000013fa3f940040000100940040000142440040000143d40040000107a4004004004000014db4004004004000010e6400400 ⟨-8616096286848543360, 8615579163728317200⟩ ⟨-9708268245547567920, 9707627268588817680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t7 := traceStep (rowOf 12) steps 15 10476877 58841 96 0x100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000013133120012dc2dc40040040040000116740040000117740040000132c32b0014c540040000101d40040040040000150540040000134734600113540040040040040040040040000135d35d0013600013633630013fc3fb400400400400001376375001377001 ⟨-9708268245547567920, 9707627268588817680⟩ ⟨-10621229214793037820, 10620483117381235140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t8 := traceStep (rowOf 12) steps 15 10535718 1 1 0x1 ⟨-10621229214793037820, 10620483117381235140⟩ ⟨-10621245007691142300, 10620496852517710620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done15 : PLift (Completed (rowOf 12) steps 15 9657741 10535719) :=
  ⟨finishTrace ⟨-2012776000951436280, 2012717831134309320⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c15t0.down c15t1.down) (Trail.add c15t2.down c15t3.down)) (Trail.add (Trail.add c15t4.down c15t5.down) (Trail.add c15t6.down (Trail.add c15t7.down c15t8.down))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t0 := traceStep (rowOf 5) steps 16 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012760345837420900, 2012700281761674120⟩ ⟨-2678544087690311820, 2678463961342789200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t1 := traceStep (rowOf 5) steps 16 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678544087690311820, 2678463961342789200⟩ ⟨-3525184413698608500, 3525062124468165960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t2 := traceStep (rowOf 5) steps 16 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525184413698608500, 3525062124468165960⟩ ⟨-4563941085573935100, 4563760537454398140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t3 := traceStep (rowOf 5) steps 16 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563941085573935100, 4563760537454398140⟩ ⟨-5827303594323559320, 5827040267092074660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t4 := traceStep (rowOf 5) steps 16 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827303594323559320, 5827040267092074660⟩ ⟨-7318968674937311700, 7318588477684044120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t5 := traceStep (rowOf 5) steps 16 10305568 104361 96 0x4db4004004004000010e64004004004000015664004004004000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7318968674937311700, 7318588477684044120⟩ ⟨-8723841201196055340, 8723329848017487780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t6 := traceStep (rowOf 5) steps 16 10409929 69608 96 0x37637500137700137c37b0010a54004004004004004000011db40040040040000139800139c39c00139f0012404004004004000013ac0013213204004004004000012ce4004004004000012bb4004004004004004000013dd3dc0013ca3c94004000013ec3ec0013d94004000013fa3f940040000100940040000142440040000143d40040000107a400400400400001 ⟨-8723841201196055340, 8723329848017487780⟩ ⟨-9748409490019572540, 9747771583569364800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t7 := traceStep (rowOf 5) steps 16 10479537 56182 92 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000013133120012dc2dc40040040040000116740040000117740040000132c32b0014c540040000101d40040040040000150540040000134734600113540040040040040040040040000135d35d0013600013633630013fc3fb400400400400001 ⟨-9748409490019572540, 9747771583569364800⟩ ⟨-10621198537323657780, 10620434487599230980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done16 : PLift (Completed (rowOf 5) steps 16 9657741 10535719) :=
  ⟨finishTrace ⟨-2012760345837420900, 2012700281761674120⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c16t0.down c16t1.down) (Trail.add c16t2.down c16t3.down)) (Trail.add (Trail.add c16t4.down c16t5.down) (Trail.add c16t6.down c16t7.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t0 := traceStep (rowOf 10) steps 17 9657741 129661 87 0x8008000015958008000012b380080080080080080080080000162f8008008008008000015f78008008008008008008008008008008008008008008008008008008008008000015ad8008008008008008000013948008008000010bf8008008008008008008000015348008008000016d2400200100080040020010008004002001001 ⟨-2012773679311736880, 2012717168502442080⟩ ⟨-2678538893177948220, 2678455523470686960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t1 := traceStep (rowOf 10) steps 17 9787402 130923 80 0x80000168d80080080000178380000101880080080080080080080080080080000108c8008000012c780080080080080080000149280080080080080080000141b8008008008000017db8008008008008008000012098008008008008008008000013db800800001779800800800800800800800800800800 ⟨-2678538893177948220, 2678455523470686960⟩ ⟨-3525215914325379120, 3525093812524536840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t2 := traceStep (rowOf 10) steps 17 9918325 129952 85 0x80000109d80080080080000130780000119880080080080000125f80080080080000132e80080080080000148e8008008008008008008000014688000015de8008008008000011ca80080080000150f80000127a80080080000126280080080080080080080080080080000173680080080080080080080080080080000170a ⟨-3525215914325379120, 3525093812524536840⟩ ⟨-4563934971899876580, 4563755314275110520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t3 := traceStep (rowOf 10) steps 17 10048277 129475 92 0x8000017268008000017a28000017c48008000010268008008000010d38008008008000011198008008000010f980080000108e80000138d8008008008008000012c180080080000105d8008008008008008008008000012e980080000118c8000013478008000015848008008008008008008008000013b880080080080080080000128f80000155a800 ⟨-4563934971899876580, 4563755314275110520⟩ ⟨-5827275457283717220, 5827014434073803460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t4 := traceStep (rowOf 10) steps 17 10177752 127816 96 0x8008000012658008008008008008000015b40012b48008008008000011a88008000013e480000101180080080000142e8000010ab8008008000015c98008008008000014cf8000016720014fa80000124d80080080000140880080000158280000147e8008000016e40012f78008008008000017160013fa80080080080000156b8008008000016ee800001651800800 ⟨-5827275457283717220, 5827014434073803460⟩ ⟨-7318964108129946720, 7318575009648782460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t5 := traceStep (rowOf 10) steps 17 10305568 110629 96 0x80000107a8008000014db8008000010e68008000015668008000011578008000015238000010d38000012cb80080080000148200159f8000015bf80000113b8000014a300176b8008000014988008008000014d10011af8000016a58000016cb8000014f60016fe8000017248000011978008008000017918000015390017c98000017f48000012fb80080080000106d ⟨-7318964108129946720, 7318575009648782460⟩ ⟨-8813430711502522140, 8812903831910546760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t6 := traceStep (rowOf 10) steps 17 10416197 72077 96 0x13600016c60013fc3fb4004004004000016eb00137700137c37b0010a54004004004004004000011db40040040040000139800139c39c00139f0012404004004004000013ac0016414004004004000012ce4004004004000012bb4004004004004004000013dd3dc0013ca3c94004000013ec3ec0013d94004000013fa3f940040000100940040000142480000143d ⟨-8813430711502522140, 8812903831910546760⟩ ⟨-9881327686718595660, 9880668633193734600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t7 := traceStep (rowOf 10) steps 17 10488274 47445 74 0x100100100200400901202404808f11e23d0010fc40040000141240040000111d40040000112c4004000016250015b84004004004000011674004000011774004000016570014c540040000101d40040040040000150540040000168d0011354004004004004004004004000016ba ⟨-9881327686718595660, 9880668633193734600⟩ ⟨-10621233985177415040, 10620474497555316660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done17 : PLift (Completed (rowOf 10) steps 17 9657741 10535719) :=
  ⟨finishTrace ⟨-2012773679311736880, 2012717168502442080⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add c17t0.down c17t1.down) (Trail.add c17t2.down c17t3.down)) (Trail.add (Trail.add c17t4.down c17t5.down) (Trail.add c17t6.down c17t7.down)))⟩
end
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to conclude the uniform inequality for all units of the prime modulus 19. -/

namespace Astra.P19
open Goldbach.PrimePilot Astra.Law Astra.Meter Astra.Final

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem all_rows : ∀ c<18, Completed (rowOf (Q19.g.residue c)) steps c 9657741 10535719 := by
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
  · exact done16.down
  · exact done17.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bound : ∀ a : ℕ, a<19 → a.Coprime 19 → ∀ x : ℕ, 10^11<x → x≤10^12 →
    |Abel.psi 19 a x - (x:ℝ)/↑(Nat.totient 19)|≤4*Real.sqrt x := by
  letI : NeZero plan19.q := ⟨by decide⟩
  exact finish_prime (s:=plan19) (g:=Q19.g) (f:=Q19.fast) (ρ:=Q19.rho) (E:=204)
    (first:=9657741) (limit:=10535719) aligns (by decide) Q19.correct Q19.uniform
    Q19.budget Q19.table_ok (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) steps ready all_rows

end Astra.P19
end
