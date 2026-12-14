import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests13P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms7P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows7
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells7P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells7P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells7P3

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P7
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 6 1806336 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At2 : PLift (load2 2 20 = reload 6 1806336 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 6 1806336 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 6 1806336 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At6 : PLift (load2 6 20 = reload 6 1806336 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At8 : PLift (load2 8 20 = reload 6 1806336 raw2 8 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 6 1806336 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 6 1806336 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 6 1806336 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P7

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P7
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan7 Q7.g := by
  refine ⟨?_,rfl,Q7.valid,Q7.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 441 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 6 1806336 (shard 1806336 0 (series plan7 Q7.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=441) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 6 1806336 (shard 1806336 0 (series plan7 Q7.g 1)) ∧
    fee1 0 = size 6 1806336 (shard 1806336 0 (series plan7 Q7.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 1806336 0 (series plan7 Q7.g 1))) (m:=1806336) (h:=6) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 1806336 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 441 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 6 1806336 (shard 1806336 1 (series plan7 Q7.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=441) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 6 1806336 (shard 1806336 1 (series plan7 Q7.g 1)) ∧
    fee1 1 = size 6 1806336 (shard 1806336 1 (series plan7 Q7.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 1806336 1 (series plan7 Q7.g 1))) (m:=1806336) (h:=6) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 1806336 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 441 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 6 1806336 (shard 1806336 2 (series plan7 Q7.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=441) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 6 1806336 (shard 1806336 2 (series plan7 Q7.g 1)) ∧
    fee1 2 = size 6 1806336 (shard 1806336 2 (series plan7 Q7.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 1806336 2 (series plan7 Q7.g 1))) (m:=1806336) (h:=6) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 1806336 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 441 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 6 1806336 (shard 1806336 3 (series plan7 Q7.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=441) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 6 1806336 (shard 1806336 3 (series plan7 Q7.g 1)) ∧
    fee1 3 = size 6 1806336 (shard 1806336 3 (series plan7 Q7.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 1806336 3 (series plan7 Q7.g 1))) (m:=1806336) (h:=6) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 1806336 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 441 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 6 1806336 (shard 1806336 4 (series plan7 Q7.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=441) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 6 1806336 (shard 1806336 4 (series plan7 Q7.g 1)) ∧
    fee1 4 = size 6 1806336 (shard 1806336 4 (series plan7 Q7.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 1806336 4 (series plan7 Q7.g 1))) (m:=1806336) (h:=6) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 1806336 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 441 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 6 1806336 (shard 1806336 5 (series plan7 Q7.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=441) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 6 1806336 (shard 1806336 5 (series plan7 Q7.g 1)) ∧
    fee1 5 = size 6 1806336 (shard 1806336 5 (series plan7 Q7.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 1806336 5 (series plan7 Q7.g 1))) (m:=1806336) (h:=6) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 1806336 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 441 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 6 1806336 (shard 1806336 6 (series plan7 Q7.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=441) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 6 1806336 (shard 1806336 6 (series plan7 Q7.g 1)) ∧
    fee1 6 = size 6 1806336 (shard 1806336 6 (series plan7 Q7.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 1806336 6 (series plan7 Q7.g 1))) (m:=1806336) (h:=6) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 1806336 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 441 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 6 1806336 (shard 1806336 7 (series plan7 Q7.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=441) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 6 1806336 (shard 1806336 7 (series plan7 Q7.g 1)) ∧
    fee1 7 = size 6 1806336 (shard 1806336 7 (series plan7 Q7.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 1806336 7 (series plan7 Q7.g 1))) (m:=1806336) (h:=6) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 1806336 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 441 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 6 1806336 (shard 1806336 8 (series plan7 Q7.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=441) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 6 1806336 (shard 1806336 8 (series plan7 Q7.g 1)) ∧
    fee1 8 = size 6 1806336 (shard 1806336 8 (series plan7 Q7.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 1806336 8 (series plan7 Q7.g 1))) (m:=1806336) (h:=6) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 1806336 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 441 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 6 1806336 (shard 1806336 9 (series plan7 Q7.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=441) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 6 1806336 (shard 1806336 9 (series plan7 Q7.g 1)) ∧
    fee1 9 = size 6 1806336 (shard 1806336 9 (series plan7 Q7.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 1806336 9 (series plan7 Q7.g 1))) (m:=1806336) (h:=6) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 1806336 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2
  exact ⟨saved9.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 6 1806336 12 (series plan7 Q7.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=1806336) (i:=10) (by decide)
    exact ⟨(past 10 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=1806336) (i:=11) (by decide)
    exact ⟨(past 11 (by decide)).trans h.1,h.2⟩
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P7
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 6 1806336 7 (series plan7 Q7.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan7 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
  · intro i lt
    interval_cases i
    · exact price0.down
    · exact price1.down
    · exact price2.down
    · exact price3.down
    · exact price4.down
    · exact price5.down
    · exact price6.down
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P7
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
end Astra.P7
namespace Astra.P7
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 6 1806336 12 18670980 21085418 10 (series plan7 Q7.g 1) (series plan7 Q7.g 1) raw2 := by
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 6 1806336 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At4 : PLift (load2 4 20 = reload 6 1806336 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At7 : PLift (load2 7 20 = reload 6 1806336 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At9 : PLift (load2 9 20 = reload 6 1806336 raw2 9 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<10, load2 i 20 = reload 6 1806336 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact joined2At2.down
  · exact joined2At3.down
  · exact branchStamp2At4.down
  · exact joined2At5.down
  · exact joined2At6.down
  · exact branchStamp2At7.down
  · exact joined2At8.down
  · exact branchStamp2At9.down
theorem available2 : Inventory 6 1806336 10 (series plan7 Q7.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 6 1806336 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P7
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 6 1806336 7 (series plan7 Q7.g 2) book2 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=0) (by decide) bill2C0.property ok2.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=1) (by decide) bill2C1.property ok2.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=2) (by decide) bill2C2.property ok2.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=3) (by decide) bill2C3.property ok2.down.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=4) (by decide) bill2C4.property ok2.down.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=5) (by decide) bill2C5.property ok2.down.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=6) (by decide) bill2C6.property ok2.down.2.2.2.2.2.2
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P7.Half3B1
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
end Astra.P7.Half3B1
namespace Astra.P7.Half3B0
noncomputable def ok0 : PLift (z3R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok1 : PLift (z3R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (z3R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (z3R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok4 : PLift (z3R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok5 : PLift (z3R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok6 : PLift (stored6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok7 : PLift (stored7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok8 : PLift (stored8.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok9 : PLift (stored9.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P7.Half3B0
namespace Astra.P7
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 6 1806336 10 14727075 17141514 6
    (partField 1806336 6 false (series plan7 Q7.g 1)) (series plan7 Q7.g 2) Half3B0.raw := by
  have l : Inventory 6 1806336 10 (series plan7 Q7.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 6 1806336 10 (series plan7 Q7.g 2) load2 fee2 := inventoryShort available2 (by decide)
  refine flexible (same:=false) (by decide) (by decide) (by unfold Room; decide) (by decide)
    (by decide) (by decide) (by intro e; cases e) (parts (by decide) l 6 false) r ?_ ?_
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
        (fun j hj => (cost_part (cut:=6) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 6 initialValues)) (ys:=book2) (h:=6) (s:=6) Half3B0.stored6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg7) Half3B0.stored7.property Half3B0.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg8) Half3B0.stored8.property Half3B0.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 6 1806336 10 14727075 17141514 0
    (partField 1806336 6 true (series plan7 Q7.g 1)) (series plan7 Q7.g 2) Half3B1.raw := by
  have l : Inventory 6 1806336 10 (series plan7 Q7.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 6 1806336 10 (series plan7 Q7.g 2) load2 fee2 := inventoryShort available2 (by decide)
  refine flexible (same:=false) (by decide) (by decide) (by unfold Room; decide) (by decide)
    (by decide) (by decide) (by intro e; cases e) (parts (by decide) l 6 true) r ?_ ?_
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
        (fun j hj => (cost_part (cut:=6) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 6 initialValues)) (ys:=book2) (h:=6) (s:=6) Half3B1.stored6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg7) Half3B1.stored7.property Half3B1.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg8) Half3B1.stored8.property Half3B1.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 6 1806336 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 6 1806336 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 6 1806336 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At4 : PLift (load3 4 20 = reload 6 1806336 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<6, load3 i 20 = reload 6 1806336 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact branchStamp3At3.down
  · exact branchStamp3At4.down
  · exact joined3At5.down
theorem available3 : Inventory 6 1806336 6 (series plan7 Q7.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 6 1806336 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P7
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 6 1806336 2 (series plan7 Q7.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P7
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P7
namespace Astra.P7
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 6 1806336 6 6839265 9253706 0 (series plan7 Q7.g 2) (series plan7 Q7.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=6) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=6) (s:=1) z5R1.property)
    · exact Or.inl (accepted (r:=route5R2) z5R2.property pass5R2.down)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P7
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P7
namespace Astra.P7
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 6 1806336 3 2895360 5309802 0 (series plan7 Q7.g 3) (series plan7 Q7.g 3) raw6 := by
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
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P7
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P7
namespace Astra.P7
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 6 1806336 8 10783170 13197610 1 (series plan7 Q7.g 2) (series plan7 Q7.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=6) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=6) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=6) (s:=3) z4R3.property)
    · exact Or.inl (accepted (r:=route4R4) z4R4.property pass4R4.down)
    · exact Or.inl (accepted (r:=route4R5) z4R5.property pass4R5.down)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)

theorem available4 : Inventory 6 1806336 1 (series plan7 Q7.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P7
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P7
namespace Astra.P7
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 6 1806336 1 0 1365898 0 (series plan7 Q7.g 3) (series plan7 Q7.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P7
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<10, heads 6 1806336 20 1806336 (load1 i 20)=initialValues i := by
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response1 : Responds 6 3943904 26558789 28973226 (series plan7 Q7.g 1) (steps 1) := by
  refine initialRows (n:=10) (m:=1806336) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan7 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 4*(3943904+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 6 7887808 26558788 28973226 (series plan7 Q7.g 2) (steps 2) := by
  have bits : ∀ s : Fin 12, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=26558788) (e:=28973226) (b:=7887808) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 6 11831712 26558787 28973226 (series plan7 Q7.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 10, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 10, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 6 (partField 1806336 6 false (series plan7 Q7.g 1)) (series plan7 Q7.g 2)) (a:=26558787) (e:=28973226) (b:=11831712) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 6 (partField 1806336 6 true (series plan7 Q7.g 1)) (series plan7 Q7.g 2)) (a:=26558787) (e:=28973226) (b:=11831712) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 1806336 6 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=26558787) (e:=28973226) (b:=11831712) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=26558787) (e:=28973226) (b:=11831712) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 6 15775616 26558786 28973226 (series plan7 Q7.g 4) (steps 4) := by
  have bits : ∀ s : Fin 8, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=26558786) (e:=28973226) (b:=15775616) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 6 19719520 26558785 28973226 (series plan7 Q7.g 5) (steps 5) := by
  have bits : ∀ s : Fin 6, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=26558785) (e:=28973226) (b:=19719520) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 6 23663424 26558784 28973226 (series plan7 Q7.g 6) (steps 6) := by
  have bits : ∀ s : Fin 3, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=26558784) (e:=28973226) (b:=23663424) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 6 27607328 26558783 28973226 (series plan7 Q7.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=26558783) (e:=28973226) (b:=27607328) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 6 (k*3943904) (26558790-k) 28973226 (series plan7 Q7.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P7
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨6,4,206,Q7.budget a,boundary⟩
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P7
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 26558790 130203 83 0x80000139e8008008008008008008008008008008008008008008008008008000013d980080080080080080080080080000140e8008008008008008008008008008008008008008008008008008008000010508008008008008008008008008008000010c1800800800800400200100080040020010008004002001001 ⟨-16605257262062960400, 16605084831441631980⟩ ⟨-18459821413079123280, 18459634619301020040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 26688993 130665 65 0x800800800800800001668800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-18459821413079123280, 18459634619301020040⟩ ⟨-20487311675856619860, 20487090225386547000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 26819658 129489 67 0x80080080080080080080080080080080080080080080080080080080080080080000135c80080080080080080080000176e800800800800800800800800800800800800800800800800800800800800800800001704800800800800800800800800800800 ⟨-20487311675856619860, 20487090225386547000⟩ ⟨-22688191869257278560, 22687930000974122220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 26949147 130149 69 0x80080080080000119d80080080080080080080080080080080080080080080080080080080000179a80080080080080080080080080080080080080080080080080080080000169c80080080080080080000148e800800800800800800800800800800800800800 ⟨-22688191869257278560, 22687930000974122220⟩ ⟨-25092899639761428300, 25092602515207717140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 27079296 130315 70 0x8008008008008008008008008008008008008008000015828008008008008000013a580080080080080080080080080080080080080080080080080000109480080080080080080080080080080080080080080080080080080000134c800800800800800800800800 ⟨-25092899639761428300, 25092602515207717140⟩ ⟨-27690927045787416180, 27690580791158531400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 27209611 130133 70 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080000115f8008008008008000014058008008008008008008008008008000012a9800800800800800001444800800800800800800800800800800800800800 ⟨-27690927045787416180, 27690580791158531400⟩ ⟨-30486552939947922300, 30486175030971874200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t6 := traceStep (rowOf 1) steps 0 27339744 130580 71 0x8008008008008008008008008008008008000016ed8008008008008008008008000013ed8008008008000010d180080080080080080080080080000128f8008008008008008008008008008008008008008008008008008008008008008008008008008008008000017d5 ⟨-30486552939947922300, 30486175030971874200⟩ ⟨-33542236287872497080, 33541785642199541700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t7 := traceStep (rowOf 1) steps 0 27470324 130172 73 0x8008000014648008008008008008008008008008008000016868008008008008008008008008008008000010c2800800800800800800800800800800800800001686800800800800800800800800800800800800800800800800800800800800001221800800800800001023800 ⟨-33542236287872497080, 33541785642199541700⟩ ⟨-36808342936105103160, 36807811562346763680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t8 := traceStep (rowOf 1) steps 0 27600496 130572 71 0x80080080080080080080080080080080080080080080080080080080080080080000163b80080080080080080080080080080080080080080080080080000150c8008008000012b98008008008008008008000011b1800800800800800800800800800800800001656800 ⟨-36808342936105103160, 36807811562346763680⟩ ⟨-40314324171785189400, 40313725736483792880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t9 := traceStep (rowOf 1) steps 0 27731068 130323 73 0x80080080080080080080080080080080080080080000119480080080080080080080080080000110380080080080080080080080080080080080080080080080080080080080080080000140380080080080080080000124080080080000150580080080080080080000172e800 ⟨-40314324171785189400, 40313725736483792880⟩ ⟨-44103268489469702100, 44102561105493825060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t10 := traceStep (rowOf 1) steps 0 27861391 129987 76 0x8008008008000017ab8008008008008008008000012ff80080080080080000115c80080080080080080080080000126c8008008008008008008008000012458008008008008008008008008008008000015088008008008008008008008000016ac80080080080080000178a8008000017c5 ⟨-44103268489469702100, 44102561105493825060⟩ ⟨-48156822646334036040, 48156043882713239340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t11 := traceStep (rowOf 1) steps 0 27991378 130161 79 0x80000152680080080080000105d8008008008008008008000012f68008000010278008008008008008008008008008008008000013808008000012f08008008008008008008008008008008008000010e880080080080080080080080080080000110f800800800800800001361800800800800800800 ⟨-48156822646334036040, 48156043882713239340⟩ ⟨-52494858703308163380, 52493927537175673080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t12 := traceStep (rowOf 1) steps 0 28121539 130962 78 0x8008008008000012328008008008008008008008000011808008008008000013d78008008008008008008008000017eb80080080080080080080080080080080080000133b8008008008000011ba8008000013b1800800800800001056800800800800800800800800800001719800800800800800 ⟨-52494858703308163380, 52493927537175673080⟩ ⟨-57111781791047057340, 57110753491246761600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t13 := traceStep (rowOf 1) steps 0 28252501 129459 77 0x136a8008008008008000013e280080080080080000123480080080080080080080080080000152c8008008008008000012988008008008008008008008008008008008008008008008008000017b18000017718008008008008008008008008008008000010918008008008008008000010b3 ⟨-57111781791047057340, 57110753491246761600⟩ ⟨-61993538541964246560, 61992311395417183200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t14 := traceStep (rowOf 1) steps 0 28381960 130252 84 0x8000014c28000010668008008008008008008008000016a48008008008008008008008008000015418000012a38008008000010498008008008008000010af8008008008008000015a680000113c8008008008008000011a68008008008008000016608008008008008008008008000012d080080080080080000165f800 ⟨-61993538541964246560, 61992311395417183200⟩ ⟨-67188854973814120680, 67187489535368201580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t15 := traceStep (rowOf 1) steps 0 28512212 130794 82 0x80080000155280080080080080000115d80080080080080080080000167a8008008008008000012d98008008008008008008000017b18008008008008000014248008008008000010448008008000011b18008008008008008008008008000014688000015768008008008000015ce800800800800001166800800 ⟨-67188854973814120680, 67187489535368201580⟩ ⟨-72643636426761108240, 72642057935118644700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t16 := traceStep (rowOf 1) steps 0 28643006 131042 91 0x13db4004008000011f680000123140040040040080080080080000121c8000015358008008008008008008000013b780080080080080080000118480080080080080080080080080000153f8008000012d58008008008008000015958008000010978008008008000013dd80080080080080000161b8008000011648008008008000011a9800800 ⟨-72643636426761108240, 72642057935118644700⟩ ⟨-78403586372727833280, 78401789671840320000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t17 := traceStep (rowOf 1) steps 0 28774048 110606 96 0x13cf8008008008000012058008000013548008004004008004004004004008004004008008008000012828004004000011494004000012a38008000011e980080080080080080080080000130640040040040000118b4004000013298008000013c840040040040040040080040040040040040040040040000111c4004004004004004008004004008000011e4800 ⟨-78403586372727833280, 78401789671840320000⟩ ⟨-83449511417617130940, 83447454098082799620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t18 := traceStep (rowOf 1) steps 0 28884654 88554 96 0x1102204508a1132274004000010b940040040040040040000113240040040040080040040000111340040040040080000113a8008008000010e88004004000013bb4004008008008008008004004000011dd40040040040040020020000120840040040040040040000117240040040040000131e400400400400400400400400001453400400400400400400800800 ⟨-83449511417617130940, 83447454098082799620⟩ ⟨-87622391288939703000, 87620098336043128800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t19 := traceStep (rowOf 1) steps 0 28973208 18 6 0x1001001002004009 ⟨-87622391288939703000, 87620098336043128800⟩ ⟨-87623241885997778940, 87620966879271678720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 26558790 28973226) :=
  ⟨finishTrace ⟨-16605257262062960400, 16605084831441631980⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add c0t0.down c0t1.down) (Trail.add c0t2.down (Trail.add c0t3.down c0t4.down))) (Trail.add (Trail.add c0t5.down c0t6.down) (Trail.add c0t7.down (Trail.add c0t8.down c0t9.down)))) (Trail.add (Trail.add (Trail.add c0t10.down c0t11.down) (Trail.add c0t12.down (Trail.add c0t13.down c0t14.down))) (Trail.add (Trail.add c0t15.down c0t16.down) (Trail.add c0t17.down (Trail.add c0t18.down c0t19.down)))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 3) steps 1 26558790 130203 83 0x80000139e8008008008008008008008008008008008008008008008008008000013d980080080080080080080080080000140e8008008008008008008008008008008008008008008008008008008000010508008008008008008008008008008000010c1800800800800400200100080040020010008004002001001 ⟨-16605320325229783140, 16605146667596459700⟩ ⟨-18459838293124856880, 18459643843356698220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 3) steps 1 26688993 130665 65 0x800800800800800001668800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-18459838293124856880, 18459643843356698220⟩ ⟨-20487302538641185800, 20487088049480301900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 3) steps 1 26819658 129489 67 0x80080080080080080080080080080080080080080080080080080080080080080000135c80080080080080080080000176e800800800800800800800800800800800800800800800800800800800800800800001704800800800800800800800800800800 ⟨-20487302538641185800, 20487088049480301900⟩ ⟨-22688088775377292680, 22687828706751708360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 3) steps 1 26949147 130149 69 0x80080080080000119d80080080080080080080080080080080080080080080080080080080000179a80080080080080080080080080080080080080080080080080080080000169c80080080080080080000148e800800800800800800800800800800800800800 ⟨-22688088775377292680, 22687828706751708360⟩ ⟨-25092796028622013440, 25092498033997123380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 3) steps 1 27079296 130315 70 0x8008008008008008008008008008008008008008000015828008008008008000013a580080080080080080080080080080080080080080080080080000109480080080080080080080080080080080080080080080080080080000134c800800800800800800800800 ⟨-25092796028622013440, 25092498033997123380⟩ ⟨-27690873343202656860, 27690542962109973540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 3) steps 1 27209611 130133 70 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080000115f8008008008008000014058008008008008008008008008008000012a9800800800800800001444800800800800800800800800800800800800800 ⟨-27690873343202656860, 27690542962109973540⟩ ⟨-30486616835435783820, 30486225262048650780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t6 := traceStep (rowOf 3) steps 1 27339744 130580 71 0x8008008008008008008008008008008008000016ed8008008008008008008008000013ed8008008008000010d180080080080080080080080080000128f8008008008008008008008008008008008008008008008008008008008008008008008008008008008000017d5 ⟨-30486616835435783820, 30486225262048650780⟩ ⟨-33542283355028428260, 33541817202917829540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t7 := traceStep (rowOf 3) steps 1 27470324 130172 73 0x8008000014648008008008008008008008008008008000016868008008008008008008008008008008000010c2800800800800800800800800800800800800001686800800800800800800800800800800800800800800800800800800800800001221800800800800001023800 ⟨-33542283355028428260, 33541817202917829540⟩ ⟨-36808335336393760020, 36807825083619429840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t8 := traceStep (rowOf 3) steps 1 27600496 130572 71 0x80080080080080080080080080080080080080080080080080080080080080080000163b80080080080080080080080080080080080080080080080080000150c8008008000012b98008008008008008008000011b1800800800800800800800800800800800001656800 ⟨-36808335336393760020, 36807825083619429840⟩ ⟨-40314202884217501260, 40313621931169943160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t9 := traceStep (rowOf 3) steps 1 27731068 130323 73 0x80080080080080080080080080080080080080080000119480080080080080080080080080000110380080080080080080080080080080080080080080080080080080080080080080000140380080080080080080000124080080080000150580080080080080080000172e800 ⟨-40314202884217501260, 40313621931169943160⟩ ⟨-44103193690476138540, 44102506936733246400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t10 := traceStep (rowOf 3) steps 1 27861391 129987 76 0x8008008008000017ab8008008008008008008000012ff80080080080080000115c80080080080080080080080000126c8008008008008008008008000012458008008008008008008008008008008000015088008008008008008008008000016ac80080080080080000178a8008000017c5 ⟨-44103193690476138540, 44102506936733246400⟩ ⟨-48156816571126295760, 48156018209632590600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t11 := traceStep (rowOf 3) steps 1 27991378 130161 79 0x80000152680080080080000105d8008008008008008008000012f68008000010278008008008008008008008008008008008000013808008000012f08008008008008008008008008008008008000010e880080080080080080080080080080000110f800800800800800001361800800800800800800 ⟨-48156816571126295760, 48156018209632590600⟩ ⟨-52494851718729584640, 52493959676730269880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t12 := traceStep (rowOf 3) steps 1 28121539 130962 78 0x8008008008000012328008008008008008008008000011808008008008000013d78008008008008008008008000017eb80080080080080080080080080080080080000133b8008008008000011ba8008000013b1800800800800001056800800800800800800800800800001719800800800800800 ⟨-52494851718729584640, 52493959676730269880⟩ ⟨-57111836685457044120, 57110791452840466320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t13 := traceStep (rowOf 3) steps 1 28252501 129459 77 0x136a8008008008008000013e280080080080080000123480080080080080080080080080000152c8008008008008000012988008008008008008008008008008008008008008008008008000017b18000017718008008008008008008008008008008000010918008008008008008000010b3 ⟨-57111836685457044120, 57110791452840466320⟩ ⟨-61993513489495021980, 61992293167350325080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t14 := traceStep (rowOf 3) steps 1 28381960 130252 84 0x8000014c28000010668008008008008008008008000016a48008008008008008008008008000015418000012a38008008000010498008008008008000010af8008008008008000015a680000113c8008008008008000011a68008008008008000016608008008008008008008008000012d080080080080080000165f800 ⟨-61993513489495021980, 61992293167350325080⟩ ⟨-67188890075265633780, 67187494459562694840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t15 := traceStep (rowOf 3) steps 1 28512212 130794 82 0x80080000155280080080080080000115d80080080080080080080000167a8008008008008000012d98008008008008008008000017b18008008008008000014248008008008000010448008008000011b18008008008008008008008008000014688000015768008008008000015ce800800800800001166800800 ⟨-67188890075265633780, 67187494459562694840⟩ ⟨-72643761537423643140, 72642189987068709420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t16 := traceStep (rowOf 3) steps 1 28643006 131042 88 0x13db8008000011f680000123180080080080080080000121c8000015358008008008008008008000013b780080080080080080000118480080080080080080080080080000153f8008000012d58008008008008000015958008000010978008008008000013dd80080080080080000161b8008000011648008008008000011a9800800 ⟨-72643761537423643140, 72642189987068709420⟩ ⟨-78403760606377052280, 78401931046042818060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t17 := traceStep (rowOf 3) steps 1 28774048 130945 94 0x131e8008008004004000014534004008004004008008000013cf8004004008008000012054004008000013548008008008008008008008008008008000012828008000011498000012a38008000011e980080080080080080080080000130680080000118b8000013298008000013c880080080080080080080080000111c8008008008008008000011e4800 ⟨-78403760606377052280, 78401931046042818060⟩ ⟨-84399811166440131600, 84397657399264960800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t18 := traceStep (rowOf 3) steps 1 28904993 68233 76 0x100100100200400901102204508a1132274004000010b940040040040040040000113240040040040040040040040000111340040040040040040000113a4004008008000010e88008000013bb8008008008004004008004004000011dd400400800800001208800800800001172800800 ⟨-84399811166440131600, 84397657399264960800⟩ ⟨-87623144643490284360, 87620868261623998140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 3) steps 1 26558790 28973226) :=
  ⟨finishTrace ⟨-16605320325229783140, 16605146667596459700⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add c1t0.down c1t1.down) (Trail.add c1t2.down c1t3.down)) (Trail.add (Trail.add c1t4.down c1t5.down) (Trail.add c1t6.down (Trail.add c1t7.down c1t8.down)))) (Trail.add (Trail.add (Trail.add c1t9.down c1t10.down) (Trail.add c1t11.down (Trail.add c1t12.down c1t13.down))) (Trail.add (Trail.add c1t14.down c1t15.down) (Trail.add c1t16.down (Trail.add c1t17.down c1t18.down)))))⟩
end
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P7
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 2) steps 2 26558790 130203 83 0x80000139e8008008008008008008008008008008008008008008008008008000013d980080080080080080080080080000140e8008008008008008008008008008008008008008008008008008008000010508008008008008008008008008008000010c1800800800800400200100080040020010008004002001001 ⟨-16605226659242125380, 16605051027208946820⟩ ⟨-18459759824435188140, 18459566036034117540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 2) steps 2 26688993 130665 65 0x800800800800800001668800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-18459759824435188140, 18459566036034117540⟩ ⟨-20487299460379152660, 20487075081201615600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 2) steps 2 26819658 129489 67 0x80080080080080080080080080080080080080080080080080080080080080080000135c80080080080080080080000176e800800800800800800800800800800800800800800800800800800800800800800001704800800800800800800800800800800 ⟨-20487299460379152660, 20487075081201615600⟩ ⟨-22688130834802839000, 22687865650154653620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 2) steps 2 26949147 130149 69 0x80080080080000119d80080080080080080080080080080080080080080080080080080080000179a80080080080080080080080080080080080080080080080080080080000169c80080080080080080000148e800800800800800800800800800800800800800 ⟨-22688130834802839000, 22687865650154653620⟩ ⟨-25092884480029056180, 25092593195635594440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 2) steps 2 27079296 130315 70 0x8008008008008008008008008008008008008008000015828008008008008000013a580080080080080080080080080080080080080080080080080000109480080080080080080080080080080080080080080080080080080000134c800800800800800800800800 ⟨-25092884480029056180, 25092593195635594440⟩ ⟨-27690930110537142960, 27690599923717480260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 2) steps 2 27209611 130133 70 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080000115f8008008008008000014058008008008008008008008008008000012a9800800800800800001444800800800800800800800800800800800800800 ⟨-27690930110537142960, 27690599923717480260⟩ ⟨-30486584906834825160, 30486191989999140780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t6 := traceStep (rowOf 2) steps 2 27339744 130580 71 0x8008008008008008008008008008008008000016ed8008008008008008008008000013ed8008008008000010d180080080080080080080080080000128f8008008008008008008008008008008008008008008008008008008008008008008008008008008008000017d5 ⟨-30486584906834825160, 30486191989999140780⟩ ⟨-33542254137547244040, 33541789877619446220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t7 := traceStep (rowOf 2) steps 2 27470324 130172 73 0x8008000014648008008008008008008008008008008000016868008008008008008008008008008008000010c2800800800800800800800800800800800800001686800800800800800800800800800800800800800800800800800800800800001221800800800800001023800 ⟨-33542254137547244040, 33541789877619446220⟩ ⟨-36808250265524544240, 36807741531353078160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t8 := traceStep (rowOf 2) steps 2 27600496 130572 71 0x80080080080080080080080080080080080080080080080080080080080080080000163b80080080080080080080080080080080080080080080080080000150c8008008000012b98008008008008008008000011b1800800800800800800800800800800800001656800 ⟨-36808250265524544240, 36807741531353078160⟩ ⟨-40314193496165568420, 40313594350464967980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t9 := traceStep (rowOf 2) steps 2 27731068 130323 73 0x80080080080080080080080080080080080080080000119480080080080080080080080080000110380080080080080080080080080080080080080080080080080080080080080080000140380080080080080080000124080080080000150580080080080080080000172e800 ⟨-40314193496165568420, 40313594350464967980⟩ ⟨-44103279447920008260, 44102583999781127520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t10 := traceStep (rowOf 2) steps 2 27861391 129987 76 0x8008008008000017ab8008008008008008008000012ff80080080080080000115c80080080080080080080080000126c8008008008008008008008000012458008008008008008008008008008008000015088008008008008008008008000016ac80080080080080000178a8008000017c5 ⟨-44103279447920008260, 44102583999781127520⟩ ⟨-48156856483166277840, 48156055300122998760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t11 := traceStep (rowOf 2) steps 2 27991378 130161 79 0x80000152680080080080000105d8008008008008008008000012f68008000010278008008008008008008008008008008008000013808008000012f08008008008008008008008008008008008000010e880080080080080080080080080080000110f800800800800800001361800800800800800800 ⟨-48156856483166277840, 48156055300122998760⟩ ⟨-52494865738325186400, 52493956357701706260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t12 := traceStep (rowOf 2) steps 2 28121539 130962 78 0x8008008008000012328008008008008008008008000011808008008008000013d78008008008008008008008000017eb80080080080080080080080080080080080000133b8008008008000011ba8008000013b1800800800800001056800800800800800800800800800001719800800800800800 ⟨-52494865738325186400, 52493956357701706260⟩ ⟨-57111895416999709440, 57110867900387114520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t13 := traceStep (rowOf 2) steps 2 28252501 129459 77 0x136a8008008008008000013e280080080080080000123480080080080080080080080080000152c8008008008008000012988008008008008008008008008008008008008008008008008000017b18000017718008008008008008008008008008008000010918008008008008008000010b3 ⟨-57111895416999709440, 57110867900387114520⟩ ⟨-61993676963860710180, 61992466631086775700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t14 := traceStep (rowOf 2) steps 2 28381960 130252 84 0x8000014c28000010668008008008008008008008000016a48008008008008008008008008000015418000012a38008008000010498008008008008000010af8008008008008000015a680000113c8008008008008000011a68008008008008000016608008008008008008008008000012d080080080080080000165f800 ⟨-61993676963860710180, 61992466631086775700⟩ ⟨-67188997633307613840, 67187595538994394660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t15 := traceStep (rowOf 2) steps 2 28512212 130794 82 0x80080000155280080080080080000115d80080080080080080080000167a8008008008008000012d98008008008008008008000017b18008008008008000014248008008008000010448008008000011b18008008008008008008008008000014688000015768008008008000015ce800800800800001166800800 ⟨-67188997633307613840, 67187595538994394660⟩ ⟨-72643742228217640200, 72642159369606297660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t16 := traceStep (rowOf 2) steps 2 28643006 131042 88 0x13db8008000011f680000123180080080080080080000121c8000015358008008008008008008000013b780080080080080080000118480080080080080080080080080000153f8008000012d58008008008008000015958008000010978008008008000013dd80080080080080000161b8008000011648008008008000011a9800800 ⟨-72643742228217640200, 72642159369606297660⟩ ⟨-78403747849718114040, 78401887520805826320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t17 := traceStep (rowOf 2) steps 2 28774048 121954 96 0x14538008008004004008000013cf8004004008004004000012054004004004000013544004004004004004004004004004004004004004004004008008008000012828008000011498000012a38008000011e980080080080080080080080000130680080000118b8000013298008000013c880080080080080080080080000111c8008008008008008000011e4800 ⟨-78403747849718114040, 78401887520805826320⟩ ⟨-83978655606633054960, 83976551689818768120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t18 := traceStep (rowOf 2) steps 2 28896002 77224 81 0x100100100200400901102204508a1132274004000010b940040040040040040000113240040040040040040040040000111340040040040080000113a8008008000010e88008000013bb4004008008008008008004004000011dd80080040040000120880080080000117280040040000131e800800800800 ⟨-83978655606633054960, 83976551689818768120⟩ ⟨-87623153745339279480, 87620910584231814300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 2) steps 2 26558790 28973226) :=
  ⟨finishTrace ⟨-16605226659242125380, 16605051027208946820⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add c2t0.down c2t1.down) (Trail.add c2t2.down c2t3.down)) (Trail.add (Trail.add c2t4.down c2t5.down) (Trail.add c2t6.down (Trail.add c2t7.down c2t8.down)))) (Trail.add (Trail.add (Trail.add c2t9.down c2t10.down) (Trail.add c2t11.down (Trail.add c2t12.down c2t13.down))) (Trail.add (Trail.add c2t14.down c2t15.down) (Trail.add c2t16.down (Trail.add c2t17.down c2t18.down)))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 6) steps 3 26558790 130203 83 0x80000139e8008008008008008008008008008008008008008008008008008000013d980080080080080080080080080000140e8008008008008008008008008008008008008008008008008008008000010508008008008008008008008008008000010c1800800800800400200100080040020010008004002001001 ⟨-16605200327842073220, 16605028388020993200⟩ ⟨-18459753137618488500, 18459559181066821020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 6) steps 3 26688993 130665 65 0x800800800800800001668800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-18459753137618488500, 18459559181066821020⟩ ⟨-20487216387948205560, 20486976486637297980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 6) steps 3 26819658 129489 67 0x80080080080080080080080080080080080080080080080080080080080080080000135c80080080080080080080000176e800800800800800800800800800800800800800800800800800800800800800800001704800800800800800800800800800800 ⟨-20487216387948205560, 20486976486637297980⟩ ⟨-22688118714043153560, 22687859347199569320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 6) steps 3 26949147 130149 69 0x80080080080000119d80080080080080080080080080080080080080080080080080080080000179a80080080080080080080080080080080080080080080080080080080000169c80080080080080080000148e800800800800800800800800800800800800800 ⟨-22688118714043153560, 22687859347199569320⟩ ⟨-25092833202895179960, 25092528850573387560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 6) steps 3 27079296 130315 70 0x8008008008008008008008008008008008008008000015828008008008008000013a580080080080080080080080080080080080080080080080080000109480080080080080080080080080080080080080080080080080080000134c800800800800800800800800 ⟨-25092833202895179960, 25092528850573387560⟩ ⟨-27690882593525612580, 27690548018344079820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 6) steps 3 27209611 130133 70 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080000115f8008008008008000014058008008008008008008008008008000012a9800800800800800001444800800800800800800800800800800800800800 ⟨-27690882593525612580, 27690548018344079820⟩ ⟨-30486621353964038340, 30486223706246429520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t6 := traceStep (rowOf 6) steps 3 27339744 130580 71 0x8008008008008008008008008008008008000016ed8008008008008008008008000013ed8008008008000010d180080080080080080080080080000128f8008008008008008008008008008008008008008008008008008008008008008008008008008008008000017d5 ⟨-30486621353964038340, 30486223706246429520⟩ ⟨-33542289764107875660, 33541833211249940220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t7 := traceStep (rowOf 6) steps 3 27470324 130172 73 0x8008000014648008008008008008008008008008008000016868008008008008008008008008008008000010c2800800800800800800800800800800800800001686800800800800800800800800800800800800800800800800800800800800001221800800800800001023800 ⟨-33542289764107875660, 33541833211249940220⟩ ⟨-36808390027128520080, 36807865469570230140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t8 := traceStep (rowOf 6) steps 3 27600496 130572 71 0x80080080080080080080080080080080080080080080080080080080080080080000163b80080080080080080080080080080080080080080080080080000150c8008008000012b98008008008008008008000011b1800800800800800800800800800800800001656800 ⟨-36808390027128520080, 36807865469570230140⟩ ⟨-40314395435041111440, 40313788683804577200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t9 := traceStep (rowOf 6) steps 3 27731068 130323 73 0x80080080080080080080080080080080080080080000119480080080080080080080080080000110380080080080080080080080080080080080080080080080080080080080080080000140380080080080080080000124080080080000150580080080080080080000172e800 ⟨-40314395435041111440, 40313788683804577200⟩ ⟨-44103345629096272680, 44102667452782371300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t10 := traceStep (rowOf 6) steps 3 27861391 129987 76 0x8008008008000017ab8008008008008008008000012ff80080080080080000115c80080080080080080080080000126c8008008008008008008008000012458008008008008008008008008008008000015088008008008008008008008000016ac80080080080080000178a8008000017c5 ⟨-44103345629096272680, 44102667452782371300⟩ ⟨-48156814396686400860, 48156018880229394540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t11 := traceStep (rowOf 6) steps 3 27991378 130161 79 0x80000152680080080080000105d8008008008008008008000012f68008000010278008008008008008008008008008008008000013808008000012f08008008008008008008008008008008008000010e880080080080080080080080080080000110f800800800800800001361800800800800800800 ⟨-48156814396686400860, 48156018880229394540⟩ ⟨-52494887785707945900, 52493976987750561060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t12 := traceStep (rowOf 6) steps 3 28121539 130962 78 0x8008008008000012328008008008008008008008000011808008008008000013d78008008008008008008008000017eb80080080080080080080080080080080080000133b8008008008000011ba8008000013b1800800800800001056800800800800800800800800800001719800800800800800 ⟨-52494887785707945900, 52493976987750561060⟩ ⟨-57111746252781670380, 57110700130211453460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t13 := traceStep (rowOf 6) steps 3 28252501 129459 77 0x136a8008008008008000013e280080080080080000123480080080080080080080080080000152c8008008008008000012988008008008008008008008008008008008008008008008008000017b18000017718008008008008008008008008008008000010918008008008008008000010b3 ⟨-57111746252781670380, 57110700130211453460⟩ ⟨-61993523957848756980, 61992316223732983620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t14 := traceStep (rowOf 6) steps 3 28381960 130252 84 0x8000014c28000010668008008008008008008008000016a48008008008008008008008008000015418000012a38008008000010498008008008008000010af8008008008008000015a680000113c8008008008008000011a68008008008008000016608008008008008008008008000012d080080080080080000165f800 ⟨-61993523957848756980, 61992316223732983620⟩ ⟨-67188826792616014920, 67187449594599838980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t15 := traceStep (rowOf 6) steps 3 28512212 130794 82 0x80080000155280080080080080000115d80080080080080080080000167a8008008008008000012d98008008008008008008000017b18008008008008000014248008008008000010448008008000011b18008008008008008008008008000014688000015768008008008000015ce800800800800001166800800 ⟨-67188826792616014920, 67187449594599838980⟩ ⟨-72643716013870954680, 72642147627448907760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t16 := traceStep (rowOf 6) steps 3 28643006 131042 88 0x13db8008000011f680000123180080080080080080000121c8000015358008008008008008008000013b780080080080080080000118480080080080080080080080080000153f8008000012d58008008008008000015958008000010978008008008000013dd80080080080080000161b8008000011648008008008000011a9800800 ⟨-72643716013870954680, 72642147627448907760⟩ ⟨-78403835069322732900, 78402003563338858620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t17 := traceStep (rowOf 6) steps 3 28774048 85731 96 0x4004004004004004004004004004004004000012824004004004000011494004000012a34004004004000011e940040040040040040040040040040040040040040040040000130640040040040000118b4004000013294004004004000013c840040040040040040040040040040040040040040040040000111c4004008004004004004004004004004000011e4800 ⟨-78403835069322732900, 78402003563338858620⟩ ⟨-82297218019642377360, 82295220123865345800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t18 := traceStep (rowOf 6) steps 3 28859779 75256 96 0x4004004004004004004004004004004004000011dd40040040040040040000120840040040040040040000117240040040040000131e4004004004004004004004000014534004004004004004002002004002002002002000011e81e7200200200200200200200200200200200200200200200200001205400400400400001354400400400400400400400400400400 ⟨-82297218019642377360, 82295220123865345800⟩ ⟨-85811070193597819560, 85808910012525707700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t19 := traceStep (rowOf 6) steps 3 28935035 38191 58 0x100100100200400901102204508a1132274004000010b940040040040040040000113240040040040040040040040000111340040040040040040000113a4004004004004004000010e84004004004000013bb400400 ⟨-85811070193597819560, 85808910012525707700⟩ ⟨-87623229159026496600, 87620970434067297780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 6) steps 3 26558790 28973226) :=
  ⟨finishTrace ⟨-16605200327842073220, 16605028388020993200⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add c3t0.down c3t1.down) (Trail.add c3t2.down (Trail.add c3t3.down c3t4.down))) (Trail.add (Trail.add c3t5.down c3t6.down) (Trail.add c3t7.down (Trail.add c3t8.down c3t9.down)))) (Trail.add (Trail.add (Trail.add c3t10.down c3t11.down) (Trail.add c3t12.down (Trail.add c3t13.down c3t14.down))) (Trail.add (Trail.add c3t15.down c3t16.down) (Trail.add c3t17.down (Trail.add c3t18.down c3t19.down)))))⟩
end
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P7
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 4) steps 4 26558790 130203 83 0x80000139e8008008008008008008008008008008008008008008008008008000013d980080080080080080080080080000140e8008008008008008008008008008008008008008008008008008008000010508008008008008008008008008008000010c1800800800800400200100080040020010008004002001001 ⟨-16605238628077301580, 16605067446776728500⟩ ⟨-18459822400806299520, 18459629094367597080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 4) steps 4 26688993 130665 65 0x800800800800800001668800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-18459822400806299520, 18459629094367597080⟩ ⟨-20487284309561607720, 20487048204311343900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 4) steps 4 26819658 129489 67 0x80080080080080080080080080080080080080080080080080080080080080080000135c80080080080080080080000176e800800800800800800800800800800800800800800800800800800800800800800001704800800800800800800800800800800 ⟨-20487284309561607720, 20487048204311343900⟩ ⟨-22688087305611559020, 22687823071729738440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 4) steps 4 26949147 130149 69 0x80080080080000119d80080080080080080080080080080080080080080080080080080080000179a80080080080080080080080080080080080080080080080080080080000169c80080080080080080000148e800800800800800800800800800800800800800 ⟨-22688087305611559020, 22687823071729738440⟩ ⟨-25092885684010420080, 25092581377169872860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 4) steps 4 27079296 130315 70 0x8008008008008008008008008008008008008008000015828008008008008000013a580080080080080080080080080080080080080080080080080000109480080080080080080080080080080080080080080080080080080000134c800800800800800800800800 ⟨-25092885684010420080, 25092581377169872860⟩ ⟨-27690907317182064480, 27690562536772326240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 4) steps 4 27209611 130133 70 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080000115f8008008008008000014058008008008008008008008008008000012a9800800800800800001444800800800800800800800800800800800800800 ⟨-27690907317182064480, 27690562536772326240⟩ ⟨-30486560286786354240, 30486157931176857840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t6 := traceStep (rowOf 4) steps 4 27339744 130580 71 0x8008008008008008008008008008008008000016ed8008008008008008008008000013ed8008008008000010d180080080080080080080080080000128f8008008008008008008008008008008008008008008008008008008008008008008008008008008008000017d5 ⟨-30486560286786354240, 30486157931176857840⟩ ⟨-33542282014436300700, 33541826753814161580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t7 := traceStep (rowOf 4) steps 4 27470324 130172 73 0x8008000014648008008008008008008008008008008000016868008008008008008008008008008008000010c2800800800800800800800800800800800800001686800800800800800800800800800800800800800800800800800800800800001221800800800800001023800 ⟨-33542282014436300700, 33541826753814161580⟩ ⟨-36808389648234861300, 36807870341924758440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t8 := traceStep (rowOf 4) steps 4 27600496 130572 71 0x80080080080080080080080080080080080080080080080080080080080080080000163b80080080080080080080080080080080080080080080080080000150c8008008000012b98008008008008008008000011b1800800800800800800800800800800800001656800 ⟨-36808389648234861300, 36807870341924758440⟩ ⟨-40314304015680198000, 40313708096175215520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t9 := traceStep (rowOf 4) steps 4 27731068 130323 73 0x80080080080080080080080080080080080080080000119480080080080080080080080080000110380080080080080080080080080080080080080080080080080080080080080080000140380080080080080080000124080080080000150580080080080080080000172e800 ⟨-40314304015680198000, 40313708096175215520⟩ ⟨-44103260307712723740, 44102581089932313480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t10 := traceStep (rowOf 4) steps 4 27861391 129987 76 0x8008008008000017ab8008008008008008008000012ff80080080080080000115c80080080080080080080080000126c8008008008008008008008000012458008008008008008008008008008008000015088008008008008008008008000016ac80080080080080000178a8008000017c5 ⟨-44103260307712723740, 44102581089932313480⟩ ⟨-48156955430781072540, 48156181028802291060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t11 := traceStep (rowOf 4) steps 4 27991378 130161 79 0x80000152680080080080000105d8008008008008008008000012f68008000010278008008008008008008008008008008008000013808008000012f08008008008008008008008008008008008000010e880080080080080080080080080080000110f800800800800800001361800800800800800800 ⟨-48156955430781072540, 48156181028802291060⟩ ⟨-52494875970868208640, 52493973546956508840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t12 := traceStep (rowOf 4) steps 4 28121539 130962 78 0x8008008008000012328008008008008008008008000011808008008008000013d78008008008008008008008000017eb80080080080080080080080080080080080000133b8008008008000011ba8008000013b1800800800800001056800800800800800800800800800001719800800800800800 ⟨-52494875970868208640, 52493973546956508840⟩ ⟨-57111898460958017460, 57110842098026510220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t13 := traceStep (rowOf 4) steps 4 28252501 129459 77 0x136a8008008008008000013e280080080080080000123480080080080080080080080080000152c8008008008008000012988008008008008008008008008008008008008008008008008000017b18000017718008008008008008008008008008008000010918008008008008008000010b3 ⟨-57111898460958017460, 57110842098026510220⟩ ⟨-61993609713252111300, 61992411908843430000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t14 := traceStep (rowOf 4) steps 4 28381960 130252 84 0x8000014c28000010668008008008008008008008000016a48008008008008008008008008000015418000012a38008008000010498008008008008000010af8008008008008000015a680000113c8008008008008000011a68008008008008000016608008008008008008008008000012d080080080080080000165f800 ⟨-61993609713252111300, 61992411908843430000⟩ ⟨-67188811963165084500, 67187431879101653700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t15 := traceStep (rowOf 4) steps 4 28512212 130794 82 0x80080000155280080080080080000115d80080080080080080080000167a8008008008008000012d98008008008008008008000017b18008008008008000014248008008008000010448008008000011b18008008008008008008008008000014688000015768008008008000015ce800800800800001166800800 ⟨-67188811963165084500, 67187431879101653700⟩ ⟨-72643495832929843080, 72641894881163393520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t16 := traceStep (rowOf 4) steps 4 28643006 131042 88 0x13db8008000011f680000123180080080080080080000121c8000015358008008008008008008000013b780080080080080080000118480080080080080080080080080000153f8008000012d58008008008008000015958008000010978008008008000013dd80080080080080000161b8008000011648008008008000011a9800800 ⟨-72643495832929843080, 72641894881163393520⟩ ⟨-78403692534767558280, 78401834514075276540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t17 := traceStep (rowOf 4) steps 4 28774048 118798 96 0x8008004004008000013cf4004004004004004004004000012054004004004000013548004004004004004004004004004004004004004004004004004004008000012828008000011498000012a38008000011e980080080080080080080080000130680080000118b8000013298008000013c880080080080080080080080000111c8008008008008008000011e4800 ⟨-78403692534767558280, 78401834514075276540⟩ ⟨-83830844243791317120, 83828795049727402500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t18 := traceStep (rowOf 4) steps 4 28892846 80380 87 0x100100100200400901102204508a1132274004000010b940040040040040040000113240040040040040040040040000111380080080000113a4004004004008000010e84004008000013bb8004004004004004004004004004004004004000011dd80080080000120880080080000117280080000131e800800800800001453800 ⟨-83830844243791317120, 83828795049727402500⟩ ⟨-87623101896249966900, 87620832937415452500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 4) steps 4 26558790 28973226) :=
  ⟨finishTrace ⟨-16605238628077301580, 16605067446776728500⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add c4t0.down c4t1.down) (Trail.add c4t2.down c4t3.down)) (Trail.add (Trail.add c4t4.down c4t5.down) (Trail.add c4t6.down (Trail.add c4t7.down c4t8.down)))) (Trail.add (Trail.add (Trail.add c4t9.down c4t10.down) (Trail.add c4t11.down (Trail.add c4t12.down c4t13.down))) (Trail.add (Trail.add c4t14.down c4t15.down) (Trail.add c4t16.down (Trail.add c4t17.down c4t18.down)))))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 5) steps 5 26558790 130203 83 0x80000139e8008008008008008008008008008008008008008008008008008000013d980080080080080080080080080000140e8008008008008008008008008008008008008008008008008008008000010508008008008008008008008008008000010c1800800800800400200100080040020010008004002001001 ⟨-16605229659707851680, 16605056437088752920⟩ ⟨-18459799283511463920, 18459606694483825080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 5) steps 5 26688993 130665 65 0x800800800800800001668800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-18459799283511463920, 18459606694483825080⟩ ⟨-20487326576100644820, 20487101825224570200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 5) steps 5 26819658 129489 67 0x80080080080080080080080080080080080080080080080080080080080080080000135c80080080080080080080000176e800800800800800800800800800800800800800800800800800800800800800800001704800800800800800800800800800800 ⟨-20487326576100644820, 20487101825224570200⟩ ⟨-22688192951550952560, 22687938915772214700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 5) steps 5 26949147 130149 69 0x80080080080000119d80080080080080080080080080080080080080080080080080080080000179a80080080080080080080080080080080080080080080080080080080000169c80080080080080080000148e800800800800800800800800800800800800800 ⟨-22688192951550952560, 22687938915772214700⟩ ⟨-25092865847099521380, 25092558958536695220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 5) steps 5 27079296 130315 70 0x8008008008008008008008008008008008008008000015828008008008008000013a580080080080080080080080080080080080080080080080080000109480080080080080080080080080080080080080080080080080080000134c800800800800800800800800 ⟨-25092865847099521380, 25092558958536695220⟩ ⟨-27690946652928011460, 27690601346825201400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t5 := traceStep (rowOf 5) steps 5 27209611 130133 70 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080000115f8008008008008000014058008008008008008008008008008000012a9800800800800800001444800800800800800800800800800800800800800 ⟨-27690946652928011460, 27690601346825201400⟩ ⟨-30486595343671847100, 30486195629104807200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t6 := traceStep (rowOf 5) steps 5 27339744 130580 71 0x8008008008008008008008008008008008000016ed8008008008008008008008000013ed8008008008000010d180080080080080080080080080000128f8008008008008008008008008008008008008008008008008008008008008008008008008008008008000017d5 ⟨-30486595343671847100, 30486195629104807200⟩ ⟨-33542272613129799960, 33541827955473916260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t7 := traceStep (rowOf 5) steps 5 27470324 130172 73 0x8008000014648008008008008008008008008008008000016868008008008008008008008008008008000010c2800800800800800800800800800800800800001686800800800800800800800800800800800800800800800800800800800800001221800800800800001023800 ⟨-33542272613129799960, 33541827955473916260⟩ ⟨-36808411100672212260, 36807883830550811580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t8 := traceStep (rowOf 5) steps 5 27600496 130572 71 0x80080080080080080080080080080080080080080080080080080080080080080000163b80080080080080080080080080080080080080080080080080000150c8008008000012b98008008008008008008000011b1800800800800800800800800800800800001656800 ⟨-36808411100672212260, 36807883830550811580⟩ ⟨-40314361568132809500, 40313767279222017420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t9 := traceStep (rowOf 5) steps 5 27731068 130323 73 0x80080080080080080080080080080080080080080000119480080080080080080080080080000110380080080080080080080080080080080080080080080080080080080080080080000140380080080080080080000124080080080000150580080080080080080000172e800 ⟨-40314361568132809500, 40313767279222017420⟩ ⟨-44103254352380167560, 44102574842032245840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t10 := traceStep (rowOf 5) steps 5 27861391 129987 76 0x8008008008000017ab8008008008008008008000012ff80080080080080000115c80080080080080080080080000126c8008008008008008008008000012458008008008008008008008008008008000015088008008008008008008008000016ac80080080080080000178a8008000017c5 ⟨-44103254352380167560, 44102574842032245840⟩ ⟨-48156799690496613900, 48156026228985757740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t11 := traceStep (rowOf 5) steps 5 27991378 130161 79 0x80000152680080080080000105d8008008008008008008000012f68008000010278008008008008008008008008008008008000013808008000012f08008008008008008008008008008008008000010e880080080080080080080080080080000110f800800800800800001361800800800800800800 ⟨-48156799690496613900, 48156026228985757740⟩ ⟨-52494852171119720880, 52493939920355014620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t12 := traceStep (rowOf 5) steps 5 28121539 130962 78 0x8008008008000012328008008008008008008008000011808008008008000013d78008008008008008008008000017eb80080080080080080080080080080080080000133b8008008008000011ba8008000013b1800800800800001056800800800800800800800800800001719800800800800800 ⟨-52494852171119720880, 52493939920355014620⟩ ⟨-57111762918105993720, 57110746508124428280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t13 := traceStep (rowOf 5) steps 5 28252501 129459 77 0x136a8008008008008000013e280080080080080000123480080080080080080080080080000152c8008008008008000012988008008008008008008008008008008008008008008008008000017b18000017718008008008008008008008008008008000010918008008008008008000010b3 ⟨-57111762918105993720, 57110746508124428280⟩ ⟨-61993488235167389460, 61992286651962159780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t14 := traceStep (rowOf 5) steps 5 28381960 130252 84 0x8000014c28000010668008008008008008008008000016a48008008008008008008008008000015418000012a38008008000010498008008008008000010af8008008008008000015a680000113c8008008008008000011a68008008008008000016608008008008008008008008000012d080080080080080000165f800 ⟨-61993488235167389460, 61992286651962159780⟩ ⟨-67188848184335560200, 67187448952098114780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t15 := traceStep (rowOf 5) steps 5 28512212 130794 82 0x80080000155280080080080080000115d80080080080080080080000167a8008008008008000012d98008008008008008008000017b18008008008008000014248008008008000010448008008000011b18008008008008008008008008000014688000015768008008008000015ce800800800800001166800800 ⟨-67188848184335560200, 67187448952098114780⟩ ⟨-72643560568588848720, 72641963755086851580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t16 := traceStep (rowOf 5) steps 5 28643006 131042 88 0x13db8008000011f680000123180080080080080080000121c8000015358008008008008008008000013b780080080080080080000118480080080080080080080080080000153f8008000012d58008008008008000015958008000010978008008008000013dd80080080080080000161b8008000011648008008008000011a9800800 ⟨-72643560568588848720, 72641963755086851580⟩ ⟨-78403725761039177520, 78401904551516653800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t17 := traceStep (rowOf 5) steps 5 28774048 130945 92 0x131e8008008008000014538008008004004004004000013cf8008008008000012058004004000013548008008008008008008008008008008000012828008000011498000012a38008000011e980080080080080080080080000130680080000118b8000013298008000013c880080080080080080080080000111c8008008008008008000011e4800 ⟨-78403725761039177520, 78401904551516653800⟩ ⟨-84399789409754211540, 84397691280502463640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t18 := traceStep (rowOf 5) steps 5 28904993 68233 85 0x100100100200400901102204508a1132274004000010b940040040040040040000113240040040040040040040040000111340040040040040040000113a4004004004004004000010e88004004000013bb4004004004004004008008008004004000011dd400400400400400400001208400400400400800001172800800 ⟨-84399789409754211540, 84397691280502463640⟩ ⟨-87623168814638463300, 87620901388949080740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 5) steps 5 26558790 28973226) :=
  ⟨finishTrace ⟨-16605229659707851680, 16605056437088752920⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add c5t0.down c5t1.down) (Trail.add c5t2.down c5t3.down)) (Trail.add (Trail.add c5t4.down c5t5.down) (Trail.add c5t6.down (Trail.add c5t7.down c5t8.down)))) (Trail.add (Trail.add (Trail.add c5t9.down c5t10.down) (Trail.add c5t11.down (Trail.add c5t12.down c5t13.down))) (Trail.add (Trail.add c5t14.down c5t15.down) (Trail.add c5t16.down (Trail.add c5t17.down c5t18.down)))))⟩
end
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to conclude the uniform inequality for all units of the prime modulus 7. -/

namespace Astra.P7
open Goldbach.PrimePilot Astra.Law Astra.Meter Astra.Final

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem all_rows : ∀ c<6, Completed (rowOf (Q7.g.residue c)) steps c 26558790 28973226 := by
  intro c hc
  interval_cases c
  · exact done0.down
  · exact done1.down
  · exact done2.down
  · exact done3.down
  · exact done4.down
  · exact done5.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bound : ∀ a : ℕ, a<7 → a.Coprime 7 → ∀ x : ℕ, 10^11<x → x≤10^12 →
    |Abel.psi 7 a x - (x:ℝ)/↑(Nat.totient 7)|≤4*Real.sqrt x := by
  letI : NeZero plan7.q := ⟨by decide⟩
  exact finish_prime (s:=plan7) (g:=Q7.g) (f:=Q7.fast) (ρ:=Q7.rho) (E:=206)
    (first:=26558790) (limit:=28973226) aligns (by decide) Q7.correct Q7.uniform
    Q7.budget Q7.table_ok (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) steps ready all_rows

end Astra.P7
end
