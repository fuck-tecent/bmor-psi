import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms23P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows23
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells23P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells23P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells23P2

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P23
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 22 458752 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At2 : PLift (load2 2 20 = reload 22 458752 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 22 458752 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 22 458752 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 22 458752 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At7 : PLift (load2 7 20 = reload 22 458752 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At8 : PLift (load2 8 20 = reload 22 458752 raw2 8 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 22 458752 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At4 : PLift (load3 4 20 = reload 22 458752 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 22 458752 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 22 458752 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P23

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P23
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan23 Q23.g := by
  refine ⟨?_,rfl,Q23.valid,Q23.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 112 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 22 458752 (shard 458752 0 (series plan23 Q23.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=112) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 22 458752 (shard 458752 0 (series plan23 Q23.g 1)) ∧
    fee1 0 = size 22 458752 (shard 458752 0 (series plan23 Q23.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 458752 0 (series plan23 Q23.g 1))) (m:=458752) (h:=22) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 458752 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 112 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 22 458752 (shard 458752 1 (series plan23 Q23.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=112) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 22 458752 (shard 458752 1 (series plan23 Q23.g 1)) ∧
    fee1 1 = size 22 458752 (shard 458752 1 (series plan23 Q23.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 458752 1 (series plan23 Q23.g 1))) (m:=458752) (h:=22) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 458752 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 112 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 22 458752 (shard 458752 2 (series plan23 Q23.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=112) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 22 458752 (shard 458752 2 (series plan23 Q23.g 1)) ∧
    fee1 2 = size 22 458752 (shard 458752 2 (series plan23 Q23.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 458752 2 (series plan23 Q23.g 1))) (m:=458752) (h:=22) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 458752 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 112 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 22 458752 (shard 458752 3 (series plan23 Q23.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=112) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 22 458752 (shard 458752 3 (series plan23 Q23.g 1)) ∧
    fee1 3 = size 22 458752 (shard 458752 3 (series plan23 Q23.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 458752 3 (series plan23 Q23.g 1))) (m:=458752) (h:=22) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 458752 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 112 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 22 458752 (shard 458752 4 (series plan23 Q23.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=112) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 22 458752 (shard 458752 4 (series plan23 Q23.g 1)) ∧
    fee1 4 = size 22 458752 (shard 458752 4 (series plan23 Q23.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 458752 4 (series plan23 Q23.g 1))) (m:=458752) (h:=22) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 458752 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 112 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 22 458752 (shard 458752 5 (series plan23 Q23.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=112) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 22 458752 (shard 458752 5 (series plan23 Q23.g 1)) ∧
    fee1 5 = size 22 458752 (shard 458752 5 (series plan23 Q23.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 458752 5 (series plan23 Q23.g 1))) (m:=458752) (h:=22) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 458752 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 112 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 22 458752 (shard 458752 6 (series plan23 Q23.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=112) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 22 458752 (shard 458752 6 (series plan23 Q23.g 1)) ∧
    fee1 6 = size 22 458752 (shard 458752 6 (series plan23 Q23.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 458752 6 (series plan23 Q23.g 1))) (m:=458752) (h:=22) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 458752 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 112 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 22 458752 (shard 458752 7 (series plan23 Q23.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=112) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 22 458752 (shard 458752 7 (series plan23 Q23.g 1)) ∧
    fee1 7 = size 22 458752 (shard 458752 7 (series plan23 Q23.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 458752 7 (series plan23 Q23.g 1))) (m:=458752) (h:=22) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 458752 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 112 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 22 458752 (shard 458752 8 (series plan23 Q23.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=112) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 22 458752 (shard 458752 8 (series plan23 Q23.g 1)) ∧
    fee1 8 = size 22 458752 (shard 458752 8 (series plan23 Q23.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 458752 8 (series plan23 Q23.g 1))) (m:=458752) (h:=22) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 458752 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 112 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 22 458752 (shard 458752 9 (series plan23 Q23.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=112) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 22 458752 (shard 458752 9 (series plan23 Q23.g 1)) ∧
    fee1 9 = size 22 458752 (shard 458752 9 (series plan23 Q23.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 458752 9 (series plan23 Q23.g 1))) (m:=458752) (h:=22) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 458752 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2
  exact ⟨saved9.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 22 458752 12 (series plan23 Q23.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=458752) (i:=10) (by decide)
    exact ⟨(past 10 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=458752) (i:=11) (by decide)
    exact ⟨(past 11 (by decide)).trans h.1,h.2⟩
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P23
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 22 458752 7 (series plan23 Q23.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan23 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
  · intro i lt
    interval_cases i
    · exact price0.down
    · exact price1.down
    · exact price2.down
    · exact price3.down
    · exact price4.down
    · exact price5.down
    · exact price6.down
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P23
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
end Astra.P23
namespace Astra.P23
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 22 458752 12 4667743 5271355 10 (series plan23 Q23.g 1) (series plan23 Q23.g 1) raw2 := by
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
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 22 458752 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At6 : PLift (load2 6 20 = reload 22 458752 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At9 : PLift (load2 9 20 = reload 22 458752 raw2 9 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<10, load2 i 20 = reload 22 458752 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact joined2At2.down
  · exact joined2At3.down
  · exact joined2At4.down
  · exact joined2At5.down
  · exact branchStamp2At6.down
  · exact joined2At7.down
  · exact joined2At8.down
  · exact branchStamp2At9.down
theorem available2 : Inventory 22 458752 10 (series plan23 Q23.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 22 458752 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P23
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 22 458752 7 (series plan23 Q23.g 2) book2 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=0) (by decide) bill2C0.property ok2.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=1) (by decide) bill2C1.property ok2.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=2) (by decide) bill2C2.property ok2.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=3) (by decide) bill2C3.property ok2.down.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=4) (by decide) bill2C4.property ok2.down.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=5) (by decide) bill2C5.property ok2.down.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=6) (by decide) bill2C6.property ok2.down.2.2.2.2.2.2
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P23.Half3B1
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
end Astra.P23.Half3B1
namespace Astra.P23.Half3B0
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
end Astra.P23.Half3B0
namespace Astra.P23
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 22 458752 10 3681766 4285379 6
    (partField 458752 7 false (series plan23 Q23.g 1)) (series plan23 Q23.g 2) Half3B0.raw := by
  have l : Inventory 22 458752 10 (series plan23 Q23.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 22 458752 10 (series plan23 Q23.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount false 7 initialValues)) (ys:=book2) (h:=22) (s:=6) z3R6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg7) Half3B0.stored7.property Half3B0.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg8) Half3B0.stored8.property Half3B0.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 22 458752 10 3681766 4285379 0
    (partField 458752 7 true (series plan23 Q23.g 1)) (series plan23 Q23.g 2) Half3B1.raw := by
  have l : Inventory 22 458752 10 (series plan23 Q23.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 22 458752 10 (series plan23 Q23.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount true 7 initialValues)) (ys:=book2) (h:=22) (s:=6) Half3B1.stored6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg7) Half3B1.stored7.property Half3B1.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg8) Half3B1.stored8.property Half3B1.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 22 458752 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 22 458752 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 22 458752 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<6, load3 i 20 = reload 22 458752 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact branchStamp3At3.down
  · exact joined3At4.down
  · exact joined3At5.down
theorem available3 : Inventory 22 458752 6 (series plan23 Q23.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 22 458752 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P23
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 22 458752 2 (series plan23 Q23.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P23
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P23
namespace Astra.P23
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 22 458752 6 1709812 2313427 0 (series plan23 Q23.g 2) (series plan23 Q23.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=22) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=22) (s:=1) z5R1.property)
    · exact Or.inl (accepted (r:=route5R2) z5R2.property pass5R2.down)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P23
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P23
namespace Astra.P23
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 22 458752 3 723835 1327451 0 (series plan23 Q23.g 3) (series plan23 Q23.g 3) raw6 := by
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
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P23
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P23
namespace Astra.P23
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 22 458752 8 2695789 3299403 1 (series plan23 Q23.g 2) (series plan23 Q23.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=22) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=22) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=22) (s:=3) z4R3.property)
    · exact Or.inl (accepted (r:=route4R4) z4R4.property pass4R4.down)
    · exact Or.inl (accepted (r:=route4R5) z4R5.property pass4R5.down)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)

theorem available4 : Inventory 22 458752 1 (series plan23 Q23.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P23
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P23
namespace Astra.P23
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 22 458752 1 0 341475 0 (series plan23 Q23.g 3) (series plan23 Q23.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P23
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<10, heads 22 458752 20 458752 (load1 i 20)=initialValues i := by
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
theorem response1 : Responds 22 985976 6639696 7243307 (series plan23 Q23.g 1) (steps 1) := by
  refine initialRows (n:=10) (m:=458752) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan23 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 16*(985976+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 22 1971952 6639695 7243307 (series plan23 Q23.g 2) (steps 2) := by
  have bits : ∀ s : Fin 12, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=6639695) (e:=7243307) (b:=1971952) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 22 2957928 6639694 7243307 (series plan23 Q23.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 10, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 10, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 22 (partField 458752 7 false (series plan23 Q23.g 1)) (series plan23 Q23.g 2)) (a:=6639694) (e:=7243307) (b:=2957928) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 22 (partField 458752 7 true (series plan23 Q23.g 1)) (series plan23 Q23.g 2)) (a:=6639694) (e:=7243307) (b:=2957928) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 458752 7 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=6639694) (e:=7243307) (b:=2957928) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=6639694) (e:=7243307) (b:=2957928) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 22 3943904 6639693 7243307 (series plan23 Q23.g 4) (steps 4) := by
  have bits : ∀ s : Fin 8, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=6639693) (e:=7243307) (b:=3943904) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 22 4929880 6639692 7243307 (series plan23 Q23.g 5) (steps 5) := by
  have bits : ∀ s : Fin 6, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=6639692) (e:=7243307) (b:=4929880) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 22 5915856 6639691 7243307 (series plan23 Q23.g 6) (steps 6) := by
  have bits : ∀ s : Fin 3, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=6639691) (e:=7243307) (b:=5915856) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 22 6901832 6639690 7243307 (series plan23 Q23.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=6639690) (e:=7243307) (b:=6901832) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 22 (k*985976) (6639697-k) 7243307 (series plan23 Q23.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P23
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨22,16,144,Q23.budget a,boundary⟩
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P23
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132189762385782380, 1132144121317450920⟩ ⟨-1710900900364676580, 1710820465291967820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710900900364676580, 1710820465291967820⟩ ⟨-2502463317199130460, 2502324622718777220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502463317199130460, 2502324622718777220⟩ ⟨-3507513106882313340, 3507273132941623080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 7022664 79559 96 0x4004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004008000013eb0017dc80080000142340040000102c40040000108c80040040000105f4004000010f58008000011fa8004004004004000010ce80000146e0010ec4004000012148008000015c68000011498000016168000014bd001009 ⟨-3507513106882313340, 3507273132941623080⟩ ⟨-4298788242035487480, 4298458019128966980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 7102223 63212 96 0x158600105940040000106940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000130930800126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e400400001269400400001197400 ⟨-4298788242035487480, 4298458019128966980⟩ ⟨-5008188507294982800, 5007747924540597180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 7165435 58566 96 0x13142002004000010f340040000124124000136a36a40040040040000125025000125100125425400107a2002002002004004000012602600012620012652650010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b44004000015650010254004000012f6400400 ⟨-5008188507294982800, 5007747924540597180⟩ ⟨-5726010454722525660, 5725444759371294300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t6 := traceStep (rowOf 1) steps 0 7224001 19306 52 0x100100200300600c0190310620c518a00131731600104c20020020020000132232200132732700121d21c00137737720020020020000119e19d33b00134134100122e22d0010c7200200200200 ⟨-5726010454722525660, 5725444759371294300⟩ ⟨-5974527126347479140, 5973910966067882880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 6639697 7243307) :=
  ⟨finishTrace ⟨-1132189762385782380, 1132144121317450920⟩ (by decide +kernel)
    (Trail.add (Trail.add c0t0.down (Trail.add c0t1.down c0t2.down)) (Trail.add (Trail.add c0t3.down c0t4.down) (Trail.add c0t5.down c0t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 5) steps 1 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132195646315935320, 1132149160290053220⟩ ⟨-1710930399295286400, 1710849133968237480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 5) steps 1 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710930399295286400, 1710849133968237480⟩ ⟨-2502471427911795060, 2502329285274645540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 5) steps 1 6899100 120492 96 0x4008000014df0010bb40040080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502471427911795060, 2502329285274645540⟩ ⟨-3479084046884016480, 3478851563146628760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 5) steps 1 7019592 70311 96 0x128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee40040040040000142340040000102c40040000108c40040040040000105f4004000010f54004004004000011fa4004004004004004000010ce40040000146e0010ec4004000012144004004004000015c64004000011494004000016164004000014bd001009400400400 ⟨-3479084046884016480, 3478851563146628760⟩ ⟨-4167665242662287940, 4167345340962772080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 5) steps 1 7089903 66112 96 0x32b40040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e4004000012694004000011974004004004000012b44004000013970012d94004000012f8400400 ⟨-4167665242662287940, 4167345340962772080⟩ ⟨-4897826480339022300, 4897402647465002220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 5) steps 1 7156015 59954 96 0x4004004004000014a00012510014a800107a4004004004000012602600012620012652650010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed4004000012604004004004000012a82a70012b44004000012b32b20010254004000012f64004000012c32c300105940040000106940040000135440040000132b ⟨-4897826480339022300, 4897402647465002220⟩ ⟨-5624250331913722320, 5623702450218402480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t6 := traceStep (rowOf 5) steps 1 7215969 27338 64 0x100100200300600c0190310620c518a00118c18b18b18b00104c20020020020000132232200132732700121d21c00137737720020020020000133b33b00134134100122e22d0010c74004000013144004000010f340040000148100136a36a ⟨-5624250331913722320, 5623702450218402480⟩ ⟨-5974570244014521240, 5973946192239526200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 5) steps 1 6639697 7243307) :=
  ⟨finishTrace ⟨-1132195646315935320, 1132149160290053220⟩ (by decide +kernel)
    (Trail.add (Trail.add c1t0.down (Trail.add c1t1.down c1t2.down)) (Trail.add (Trail.add c1t3.down c1t4.down) (Trail.add c1t5.down c1t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 2) steps 2 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132198304567923740, 1132150572003969420⟩ ⟨-1710902919294127020, 1710822386118546540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 2) steps 2 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710902919294127020, 1710822386118546540⟩ ⟨-2502454514168563500, 2502314637475317000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 2) steps 2 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502454514168563500, 2502314637475317000⟩ ⟨-3507505634706639720, 3507265333387647300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 2) steps 2 7022664 83656 96 0x2694004000011974004004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0017dc80080000142380000102c80000108c80080000105f8000010f58008000011fa8008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507505634706639720, 3507265333387647300⟩ ⟨-4343058753256524840, 4342716301462163100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 2) steps 2 7106320 61921 96 0x2f64004000012c32c300105940040000106940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000130930800126b40040040040000131900115d40040000117340040000132d32c00132f0010194004004004000013a840040040040000135000135435400121140040000122b40040000136900124e400400001 ⟨-4343058753256524840, 4342716301462163100⟩ ⟨-5041252283226898620, 5040803793118351860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 2) steps 2 7168241 58007 96 0xc74004000013144004000010f340040000124124000136a36a40040040040000125025000125100125425400107a4004004004000012602600012620012652650010f140040040040000144640040000127900127b27b00127c00148c4004000012860013a73a64004000014ed4004000012604004004004000012a82a70012b44004000012b32b2001025400400001 ⟨-5041252283226898620, 5040803793118351860⟩ ⟨-5754731003312171160, 5754147844770024420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t6 := traceStep (rowOf 2) steps 2 7226248 17059 57 0x100100200300600c0190310620c518a00118c18b18b0c60c500104c10010020010010020000119119119119100119419319419300121d21c0011bc1bb1bc1bb20020020020000133b33b00134134100122e22d001 ⟨-5754731003312171160, 5754147844770024420⟩ ⟨-5974514964545470560, 5973893939789084820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 2) steps 2 6639697 7243307) :=
  ⟨finishTrace ⟨-1132198304567923740, 1132150572003969420⟩ (by decide +kernel)
    (Trail.add (Trail.add c2t0.down (Trail.add c2t1.down c2t2.down)) (Trail.add (Trail.add c2t3.down c2t4.down) (Trail.add c2t5.down c2t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 10) steps 3 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132200270657500940, 1132152535311658560⟩ ⟨-1710905648464321680, 1710827109903836820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 10) steps 3 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710905648464321680, 1710827109903836820⟩ ⟨-2502458583771055980, 2502316890278012640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 10) steps 3 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502458583771055980, 2502316890278012640⟩ ⟨-3507494899527173520, 3507253433116036800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 10) steps 3 7022664 72096 96 0x4004000012f840040000128c40040040040000134b4004000012a54004004004008008000013eb0013ee3ee40040040040000142340040000102c40040000108c40040040040000105f4004000010f54004004004000011fa4004004004004004000010ce40040000146e0010ec4004000012144004004004000015c64004000011494004000016168000014bd001009 ⟨-3507494899527173520, 3507253433116036800⟩ ⟨-4219150431032976180, 4218828985948228680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 10) steps 3 7094760 65992 96 0x40000135440040000165640040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e4004000012694004000011974004004004000012b44004000013970012d9 ⟨-4219150431032976180, 4218828985948228680⟩ ⟨-4953135713942052420, 4952701746938796900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 10) steps 3 7160752 62460 96 0x4004000010f340040000148100136a36a4004004004000012502500012510014a800107a4004004004000014c00012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b44004000015650010254004000012f6400400001586001059400400001069400 ⟨-4953135713942052420, 4952701746938796900⟩ ⟨-5715964803322433100, 5715412973862735780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t6 := traceStep (rowOf 10) steps 3 7223212 20095 49 0x100100200300600c0190310620c518a00131731600104c20020020020000132232200132732700121d21c00137737740040000133b33b00134134100122e22d0010c7400400001314 ⟨-5715964803322433100, 5715412973862735780⟩ ⟨-5974557010456597920, 5973934942224916380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 10) steps 3 6639697 7243307) :=
  ⟨finishTrace ⟨-1132200270657500940, 1132152535311658560⟩ (by decide +kernel)
    (Trail.add (Trail.add c3t0.down (Trail.add c3t1.down c3t2.down)) (Trail.add (Trail.add c3t3.down c3t4.down) (Trail.add c3t5.down c3t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 4) steps 4 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132184650602817140, 1132135905752244120⟩ ⟨-1710895009929889560, 1710814117094009760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 4) steps 4 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710895009929889560, 1710814117094009760⟩ ⟨-2502446270791360740, 2502306588231355500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 4) steps 4 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502446270791360740, 2502306588231355500⟩ ⟨-3507504056108098620, 3507261572102323140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 4) steps 4 7022664 79559 96 0x4004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee40040040040000142340040000102c40040000108c40040080000105f8000010f58008000011fa8008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507504056108098620, 3507261572102323140⟩ ⟨-4298804826573500040, 4298476038468555720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 4) steps 4 7102223 63211 96 0x2c32c300105940040000106940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000130930800126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e400400001269400400001197400 ⟨-4298804826573500040, 4298476038468555720⟩ ⟨-5008210566197700960, 5007778741098715680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 4) steps 4 7165434 53437 96 0x2412400011b51b51b51b520020020020020020020020000125025000125100125425400107a2002004004004000012602600012620012652650010f140040040040000144640040000127900127b27b00127c00148c4004000012860013a73a64004000012772764004000012604004004004000012a82a70012b44004000012b32b20010254004000012f6400400001 ⟨-5008210566197700960, 5007778741098715680⟩ ⟨-5660959169896650060, 5660404049777274420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t6 := traceStep (rowOf 4) steps 4 7218871 24436 62 0x100100200300600c0190310620c518a00131731600104c20020020020000132232200132732700121d21c00137737720020020020000133b33b00134134100122e22d0010c72002002002000013144002002000010f3400200200001 ⟨-5660959169896650060, 5660404049777274420⟩ ⟨-5974550423064928740, 5973936486637301700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 4) steps 4 6639697 7243307) :=
  ⟨finishTrace ⟨-1132184650602817140, 1132135905752244120⟩ (by decide +kernel)
    (Trail.add (Trail.add c4t0.down (Trail.add c4t1.down c4t2.down)) (Trail.add (Trail.add c4t3.down c4t4.down) (Trail.add c4t5.down c4t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 20) steps 5 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132196320388561820, 1132148476274794440⟩ ⟨-1710904895032611600, 1710822515155878180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 20) steps 5 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710904895032611600, 1710822515155878180⟩ ⟨-2502454545188331720, 2502315720347779560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 20) steps 5 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502454545188331720, 2502315720347779560⟩ ⟨-3507494203499141940, 3507254766377516700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 20) steps 5 7022664 82015 96 0x4000011974004004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee40040080000142380000102c80000108c80080000105f8000010f58008000011fa8008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507494203499141940, 3507254766377516700⟩ ⟨-4325270252747629500, 4324933447300423860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 20) steps 5 7104679 63562 96 0x2f640040000158600105940040000106940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000132d32c00132f0010194004004004000013a840040040040000135000135435400121140040000122b40040000136900124e400400001269400 ⟨-4325270252747629500, 4324933447300423860⟩ ⟨-5041312275773195100, 5040859793465236440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t5 := traceStep (rowOf 20) steps 5 7168241 59957 96 0x34100122e22d0010c74004000013144004000010f340040000148100136a36a4004004004000014a00012510014a800107a4004004004000012602600012620012652650010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed4004000012604004004004000012a82a70012b4400400001565001025400400001 ⟨-5041312275773195100, 5040859793465236440⟩ ⟨-5779652161446989280, 5779076013087321840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t6 := traceStep (rowOf 20) steps 5 7228198 15109 37 0x100100200300600c0190310620c518a00131731600104c40020020000132232200132732700143900137737740040000133b33b001341 ⟨-5779652161446989280, 5779076013087321840⟩ ⟨-5974542891763144020, 5973925952666797440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 20) steps 5 6639697 7243307) :=
  ⟨finishTrace ⟨-1132196320388561820, 1132148476274794440⟩ (by decide +kernel)
    (Trail.add (Trail.add c5t0.down (Trail.add c5t1.down c5t2.down)) (Trail.add (Trail.add c5t3.down c5t4.down) (Trail.add c5t5.down c5t6.down)))⟩
end
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P23
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 8) steps 6 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132185987502217760, 1132138720647997020⟩ ⟨-1710916246475207100, 1710838788396236940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 8) steps 6 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710916246475207100, 1710838788396236940⟩ ⟨-2502482004172356360, 2502337734691499040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 8) steps 6 6899100 121516 96 0x8008000014df0010bb80080040040000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502482004172356360, 2502337734691499040⟩ ⟨-3488525000552188800, 3488278978208601780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 8) steps 6 7020616 73120 96 0x4000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee40040040040000142340040000102c40040000108c40040040040000105f4004000010f54004004004000011fa4004004004004004000010ce40040000146e0010ec4004000012144004004004000015c68000011498000016168000014bd001009800 ⟨-3488525000552188800, 3488278978208601780⟩ ⟨-4208267838315771300, 4207945253076336240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 8) steps 6 7093736 65139 96 0x40040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000130930800126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e4004000012694004000011974004004004000012b44004000013970012d9400 ⟨-4208267838315771300, 4207945253076336240⟩ ⟨-4931173101405684840, 4930738361743026840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t5 := traceStep (rowOf 8) steps 6 7158875 55046 96 0x20020040000125025000125100125425400107a4004004004000012602600012620012652650010f140040040040000122322340040000127900127b27b00127c00148c4004000012860013a73a64004000012772764004000012604004004004000012a82a70012b44004000012b32b20010254004000012f64004000012c32c3001059400400001069400400001354 ⟨-4931173101405684840, 4930738361743026840⟩ ⟨-5598571891296317220, 5598031385273547360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t6 := traceStep (rowOf 8) steps 6 7213921 29386 75 0x100100200300600c0190310620c518a00131731600104c20020020020000119119119119100132732700121d21c00137737720020020020000133b33b00134134100122e22d0010c72002002002000013142002002002000010f320020020020000124124000136a36a200200200200 ⟨-5598571891296317220, 5598031385273547360⟩ ⟨-5974552521534535680, 5973935037991654860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 8) steps 6 6639697 7243307) :=
  ⟨finishTrace ⟨-1132185987502217760, 1132138720647997020⟩ (by decide +kernel)
    (Trail.add (Trail.add c6t0.down (Trail.add c6t1.down c6t2.down)) (Trail.add (Trail.add c6t3.down c6t4.down) (Trail.add c6t5.down c6t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 17) steps 7 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132187833360206840, 1132140563729160720⟩ ⟨-1710898395537770460, 1710814207267635540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 17) steps 7 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710898395537770460, 1710814207267635540⟩ ⟨-2502468375940235640, 2502323042987205480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 17) steps 7 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502468375940235640, 2502323042987205480⟩ ⟨-3507516569406103380, 3507279651121660260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 17) steps 7 7022664 82015 96 0x4000011974004004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0017dc80080000142340040000102c80000108c80080000105f8000010f58008000011fa4004008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507516569406103380, 3507279651121660260⟩ ⟨-4325289019701490680, 4324951921853637900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 17) steps 7 7104679 65611 96 0x4004000012f640040000158600105940040000106940040000135440040000165640040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e400400001269400 ⟨-4325289019701490680, 4324951921853637900⟩ ⟨-5065529944468197120, 5065076056165854540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t5 := traceStep (rowOf 17) steps 7 7170290 57075 96 0x122e22d0010c72002004000013142002002002000010f320020020020000124124000136a36a4004004004000012502500012510014a800107a4004004004000014c00012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b4400400001565001025 ⟨-5065529944468197120, 5065076056165854540⟩ ⟨-5769035244441780780, 5768461091660622180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t6 := traceStep (rowOf 17) steps 7 7227365 15942 42 0x100100200300600c0190310620c518a00131731600104c20020020020000132232200132732700121d21c00137737720020020020000133b33b001341341 ⟨-5769035244441780780, 5768461091660622180⟩ ⟨-5974547717391419460, 5973928454102341740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 17) steps 7 6639697 7243307) :=
  ⟨finishTrace ⟨-1132187833360206840, 1132140563729160720⟩ (by decide +kernel)
    (Trail.add (Trail.add c7t0.down (Trail.add c7t1.down c7t2.down)) (Trail.add (Trail.add c7t3.down c7t4.down) (Trail.add c7t5.down c7t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 16) steps 8 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132190880924030060, 1132145053017156360⟩ ⟨-1710904085674100520, 1710821921886587160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 16) steps 8 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710904085674100520, 1710821921886587160⟩ ⟨-2502460362333601320, 2502323064526724460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 16) steps 8 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502460362333601320, 2502323064526724460⟩ ⟨-3507519823249270080, 3507279692991000780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 16) steps 8 7022664 82015 96 0x4000011974004004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee80080000142380000102c80000108c80040040000105f8000010f58008000011fa8008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507519823249270080, 3507279692991000780⟩ ⟨-4325295331382472300, 4324959185409697800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 16) steps 8 7104679 63562 96 0x2f640040000158600105940040000106940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000130930800126b40040040040000131900115d40040000117340040000132d32c00132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e400400001269400 ⟨-4325295331382472300, 4324959185409697800⟩ ⟨-5041299811828246260, 5040847946700036240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t5 := traceStep (rowOf 16) steps 8 7168241 60790 96 0x34134100122e22d0010c74004000013144004000010f340040000148100136a36a40040040040000125025000125100125425400107a4004004004000014c00012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b4400400001565001025400400001 ⟨-5041299811828246260, 5040847946700036240⟩ ⟨-5790324909479606160, 5789741354230049160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t6 := traceStep (rowOf 16) steps 8 7229031 14276 38 0x100100200300600c0190310620c518a00131731600104c40040000132232200132732700121d21c00137737720020020020000133b33b001 ⟨-5790324909479606160, 5789741354230049160⟩ ⟨-5974538159058238560, 5973909890872737660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 16) steps 8 6639697 7243307) :=
  ⟨finishTrace ⟨-1132190880924030060, 1132145053017156360⟩ (by decide +kernel)
    (Trail.add (Trail.add c8t0.down (Trail.add c8t1.down c8t2.down)) (Trail.add (Trail.add c8t3.down c8t4.down) (Trail.add c8t5.down c8t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 11) steps 9 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132184712047696160, 1132137180285700260⟩ ⟨-1710903339106144680, 1710821061584011440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 11) steps 9 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710903339106144680, 1710821061584011440⟩ ⟨-2502464950635465480, 2502321205592194140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 11) steps 9 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502464950635465480, 2502321205592194140⟩ ⟨-3507510041028212940, 3507272975322651360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 11) steps 9 7022664 83656 96 0x2694004000011974004004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0017dc80080000142380000102c80000108c80080000105f8000010f58008000011fa8008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507510041028212940, 3507272975322651360⟩ ⟨-4343079293395297560, 4342729180046418840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 11) steps 9 7106320 64007 96 0x254004000012f640040000158600105940040000106940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e400400001 ⟨-4343079293395297560, 4342729180046418840⟩ ⟨-5065974050421771480, 5065518697046289720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 11) steps 9 7170327 55921 96 0xc72002002002000013142002002002000010f32002002002000012412400011b51b536a2002002002004004000012502500012510014a800107a4004004004000012602600012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b4400400001565001 ⟨-5065974050421771480, 5065518697046289720⟩ ⟨-5754753928896545160, 5754182655560395140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t6 := traceStep (rowOf 11) steps 9 7226248 17059 48 0x100100200300600c0190310620c518a00118c18b18b18b00104c20020020020000119119132200132732700121d21c00137737740020020000133b33b00134134100122e22d001 ⟨-5754753928896545160, 5754182655560395140⟩ ⟨-5974557484224823200, 5973936264790932480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 11) steps 9 6639697 7243307) :=
  ⟨finishTrace ⟨-1132184712047696160, 1132137180285700260⟩ (by decide +kernel)
    (Trail.add (Trail.add c9t0.down (Trail.add c9t1.down c9t2.down)) (Trail.add (Trail.add c9t3.down c9t4.down) (Trail.add c9t5.down c9t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t0 := traceStep (rowOf 9) steps 10 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132191573379916280, 1132143877079349540⟩ ⟨-1710903325404944160, 1710821147387693460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t1 := traceStep (rowOf 9) steps 10 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710903325404944160, 1710821147387693460⟩ ⟨-2502464433576004380, 2502323255837215020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t2 := traceStep (rowOf 9) steps 10 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502464433576004380, 2502323255837215020⟩ ⟨-3507515133507836220, 3507276746413905780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t3 := traceStep (rowOf 9) steps 10 7022664 73746 96 0x13970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee40040040040000142340040000102c40040000108c40040040040000105f4004000010f54004004004000011fa4004004004004004000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507515133507836220, 3507276746413905780⟩ ⟨-4236755510560331220, 4236425511466476720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t4 := traceStep (rowOf 9) steps 10 7096410 64342 96 0x40000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000130930800126b40040040040000131900115d40040000117340040000132d32c00132f0010194004004004000013a840040040040000135000135435400121140040000122b40040000136900124e4004000012694004000011974004004004000012b4400400 ⟨-4236755510560331220, 4236425511466476720⟩ ⟨-4953161124320756340, 4952731620410980140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t5 := traceStep (rowOf 9) steps 10 7160752 61948 96 0x2004000010f340040000124124000136a36a4004004004000014a00012510014a800107a4004004004000014c00012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b44004000015650010254004000012f6400400001586001059400400001069400 ⟨-4953161124320756340, 4952731620410980140⟩ ⟨-5709423179282162340, 5708853028088792400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t6 := traceStep (rowOf 9) steps 10 7222700 20607 49 0x100100200300600c0190310620c518a00131731600104c40020020000132232200132732700143900137737740040000133b33b00134134100122e22d0010c7200200400001314200 ⟨-5709423179282162340, 5708853028088792400⟩ ⟨-5974539964294109460, 5973919840019405820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done10 : PLift (Completed (rowOf 9) steps 10 6639697 7243307) :=
  ⟨finishTrace ⟨-1132191573379916280, 1132143877079349540⟩ (by decide +kernel)
    (Trail.add (Trail.add c10t0.down (Trail.add c10t1.down c10t2.down)) (Trail.add (Trail.add c10t3.down c10t4.down) (Trail.add c10t5.down c10t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t0 := traceStep (rowOf 22) steps 11 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132199259440592420, 1132152519641860080⟩ ⟨-1710928205594961360, 1710845194480880640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t1 := traceStep (rowOf 22) steps 11 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710928205594961360, 1710845194480880640⟩ ⟨-2502474372153427140, 2502331412393434020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t2 := traceStep (rowOf 22) steps 11 6899100 121516 96 0x4004008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502474372153427140, 2502331412393434020⟩ ⟨-3488480143209586140, 3488242444926144780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t3 := traceStep (rowOf 22) steps 11 7020616 71335 96 0x40040000128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee40040040040000142340040000102c40040000108c40040080000105f4004000010f54004004004000011fa4004004004004004000010ce40040000146e0010ec4004000012144004004004000015c64004000011494004000016164004000014bd001009400400 ⟨-3488480143209586140, 3488242444926144780⟩ ⟨-4189283032728081540, 4188968048407851660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t4 := traceStep (rowOf 22) steps 11 7091951 65900 96 0x40000165640040000139e4004000016b64004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a840040040040000135000135435400121140040000122b40040000136900124e4004000012694004000011974004004004000012b44004000013970012d94004000012f8 ⟨-4189283032728081540, 4188968048407851660⟩ ⟨-4919187224557669980, 4918756374376448940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t5 := traceStep (rowOf 22) steps 11 7157851 62045 96 0x40000124124000136a36a4004004004000012502500012510014a800107a4004004004000014c00012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b44004000015650010254004000012f6400400001586001059400400001069400400001354400 ⟨-4919187224557669980, 4918756374376448940⟩ ⟨-5673884323297139040, 5673329865980094360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t6 := traceStep (rowOf 22) steps 11 7219896 23411 61 0x100100200300600c0190310620c518a00131731600104c20020020020000132232200132732700121d21c0011bc1bb1bc1bb20020020020000133b33b00134134100122e22d0010c74002002000013142002002002000010f3400 ⟨-5673884323297139040, 5673329865980094360⟩ ⟨-5974542119130974760, 5973930604272491280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done11 : PLift (Completed (rowOf 22) steps 11 6639697 7243307) :=
  ⟨finishTrace ⟨-1132199259440592420, 1132152519641860080⟩ (by decide +kernel)
    (Trail.add (Trail.add c11t0.down (Trail.add c11t1.down c11t2.down)) (Trail.add (Trail.add c11t3.down c11t4.down) (Trail.add c11t5.down c11t6.down)))⟩
end
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P23
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t0 := traceStep (rowOf 18) steps 12 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132179628632457440, 1132132721518198260⟩ ⟨-1710898104856302600, 1710817277428646940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t1 := traceStep (rowOf 18) steps 12 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710898104856302600, 1710817277428646940⟩ ⟨-2502433936564133880, 2502293848358700060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t2 := traceStep (rowOf 18) steps 12 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502433936564133880, 2502293848358700060⟩ ⟨-3507501403564249560, 3507259267625190840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t3 := traceStep (rowOf 18) steps 12 7022664 74770 96 0x4000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0017dc80080000142340040000102c80000108c40040040040000105f8000010f58004004000011fa4004004004004004000010ce40040000146e0010ec4004000012144004004004000015c64004000011498000016168000014bd001009 ⟨-3507501403564249560, 3507259267625190840⟩ ⟨-4247584356472015440, 4247256399720912480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t4 := traceStep (rowOf 18) steps 12 7097434 64448 96 0x106940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a840040040040000135000135435400121140040000122b40040000136900124e4004000012694004000011974004004004000012b4400 ⟨-4247584356472015440, 4247256399720912480⟩ ⟨-4966392847587878700, 4965946406077105680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t5 := traceStep (rowOf 18) steps 12 7161882 49991 96 0x125025000112912800125425400107a2002002002002002002002000012602600012620012652650010f120020020020020020020020000122322320020020020000127900127b27b00127c0012462464004000012860013a73a64004000014ed4004000012604004004004000012a82a70012b44004000015650010254004000012f6400400001586001059400400 ⟨-4966392847587878700, 4965946406077105680⟩ ⟨-5573031411588949140, 5572486935315324780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t6 := traceStep (rowOf 18) steps 12 7211873 31434 91 0x100100200300600c0190310620c518a0010c60c618b18b18b00104c10010020020020000119119119119100119419332700121d21c0011bc1bb1bc1bb20020020020000119e19d19e19d0011a11a034100122e22d0010c72002002002000013142002002002000010f32002002002000012412400011b51b51b51b5200200200200200200200200 ⟨-5573031411588949140, 5572486935315324780⟩ ⟨-5974511479980132180, 5973886795514982540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done12 : PLift (Completed (rowOf 18) steps 12 6639697 7243307) :=
  ⟨finishTrace ⟨-1132179628632457440, 1132132721518198260⟩ (by decide +kernel)
    (Trail.add (Trail.add c12t0.down (Trail.add c12t1.down c12t2.down)) (Trail.add (Trail.add c12t3.down c12t4.down) (Trail.add c12t5.down c12t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t0 := traceStep (rowOf 21) steps 13 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132183172960076720, 1132136081794664520⟩ ⟨-1710890885946622800, 1710809885069641020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t1 := traceStep (rowOf 21) steps 13 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710890885946622800, 1710809885069641020⟩ ⟨-2502467234663332440, 2502323602692033120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t2 := traceStep (rowOf 21) steps 13 6899100 115984 96 0x40040040040040040000143a4004004004000012434004000014d78004004000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502467234663332440, 2502323602692033120⟩ ⟨-3437860952236439820, 3437628607824919620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t3 := traceStep (rowOf 21) steps 13 7015084 70069 96 0x34b4004000012a54004004004004004004004000013eb0013ee3ee40040040040000142340040000102c40040000108c40040040040000105f4004000010f54004004004000011fa4004004004004004000010ce40040000146e0010ec4004000012144004004004000015c64004000011494004000016164004000014bd0010094004004004004004000014df0010bb ⟨-3437860952236439820, 3437628607824919620⟩ ⟨-4117803532264893240, 4117487991876915180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t4 := traceStep (rowOf 21) steps 13 7085153 63309 96 0x4004000013eb40040000110840040000130930800126b40040040040000131900115d40040000117340040000132d32c00132f0010194004004004000013a840040040040000135000135435400121140040000122b40040000136900124e4004000012694004000011974004004004000012b44004000013970012d94004000012f840040000128c400400400400001 ⟨-4117803532264893240, 4117487991876915180⟩ ⟨-4810713345802452060, 4810302069816116160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t5 := traceStep (rowOf 21) steps 13 7148462 61631 96 0x25425400107a4004004004000012602600012620012652650010f140040040040000144640040000127900127b27b00127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b44004000015650010254004000012f640040000158600105940040000106940040000135440040000132b32b40040000139e40040000135b35b ⟨-4810713345802452060, 4810302069816116160⟩ ⟨-5550947074970332980, 5550399789822167280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t6 := traceStep (rowOf 21) steps 13 7210093 33214 77 0x100100200300600c0190310620c518a00118c18b18b18b00104c20020020020000119119132200132719419300121d21c0011bc1bb37720020040000133b33b00134134100122e22d0010c74004000013144004000010f340040000124124000136a36a400400400400001250250001251001 ⟨-5550947074970332980, 5550399789822167280⟩ ⟨-5974563100809507120, 5973948403758756960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done13 : PLift (Completed (rowOf 21) steps 13 6639697 7243307) :=
  ⟨finishTrace ⟨-1132183172960076720, 1132136081794664520⟩ (by decide +kernel)
    (Trail.add (Trail.add c13t0.down (Trail.add c13t1.down c13t2.down)) (Trail.add (Trail.add c13t3.down c13t4.down) (Trail.add c13t5.down c13t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t0 := traceStep (rowOf 13) steps 14 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132189938072847500, 1132142732559030780⟩ ⟨-1710913665444296880, 1710833034215177460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t1 := traceStep (rowOf 13) steps 14 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710913665444296880, 1710833034215177460⟩ ⟨-2502460768011957900, 2502321775107448140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t2 := traceStep (rowOf 13) steps 14 6899100 121516 96 0x8008000014df0010bb40040080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502460768011957900, 2502321775107448140⟩ ⟨-3488525182455804120, 3488285944987488540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t3 := traceStep (rowOf 13) steps 14 7020616 75793 96 0x3970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee40040040040000142380000102c80000108c80080000105f8000010f58008000011fa4004004004004004000010ce40040000146e0010ec4004000012144004008000015c64004000011494004000016164004000014bd001009400400 ⟨-3488525182455804120, 3488285944987488540⟩ ⟨-4236748500298154820, 4236417487978302900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t4 := traceStep (rowOf 13) steps 14 7096409 63319 96 0x135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000130930800126b40040040040000131900115d40040000117340040000132d32c00132f0010194004004004000013a840040040040000135000135435400121140040000122b40040000136900124e4004000012694004000011974004004004000012b4400400001 ⟨-4236748500298154820, 4236417487978302900⟩ ⟨-4941185164989976560, 4940755055676702360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t5 := traceStep (rowOf 13) steps 14 7159728 59143 96 0x48100136a36a40040040040000125025000125100125425400107a4004004004000012602600012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000012772764004000012604004004004000012a82a70012b44004000012b32b20010254004000012f64004000012c32c3001059400400001069400400 ⟨-4941185164989976560, 4940755055676702360⟩ ⟨-5660940852396568200, 5660370818273373300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t6 := traceStep (rowOf 13) steps 14 7218871 24436 58 0x100100200300600c0190310620c518a00131731600104c20020020020000132232200132732700121d21c00137737720020020020000133b33b00134134100122e22d0010c74004000013144004000010f3400400001 ⟨-5660940852396568200, 5660370818273373300⟩ ⟨-5974560839586728760, 5973933435424136700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done14 : PLift (Completed (rowOf 13) steps 14 6639697 7243307) :=
  ⟨finishTrace ⟨-1132189938072847500, 1132142732559030780⟩ (by decide +kernel)
    (Trail.add (Trail.add c14t0.down (Trail.add c14t1.down c14t2.down)) (Trail.add (Trail.add c14t3.down c14t4.down) (Trail.add c14t5.down c14t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t0 := traceStep (rowOf 19) steps 15 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132205939441038140, 1132156820886176820⟩ ⟨-1710923550794566500, 1710838589176952340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t1 := traceStep (rowOf 19) steps 15 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710923550794566500, 1710838589176952340⟩ ⟨-2502484513917245340, 2502340467544396500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t2 := traceStep (rowOf 19) steps 15 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502484513917245340, 2502340467544396500⟩ ⟨-3507514413790218300, 3507272652417058560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t3 := traceStep (rowOf 19) steps 15 7022664 83657 96 0x12694004000011974004004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004008000013eb0017dc80080000142380000102c80000108c80080000105f8000010f58008000011fa8008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507514413790218300, 3507272652417058560⟩ ⟨-4343080166856036060, 4342731420300908460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t4 := traceStep (rowOf 19) steps 15 7106321 63969 96 0x4004000012f64004000012c32c300105940040000106940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000132d32c00132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e400400 ⟨-4343080166856036060, 4342731420300908460⟩ ⟨-5065506486797547420, 5065049502749988780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t5 := traceStep (rowOf 19) steps 15 7170290 45679 96 0x20020020020020020020020000125025000125100125425400107a2002002002002002002002000012602600012620012652650010f120020020020020020020020000122322320020020020000127900127b27b00127c0012462464002002000012860011d41d33a620020020020000127727640040000126040040040040000154f0012b44004000012b32b2001025 ⟨-5065506486797547420, 5065049502749988780⟩ ⟨-5624204763517632180, 5623658154750628020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t6 := traceStep (rowOf 19) steps 15 7215969 27338 78 0x100100200300600c0190310620c518a00118c18b18b18b00104c20020020020000119119119119100119419332700121d21c0013771bc1bb20020020020000119e19d33b0013411a11a000122e22d0010c72002002002000013142002002002000010f320020020020000124124000136a1b51b5 ⟨-5624204763517632180, 5623658154750628020⟩ ⟨-5974523954640191580, 5973894694702437720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done15 : PLift (Completed (rowOf 19) steps 15 6639697 7243307) :=
  ⟨finishTrace ⟨-1132205939441038140, 1132156820886176820⟩ (by decide +kernel)
    (Trail.add (Trail.add c15t0.down (Trail.add c15t1.down c15t2.down)) (Trail.add (Trail.add c15t3.down c15t4.down) (Trail.add c15t5.down c15t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t0 := traceStep (rowOf 3) steps 16 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132184712090295500, 1132136042546858160⟩ ⟨-1710905880578795880, 1710824454626527800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t1 := traceStep (rowOf 3) steps 16 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710905880578795880, 1710824454626527800⟩ ⟨-2502454849329855840, 2502307433028864300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t2 := traceStep (rowOf 3) steps 16 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502454849329855840, 2502307433028864300⟩ ⟨-3507519144998751120, 3507275410413262320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t3 := traceStep (rowOf 3) steps 16 7022664 83039 96 0x4004000011974004004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004008000013eb0017dc40040080000142380000102c80000108c80080000105f8000010f58004004000011fa8008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507519144998751120, 3507275410413262320⟩ ⟨-4336376307595286640, 4336033079188541640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t4 := traceStep (rowOf 3) steps 16 7105703 64624 96 0x254004000012f640040000158600105940040000106940040000135440040000165640040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e400400001269 ⟨-4336376307595286640, 4336033079188541640⟩ ⟨-5065976500661135220, 5065521406297893660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t5 := traceStep (rowOf 3) steps 16 7170327 60359 96 0x33b33b00134134100122e22d0010c72002002002000013144004000010f340040000124124000136a36a4004004004000014a00012510014a800107a4004004004000014c00012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b4400400001565001 ⟨-5065976500661135220, 5065521406297893660⟩ ⟨-5811478351263186420, 5810885930755116120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t6 := traceStep (rowOf 3) steps 16 7230686 12621 40 0x100100200300600c0190310620c518a00131731600104c20020020020000132219119100132732700121d21c0011bc1bb1bc1bb200200200200001 ⟨-5811478351263186420, 5810885930755116120⟩ ⟨-5974525473686957040, 5973912942740000580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done16 : PLift (Completed (rowOf 3) steps 16 6639697 7243307) :=
  ⟨finishTrace ⟨-1132184712090295500, 1132136042546858160⟩ (by decide +kernel)
    (Trail.add (Trail.add c16t0.down (Trail.add c16t1.down c16t2.down)) (Trail.add (Trail.add c16t3.down c16t4.down) (Trail.add c16t5.down c16t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t0 := traceStep (rowOf 15) steps 17 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132185537778837500, 1132138678046124840⟩ ⟨-1710898474485892440, 1710814507987861920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t1 := traceStep (rowOf 15) steps 17 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710898474485892440, 1710814507987861920⟩ ⟨-2502442686752736420, 2502303595301702220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t2 := traceStep (rowOf 15) steps 17 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502442686752736420, 2502303595301702220⟩ ⟨-3507522435428035500, 3507282762354777840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t3 := traceStep (rowOf 15) steps 17 7022664 79559 96 0x4004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004008000013eb0017dc40040040040000142340040000102c80000108c40040040040000105f8000010f58008000011fa8004004008000010ce80000146e0010ec4004000012148008000015c68000011498000016168000014bd001009 ⟨-3507522435428035500, 3507282762354777840⟩ ⟨-4298798936163046140, 4298458311743564220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t4 := traceStep (rowOf 15) steps 17 7102223 65260 96 0x40040000158600105940040000106940040000135440040000165640040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e400400001269400400001197400 ⟨-4298798936163046140, 4298458311743564220⟩ ⟨-5032295918908064100, 5031851828227056420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t5 := traceStep (rowOf 15) steps 17 7167483 59881 96 0x22e22d0010c74004000013142002002002000010f340020020000124124000136a36a4004004004000014a00012510014a800107a4004004004000014c00012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b44004000015650010254004000012f6 ⟨-5032295918908064100, 5031851828227056420⟩ ⟨-5768993341969207980, 5768411242459908420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t6 := traceStep (rowOf 15) steps 17 7227364 15943 52 0x100100200300600c0190310620c518a00118c18b18b18b00104c20020020020000119119119119100119419319419300121d21c0011bc1bb1bc1bb20020020020000133b33b0011a11a0341001 ⟨-5768993341969207980, 5768411242459908420⟩ ⟨-5974512633362104020, 5973903877744118400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done17 : PLift (Completed (rowOf 15) steps 17 6639697 7243307) :=
  ⟨finishTrace ⟨-1132185537778837500, 1132138678046124840⟩ (by decide +kernel)
    (Trail.add (Trail.add c17t0.down (Trail.add c17t1.down c17t2.down)) (Trail.add (Trail.add c17t3.down c17t4.down) (Trail.add c17t5.down c17t6.down)))⟩
end
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P23
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t0 := traceStep (rowOf 6) steps 18 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132192329778042680, 1132144923490852740⟩ ⟨-1710906993959027760, 1710823906094945460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t1 := traceStep (rowOf 6) steps 18 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710906993959027760, 1710823906094945460⟩ ⟨-2502478909228733820, 2502338174841987300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t2 := traceStep (rowOf 6) steps 18 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502478909228733820, 2502338174841987300⟩ ⟨-3507514237784332440, 3507274523439519000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t3 := traceStep (rowOf 6) steps 18 7022664 75794 96 0x4004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0017dc40040040040000142340040000102c40040000108c40040040040000105f4004000010f54004004004000011fa4004004004008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507514237784332440, 3507274523439519000⟩ ⟨-4258546955482452780, 4258213919029256760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t4 := traceStep (rowOf 6) steps 18 7098458 63423 96 0x6940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000130930800126b40040040040000131900115d40040000117340040000132d32c00132f0010194004004004000013a840040040040000135000135435400121140040000122b40040000136900124e4004000012694004000011974004004004000012b4 ⟨-4258546955482452780, 4258213919029256760⟩ ⟨-4966433143637777280, 4966000003618521840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t5 := traceStep (rowOf 6) steps 18 7161881 49399 96 0x25000125100125425400107a4002002004004000012602600012620012652650010f120020020020020020020020000122322320020020020000127900127b27b00127c0012462462002002002000012860013a73a64004000012772764004000012604004004004000012a82a70012b44004000012b32b20010254004000012f64004000012c32c3001059400400001 ⟨-4966433143637777280, 4966000003618521840⟩ ⟨-5565705116207731740, 5565169588321781760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t6 := traceStep (rowOf 6) steps 18 7211280 32027 83 0x100100200300600c0190310620c518a00118c18b18b18b00104c20020020020000132219119100119419332700121d21c00137737720020020020000119e19d19e19d0011a11a01a11a000122e22d0010c72002002002000013142002002002000010f320020040000124124000136a36a200200400400400001250 ⟨-5565705116207731740, 5565169588321781760⟩ ⟨-5974568048915343780, 5973946902458913840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done18 : PLift (Completed (rowOf 6) steps 18 6639697 7243307) :=
  ⟨finishTrace ⟨-1132192329778042680, 1132144923490852740⟩ (by decide +kernel)
    (Trail.add (Trail.add c18t0.down (Trail.add c18t1.down c18t2.down)) (Trail.add (Trail.add c18t3.down c18t4.down) (Trail.add c18t5.down c18t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t0 := traceStep (rowOf 7) steps 19 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132191929085370860, 1132145429128130760⟩ ⟨-1710886350092356500, 1710804183450154380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t1 := traceStep (rowOf 7) steps 19 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710886350092356500, 1710804183450154380⟩ ⟨-2502462660149672640, 2502324582888445140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t2 := traceStep (rowOf 7) steps 19 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502462660149672640, 2502324582888445140⟩ ⟨-3507520975261420320, 3507279968968836480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t3 := traceStep (rowOf 7) steps 19 7022664 80583 96 0x4004004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee40040080000142380000102c80000108c80040040000105f8000010f54004008000011fa4004008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507520975261420320, 3507279968968836480⟩ ⟨-4309832520847221900, 4309491428897801160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t4 := traceStep (rowOf 7) steps 19 7103247 64994 96 0x2f640040000158600105940040000106940040000135440040000165640040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e400400001269400400001197 ⟨-4309832520847221900, 4309491428897801160⟩ ⟨-5041290808256534580, 5040843949898534400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t5 := traceStep (rowOf 7) steps 19 7168241 55760 96 0x118a18a2002002002000010f320020020020000124124000136a36a40020020040040000125025000125100125425400107a4004004004000012602600012620012652650010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b4400400001565001025400400001 ⟨-5041290808256534580, 5040843949898534400⟩ ⟨-5726063953043843220, 5725501722647828100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t6 := traceStep (rowOf 7) steps 19 7224001 19306 64 0x100100200300600c0190310620c518a00118c18b18b18b00104c20020020020000119119119119100119419319419300121d21c0011bc1bb1bc1bb10010020020020000119e19d19e19d0011a11a01a11a000122e22d0010c7200200200200 ⟨-5726063953043843220, 5725501722647828100⟩ ⟨-5974556057961490860, 5973940022428745220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done19 : PLift (Completed (rowOf 7) steps 19 6639697 7243307) :=
  ⟨finishTrace ⟨-1132191929085370860, 1132145429128130760⟩ (by decide +kernel)
    (Trail.add (Trail.add c19t0.down (Trail.add c19t1.down c19t2.down)) (Trail.add (Trail.add c19t3.down c19t4.down) (Trail.add c19t5.down c19t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t0 := traceStep (rowOf 12) steps 20 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132192301214936780, 1132146623895826140⟩ ⟨-1710905195754688080, 1710823944632851440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t1 := traceStep (rowOf 12) steps 20 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710905195754688080, 1710823944632851440⟩ ⟨-2502476461066580880, 2502334341610308660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t2 := traceStep (rowOf 12) steps 20 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502476461066580880, 2502334341610308660⟩ ⟨-3507514633212143400, 3507275889236813820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t3 := traceStep (rowOf 12) steps 20 7022664 79559 96 0x4004004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee40040040040000142340040000102c40040000108c40040080000105f8000010f58008000011fa8008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507514633212143400, 3507275889236813820⟩ ⟨-4298808275864232900, 4298474427202230240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t4 := traceStep (rowOf 12) steps 20 7102223 62504 96 0x2c300105940040000106940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000130930800126b40040040040000131900115d40040000117340040000165900132f0010194004004004000013a840040040040000135000135435400121140040000122b40040000136900124e400400001269400400001197400 ⟨-4298808275864232900, 4298474427202230240⟩ ⟨-4999892129269675260, 4999449425093808720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t5 := traceStep (rowOf 12) steps 20 7164727 61521 96 0xc74004000013144004000010f340040000148100136a36a4004004004000014a00012510014a800107a4004004004000012602600012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed4004000012604004004004000012a82a70012b44004000012b32b20010254004000012f64004000012c3 ⟨-4999892129269675260, 4999449425093808720⟩ ⟨-5754747446399661360, 5754167975485217400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t6 := traceStep (rowOf 12) steps 20 7226248 17059 44 0x100100200300600c0190310620c518a00131731600104c20020020020000132232200132732700121d21c00137737740040000133b33b00134134100122e22d001 ⟨-5754747446399661360, 5754167975485217400⟩ ⟨-5974537137933485100, 5973903002856646200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done20 : PLift (Completed (rowOf 12) steps 20 6639697 7243307) :=
  ⟨finishTrace ⟨-1132192301214936780, 1132146623895826140⟩ (by decide +kernel)
    (Trail.add (Trail.add c20t0.down (Trail.add c20t1.down c20t2.down)) (Trail.add (Trail.add c20t3.down c20t4.down) (Trail.add c20t5.down c20t6.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t0 := traceStep (rowOf 14) steps 21 6639697 130127 91 0x8000016668008008008000017e68008008008000015a68000017238008008008008008008008000016d68000015db8008008008008000017c08008008000017998008008008008008008008008008008008008008000014e78008008008000012f6800800001702800800800800001414800800001230400200100080040020010008004002001001 ⟨-1132175700954599280, 1132129248390459060⟩ ⟨-1710902156892032580, 1710819887886566100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t1 := traceStep (rowOf 14) steps 21 6769824 129276 94 0x17188008000017a180080000102f8008008000011a18008008008008000010888000012088008008000011ba8008000010fb8000012338008000010a38008008008008008008000013f58008008008008008008000012578000015008008000012aa8000017108008008008008008000013608000012e88008008008000014248008008008000010d3800800 ⟨-1710902156892032580, 1710819887886566100⟩ ⟨-2502469165958599320, 2502331024926577740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t2 := traceStep (rowOf 14) steps 21 6899100 123564 96 0x8008008000014df0010bb80080080000143a8008000012438000014d78008000017ea8000012bf80000105680080000109b8008000016908008000011418008000013ab8000015e10015f180080080000126480080000144080080080080080000150080000168f0015418000017cb80080080080080000138e8008008008000017420016ad80000166c800800001795 ⟨-2502469165958599320, 2502331024926577740⟩ ⟨-3507511858205672100, 3507266342104518420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t3 := traceStep (rowOf 14) steps 21 7022664 78535 96 0x4004000012b44004000013970012d94004000012f840040000128c40040040040000134b4004000012a54004004004004004004004000013eb0013ee3ee40040040040000142340040000102c40040000108c40040080000105f8000010f54004008000011fa8008008000010ce80000146e0010ec8000012148008000015c68000011498000016168000014bd001009 ⟨-3507511858205672100, 3507266342104518420⟩ ⟨-4287813260188088820, 4287476980307057040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t4 := traceStep (rowOf 14) steps 21 7101199 64235 96 0x58600105940040000106940040000135440040000132b32b40040000139e40040000135b35b4004000013eb40040000110840040000161100126b40040040040000131900115d40040000117340040000132d32c00132f0010194004004004000013a84004004004000013500016a800121140040000122b40040000136900124e400400001269400400001197400400 ⟨-4287813260188088820, 4287476980307057040⟩ ⟨-5008189689250008240, 5007740869607502600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t5 := traceStep (rowOf 14) steps 21 7165434 62764 96 0x34100145b0010c74004000013144004000010f340040000148100136a36a4004004004000014a00012510014a800107a4004004004000014c00012620014ca0010f14004004004000014464004000012790014f600127c00148c4004000012860013a73a64004000014ed40040000126040040040040000154f0012b44004000015650010254004000012f6400400001 ⟨-5008189689250008240, 5007740869607502600⟩ ⟨-5779643602736369940, 5779068623102082420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t6 := traceStep (rowOf 14) steps 21 7228198 15109 38 0x100100200300600c0190310620c518a00131731600104c20020020020000132232200132732700143900137737740040000133b33b001341 ⟨-5779643602736369940, 5779068623102082420⟩ ⟨-5974553908063099380, 5973936807754338780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done21 : PLift (Completed (rowOf 14) steps 21 6639697 7243307) :=
  ⟨finishTrace ⟨-1132175700954599280, 1132129248390459060⟩ (by decide +kernel)
    (Trail.add (Trail.add c21t0.down (Trail.add c21t1.down c21t2.down)) (Trail.add (Trail.add c21t3.down c21t4.down) (Trail.add c21t5.down c21t6.down)))⟩
end
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to conclude the uniform inequality for all units of the prime modulus 23. -/

namespace Astra.P23
open Goldbach.PrimePilot Astra.Law Astra.Meter Astra.Final

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem all_rows : ∀ c<22, Completed (rowOf (Q23.g.residue c)) steps c 6639697 7243307 := by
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
  · exact done18.down
  · exact done19.down
  · exact done20.down
  · exact done21.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bound : ∀ a : ℕ, a<23 → a.Coprime 23 → ∀ x : ℕ, 10^11<x → x≤10^12 →
    |Abel.psi 23 a x - (x:ℝ)/↑(Nat.totient 23)|≤4*Real.sqrt x := by
  letI : NeZero plan23.q := ⟨by decide⟩
  exact finish_prime (s:=plan23) (g:=Q23.g) (f:=Q23.fast) (ρ:=Q23.rho) (E:=144)
    (first:=6639697) (limit:=7243307) aligns (by decide) Q23.correct Q23.uniform
    Q23.budget Q23.table_ok (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) steps ready all_rows

end Astra.P23
end
