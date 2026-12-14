import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms3P6
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows5
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells3P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells3P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells3P3

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P3
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 2 6631424 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At3 : PLift (load2 3 20 = reload 2 6631424 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 2 6631424 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At6 : PLift (load2 6 20 = reload 2 6631424 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At8 : PLift (load2 8 20 = reload 2 6631424 raw2 8 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At9 : PLift (load2 9 20 = reload 2 6631424 raw2 9 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 2 6631424 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At4 : PLift (load3 4 20 = reload 2 6631424 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 2 6631424 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 2 6631424 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
end Astra.P3

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P3
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan3 Q3.g := by
  refine ⟨?_,rfl,Q3.valid,Q3.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 1619 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 2 6631424 (shard 6631424 0 (series plan3 Q3.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=1619) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 2 6631424 (shard 6631424 0 (series plan3 Q3.g 1)) ∧
    fee1 0 = size 2 6631424 (shard 6631424 0 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 6631424 0 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 1619 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 2 6631424 (shard 6631424 1 (series plan3 Q3.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=1619) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 2 6631424 (shard 6631424 1 (series plan3 Q3.g 1)) ∧
    fee1 1 = size 2 6631424 (shard 6631424 1 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 6631424 1 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 1619 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 2 6631424 (shard 6631424 2 (series plan3 Q3.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=1619) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 2 6631424 (shard 6631424 2 (series plan3 Q3.g 1)) ∧
    fee1 2 = size 2 6631424 (shard 6631424 2 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 6631424 2 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 1619 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 2 6631424 (shard 6631424 3 (series plan3 Q3.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=1619) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 2 6631424 (shard 6631424 3 (series plan3 Q3.g 1)) ∧
    fee1 3 = size 2 6631424 (shard 6631424 3 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 6631424 3 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 1619 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 2 6631424 (shard 6631424 4 (series plan3 Q3.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=1619) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 2 6631424 (shard 6631424 4 (series plan3 Q3.g 1)) ∧
    fee1 4 = size 2 6631424 (shard 6631424 4 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 6631424 4 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 1619 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 2 6631424 (shard 6631424 5 (series plan3 Q3.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=1619) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 2 6631424 (shard 6631424 5 (series plan3 Q3.g 1)) ∧
    fee1 5 = size 2 6631424 (shard 6631424 5 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 6631424 5 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 1619 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 2 6631424 (shard 6631424 6 (series plan3 Q3.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=1619) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 2 6631424 (shard 6631424 6 (series plan3 Q3.g 1)) ∧
    fee1 6 = size 2 6631424 (shard 6631424 6 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 6631424 6 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 1619 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 2 6631424 (shard 6631424 7 (series plan3 Q3.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=1619) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 2 6631424 (shard 6631424 7 (series plan3 Q3.g 1)) ∧
    fee1 7 = size 2 6631424 (shard 6631424 7 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 6631424 7 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 1619 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 2 6631424 (shard 6631424 8 (series plan3 Q3.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=1619) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 2 6631424 (shard 6631424 8 (series plan3 Q3.g 1)) ∧
    fee1 8 = size 2 6631424 (shard 6631424 8 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 6631424 8 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 1619 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 2 6631424 (shard 6631424 9 (series plan3 Q3.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=1619) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 2 6631424 (shard 6631424 9 (series plan3 Q3.g 1)) ∧
    fee1 9 = size 2 6631424 (shard 6631424 9 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 6631424 9 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 1619 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 2 6631424 (shard 6631424 10 (series plan3 Q3.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=1619) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 2 6631424 (shard 6631424 10 (series plan3 Q3.g 1)) ∧
    fee1 10 = size 2 6631424 (shard 6631424 10 (series plan3 Q3.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 6631424 10 (series plan3 Q3.g 1))) (m:=6631424) (h:=2) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 6631424 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved10.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 2 6631424 13 (series plan3 Q3.g 1) load1 fee1 := by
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
  · have h := inventoryOutside aligns (m:=6631424) (i:=11) (by decide)
    exact ⟨(past 11 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=6631424) (i:=12) (by decide)
    exact ⟨(past 12 (by decide)).trans h.1,h.2⟩
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P3
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 2 6631424 7 (series plan3 Q3.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan3 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
  · intro i lt
    interval_cases i
    · exact price0.down
    · exact price1.down
    · exact price2.down
    · exact price3.down
    · exact price4.down
    · exact price5.down
    · exact price6.down
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P3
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
end Astra.P3
namespace Astra.P3
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 2 6631424 13 74683926 84341671 11 (series plan3 Q3.g 1) (series plan3 Q3.g 1) raw2 := by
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
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 2 6631424 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At2 : PLift (load2 2 20 = reload 2 6631424 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At4 : PLift (load2 4 20 = reload 2 6631424 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At7 : PLift (load2 7 20 = reload 2 6631424 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At10 : PLift (load2 10 20 = reload 2 6631424 raw2 10 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<11, load2 i 20 = reload 2 6631424 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact branchStamp2At2.down
  · exact joined2At3.down
  · exact branchStamp2At4.down
  · exact joined2At5.down
  · exact joined2At6.down
  · exact branchStamp2At7.down
  · exact joined2At8.down
  · exact joined2At9.down
  · exact branchStamp2At10.down
theorem available2 : Inventory 2 6631424 11 (series plan3 Q3.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 2 6631424 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P3
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 2 6631424 7 (series plan3 Q3.g 2) book2 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=0) (by decide) bill2C0.property ok2.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=1) (by decide) bill2C1.property ok2.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=2) (by decide) bill2C2.property ok2.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=3) (by decide) bill2C3.property ok2.down.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=4) (by decide) bill2C4.property ok2.down.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=5) (by decide) bill2C5.property ok2.down.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=6) (by decide) bill2C6.property ok2.down.2.2.2.2.2.2
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P3.Half3B1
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
end Astra.P3.Half3B1
namespace Astra.P3.Half3B0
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
noncomputable def ok10 : PLift (stored10.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P3.Half3B0
namespace Astra.P3
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 2 6631424 11 58908309 68566055 6
    (partField 6631424 6 false (series plan3 Q3.g 1)) (series plan3 Q3.g 2) Half3B0.raw := by
  have l : Inventory 2 6631424 11 (series plan3 Q3.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 2 6631424 11 (series plan3 Q3.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount false 6 initialValues)) (ys:=book2) (h:=2) (s:=6) Half3B0.stored6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg7) Half3B0.stored7.property Half3B0.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg8) Half3B0.stored8.property Half3B0.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg9) Half3B0.stored9.property Half3B0.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg10) Half3B0.stored10.property Half3B0.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 2 6631424 11 58908309 68566055 0
    (partField 6631424 6 true (series plan3 Q3.g 1)) (series plan3 Q3.g 2) Half3B1.raw := by
  have l : Inventory 2 6631424 11 (series plan3 Q3.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 2 6631424 11 (series plan3 Q3.g 2) load2 fee2 := inventoryShort available2 (by decide)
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
        (balanceID (xs:=(Astra.Split.sideAmount true 6 initialValues)) (ys:=book2) (h:=2) (s:=6) Half3B1.stored6.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg7) Half3B1.stored7.property Half3B1.ok7.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg8) Half3B1.stored8.property Half3B1.ok8.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg9) Half3B1.stored9.property Half3B1.ok9.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg10) Half3B1.stored10.property Half3B1.ok10.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 2 6631424 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At2 : PLift (load3 2 20 = reload 2 6631424 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 2 6631424 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<6, load3 i 20 = reload 2 6631424 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact branchStamp3At2.down
  · exact branchStamp3At3.down
  · exact joined3At4.down
  · exact joined3At5.down
theorem available3 : Inventory 2 6631424 6 (series plan3 Q3.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 2 6631424 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P3
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 2 6631424 3 (series plan3 Q3.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P3
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P3
namespace Astra.P3
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 2 6631424 6 27357075 37014823 0 (series plan3 Q3.g 2) (series plan3 Q3.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=2) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=2) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=2) (s:=2) z5R2.property)
    · exact Or.inl (accepted (r:=route5R3) z5R3.property pass5R3.down)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P3
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P3
namespace Astra.P3
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 2 6631424 4 11581458 21239207 0 (series plan3 Q3.g 3) (series plan3 Q3.g 3) raw6 := by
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
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P3
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P3
namespace Astra.P3
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 2 6631424 8 43132692 52790439 1 (series plan3 Q3.g 2) (series plan3 Q3.g 2) raw4 := by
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
        (balanceID (xs:=book2) (ys:=book2) (h:=2) (s:=1) z4R1.property)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=2) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=2) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=2) (s:=4) z4R4.property)
    · exact Or.inl (accepted (r:=route4R5) z4R5.property pass4R5.down)
    · exact Or.inl (accepted (r:=route4R6) z4R6.property pass4R6.down)
    · exact Or.inl (accepted (r:=route4R7) z4R7.property pass4R7.down)

theorem available4 : Inventory 2 6631424 1 (series plan3 Q3.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P3
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P3
namespace Astra.P3
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 2 6631424 1 0 5463591 0 (series plan3 Q3.g 3) (series plan3 Q3.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P3
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<11, heads 2 6631424 20 6631424 (load1 i 20)=initialValues i := by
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
theorem response1 : Responds 2 15775616 106235159 115892903 (series plan3 Q3.g 1) (steps 1) := by
  refine initialRows (n:=11) (m:=6631424) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan3 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 1*(15775616+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 2 31551232 106235158 115892903 (series plan3 Q3.g 2) (steps 2) := by
  have bits : ∀ s : Fin 13, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=106235158) (e:=115892903) (b:=31551232) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 2 47326848 106235157 115892903 (series plan3 Q3.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 11, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 11, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 2 (partField 6631424 6 false (series plan3 Q3.g 1)) (series plan3 Q3.g 2)) (a:=106235157) (e:=115892903) (b:=47326848) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 2 (partField 6631424 6 true (series plan3 Q3.g 1)) (series plan3 Q3.g 2)) (a:=106235157) (e:=115892903) (b:=47326848) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 6631424 6 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=106235157) (e:=115892903) (b:=47326848) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=106235157) (e:=115892903) (b:=47326848) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 2 63102464 106235156 115892903 (series plan3 Q3.g 4) (steps 4) := by
  have bits : ∀ s : Fin 8, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=106235156) (e:=115892903) (b:=63102464) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 2 78878080 106235155 115892903 (series plan3 Q3.g 5) (steps 5) := by
  have bits : ∀ s : Fin 6, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=106235155) (e:=115892903) (b:=78878080) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 2 94653696 106235154 115892903 (series plan3 Q3.g 6) (steps 6) := by
  have bits : ∀ s : Fin 4, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=106235154) (e:=115892903) (b:=94653696) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 2 110429312 106235153 115892903 (series plan3 Q3.g 7) (steps 7) := by
  have bits : ∀ s : Fin 1, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=106235153) (e:=115892903) (b:=110429312) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 2 (k*15775616) (106235160-k) 115892903 (series plan3 Q3.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P3
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨2,1,285,Q3.budget a,boundary⟩
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P3
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 106235160 130124 78 0x800800800001143800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001307800800800800800800800800800800800800800800800800800800800400200100080040020010008004002001001 ⟨-199262326998873755400, 199261788178413515100⟩ ⟨-204723653930925848880, 204723122116049744340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 106365284 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-204723653930925848880, 204723122116049744340⟩ ⟨-210278287159213395780, 210277759120748789820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 106496356 130980 67 0x800800800800800800800800800800800800800800800001769800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001039800800800800800800800800800800800 ⟨-210278287159213395780, 210277759120748789820⟩ ⟨-215906687340788436720, 215906121735850234500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 106627336 130683 65 0x80080080080080000167a800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-215906687340788436720, 215906121735850234500⟩ ⟨-221605947853377951360, 221605380310296506580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 106758019 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-221605947853377951360, 221605380310296506580⟩ ⟨-227419208726247411720, 227418586870886905200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t5 := traceStep (rowOf 1) steps 0 106889091 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-227419208726247411720, 227418586870886905200⟩ ⟨-233428618016422671780, 233427965336365990680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t6 := traceStep (rowOf 1) steps 0 107020163 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-233428618016422671780, 233427965336365990680⟩ ⟨-239640268849433121600, 239639621114080793340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t7 := traceStep (rowOf 1) steps 0 107151235 129444 65 0x8008008008008008008008008008008008008008008008008008008008008000011a3800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-239640268849433121600, 239639621114080793340⟩ ⟨-245946728733745759440, 245946075678397145520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t8 := traceStep (rowOf 1) steps 0 107280679 130066 65 0x800800800800800800800800800800800800800800800800800800800800800001411800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-245946728733745759440, 245946075678397145520⟩ ⟨-252391783459994801280, 252391118049653023980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t9 := traceStep (rowOf 1) steps 0 107410745 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-252391783459994801280, 252391118049653023980⟩ ⟨-259034893375214594400, 259034157819384685080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t10 := traceStep (rowOf 1) steps 0 107541817 129840 66 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008000015738008008008008008008008008008008008008008008008008008008008008008008008008008008008008000015bb800800800800800800 ⟨-259034893375214594400, 259034157819384685080⟩ ⟨-265700816630034637320, 265700068364111827740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t11 := traceStep (rowOf 1) steps 0 107671657 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-265700816630034637320, 265700068364111827740⟩ ⟨-272583937588747238160, 272583169114366247340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t12 := traceStep (rowOf 1) steps 0 107802729 129596 65 0x80080080080080080080080080080080080000123b800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-272583937588747238160, 272583169114366247340⟩ ⟨-279598486610489249280, 279597687808242467160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t13 := traceStep (rowOf 1) steps 0 107932325 129653 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001274800800800800800800800800800800800800800800800 ⟨-279598486610489249280, 279597687808242467160⟩ ⟨-286688775269872544100, 286687915042038714120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t14 := traceStep (rowOf 1) steps 0 108061978 130667 65 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000166a800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-286688775269872544100, 286687915042038714120⟩ ⟨-293995902649574564460, 293995025836563702840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t15 := traceStep (rowOf 1) steps 0 108192645 130681 65 0x800800800800800800800800800800800800800800800800800800800001678800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-293995902649574564460, 293995025836563702840⟩ ⟨-301466417434579354860, 301465526742079004760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t16 := traceStep (rowOf 1) steps 0 108323326 130357 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001534800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-301466417434579354860, 301465526742079004760⟩ ⟨-309041531496892184340, 309040579221315120060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t17 := traceStep (rowOf 1) steps 0 108453683 129618 65 0x800800800800800800800800800800800800800800800800800800800800800800800800001251800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-309041531496892184340, 309040579221315120060⟩ ⟨-316736246664374299560, 316735253480976156960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t18 := traceStep (rowOf 1) steps 0 108583301 130713 65 0x800800800800800800800800800800800800800800800800800800001698800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-316736246664374299560, 316735253480976156960⟩ ⟨-324661244086246461660, 324660244410384690780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t19 := traceStep (rowOf 1) steps 0 108714014 130572 65 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000160b800800800800 ⟨-324661244086246461660, 324660244410384690780⟩ ⟨-332671990904185124220, 332670933353088177540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t20 := traceStep (rowOf 1) steps 0 108844586 129299 65 0x800800800800800800800800800800800800001112800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-332671990904185124220, 332670933353088177540⟩ ⟨-340842660932936810340, 340841598082448272320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t21 := traceStep (rowOf 1) steps 0 108973885 129731 67 0x8008008008008008008008008008008008000010178008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000012aa800800800800800800800800800 ⟨-340842660932936810340, 340841598082448272320⟩ ⟨-349120560846275642760, 349119487234923715800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t22 := traceStep (rowOf 1) steps 0 109103616 130431 65 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000157e800800800800800800800800 ⟨-349120560846275642760, 349119487234923715800⟩ ⟨-357530640159748728960, 357529508596288526400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t23 := traceStep (rowOf 1) steps 0 109234047 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-357530640159748728960, 357529508596288526400⟩ ⟨-366252530645872129980, 366251345072447107140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t24 := traceStep (rowOf 1) steps 0 109365119 130902 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001755 ⟨-366252530645872129980, 366251345072447107140⟩ ⟨-375153239523150230100, 375151985103623020020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t25 := traceStep (rowOf 1) steps 0 109496021 129602 65 0x800800800800800800800800800800800800800001241800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-375153239523150230100, 375151985103623020020⟩ ⟨-384238682572475680320, 384237339560788327740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t26 := traceStep (rowOf 1) steps 0 109625623 129792 66 0x8008008008008008008008008008008008008008008008008008008008008008000017b7800800800800800800800800800800800800800800800800800001347800800800800800800800800800800800800800800800800800800800800800800800 ⟨-384238682572475680320, 384237339560788327740⟩ ⟨-393455789295807770280, 393454460510892907560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t27 := traceStep (rowOf 1) steps 0 109755415 129975 65 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000013b6800800800800800800800800800800800800800 ⟨-393455789295807770280, 393454460510892907560⟩ ⟨-402803770860360290400, 402802391815486202400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t28 := traceStep (rowOf 1) steps 0 109885390 129305 67 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000108880080080080080080080080080080080080080080080080080000108f800800 ⟨-402803770860360290400, 402802391815486202400⟩ ⟨-412218337138505021040, 412216871600760310140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t29 := traceStep (rowOf 1) steps 0 110014695 129564 65 0x80080080080080080080080080080080080080080080080080080080080080080080080000121b800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-412218337138505021040, 412216871600760310140⟩ ⟨-421891100044501332840, 421889657440682525640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t30 := traceStep (rowOf 1) steps 0 110144259 129802 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001309800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-421891100044501332840, 421889657440682525640⟩ ⟨-431776020524276723400, 431774482519321609920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t31 := traceStep (rowOf 1) steps 0 110274061 129969 67 0x80080080080080080080080080000119480080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000121b800800800800800800800800 ⟨-431776020524276723400, 431774482519321609920⟩ ⟨-441857492901423481680, 441855918871224417000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t32 := traceStep (rowOf 1) steps 0 110404030 129062 66 0x8008008008008008008008008008008008000016c880080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000115c800800800800800800 ⟨-441857492901423481680, 441855918871224417000⟩ ⟨-451984745703548198820, 451983136838579046540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t33 := traceStep (rowOf 1) steps 0 110533092 130842 67 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000014328008008008008008008008008008008008008008000012e6800800800800800800800800800800800800800800800800800 ⟨-451984745703548198820, 451983136838579046540⟩ ⟨-462368322622985667420, 462366651293716431360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t34 := traceStep (rowOf 1) steps 0 110663934 129266 65 0x8008008008008008008008008008008008008008008008008008008008008008008008000010f1800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-462368322622985667420, 462366651293716431360⟩ ⟨-472849979215721184420, 472848227536429783500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t35 := traceStep (rowOf 1) steps 0 110793200 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-472849979215721184420, 472848227536429783500⟩ ⟨-483769164958209802560, 483767374695556854420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t36 := traceStep (rowOf 1) steps 0 110924272 129496 68 0x8008008008008008008008008008008008008008008008000011058008008008008008008008008008008008008000014178008008008008008008008008008008008008008008008008008008008008008008008008008000014b9800800800800800800800 ⟨-483769164958209802560, 483767374695556854420⟩ ⟨-494751714672307407000, 494749885958914784940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t37 := traceStep (rowOf 1) steps 0 111053768 129038 65 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000100d800800800800800800800800800800 ⟨-494751714672307407000, 494749885958914784940⟩ ⟨-505823147750284874160, 505821237677977956000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t38 := traceStep (rowOf 1) steps 0 111182806 130064 65 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000140f800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-505823147750284874160, 505821237677977956000⟩ ⟨-517292188942943539020, 517290179177180289720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t39 := traceStep (rowOf 1) steps 0 111312870 130644 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001653800800800800800800800800 ⟨-517292188942943539020, 517290179177180289720⟩ ⟨-529048794841890661800, 529046738328241295400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t40 := traceStep (rowOf 1) steps 0 111443514 131066 68 0x8008008008008008008008008008008008008008008008008008008008008008008008000012b6800800800800800800800800800800800800800800800800800800800800800800800001628800800800800800800800800800800800001719800800800800 ⟨-529048794841890661800, 529046738328241295400⟩ ⟨-541008635245396082100, 541006514639966489100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t41 := traceStep (rowOf 1) steps 0 111574580 130364 67 0x800800800800800800800800001117800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001423800800800800800800800800800800 ⟨-541008635245396082100, 541006514639966489100⟩ ⟨-553099803878864804520, 553097558324441114880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t42 := traceStep (rowOf 1) steps 0 111704944 130853 67 0x8008008008008008000015738008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000011b0800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-553099803878864804520, 553097558324441114880⟩ ⟨-565459650785890243320, 565457319118707534960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t43 := traceStep (rowOf 1) steps 0 111835797 129713 66 0x8008008008008008008008008008008008008008008008000016ad800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001402800800800800800800800800800800800800800800800 ⟨-565459650785890243320, 565457319118707534960⟩ ⟨-577878367298251377120, 577876029890562985680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t44 := traceStep (rowOf 1) steps 0 111965510 129480 66 0x800800800800800800800800800800800800800800800800800001440800800800800800800800800800800800800800800800800800800800800001586800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-577878367298251377120, 577876029890562985680⟩ ⟨-590492817543571720680, 590490397809610569180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t45 := traceStep (rowOf 1) steps 0 112094990 129957 65 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000013a4800800800800800800800800800800800800800800800800800800800800800800800 ⟨-590492817543571720680, 590490397809610569180⟩ ⟨-603388710811909189860, 603386206150932146880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t46 := traceStep (rowOf 1) steps 0 112224947 129481 66 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000016048008008008008008008008008000013c3800800800800800800800800800 ⟨-603388710811909189860, 603386206150932146880⟩ ⟨-616464695997748835160, 616462072033538392200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t47 := traceStep (rowOf 1) steps 0 112354428 129677 70 0x80080080000149a8008008008008008008008008008008008008008008008008008000011788008008008008008008008008008008008008008008008008008008008008008008008008008008008000013d980080080080080080080080080000109e800800800800 ⟨-616464695997748835160, 616462072033538392200⟩ ⟨-629724407773277397420, 629721686105200008180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t48 := traceStep (rowOf 1) steps 0 112484105 130500 67 0x80080080000115880080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000146a800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-629724407773277397420, 629721686105200008180⟩ ⟨-643242764510095597680, 643239919528025126160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t49 := traceStep (rowOf 1) steps 0 112614605 129702 67 0x8008008008008008008008008008008008008008008008008008008008008008000014f08008008008008008008008008008008008008008008008008000016ec8008008008008008008008000016c7800800800800800800800800800800800800800800 ⟨-643242764510095597680, 643239919528025126160⟩ ⟨-656800426969722916860, 656797492999045420680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t50 := traceStep (rowOf 1) steps 0 112744307 130831 66 0x175f8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000017ae800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-656800426969722916860, 656797492999045420680⟩ ⟨-670744021764262661460, 670741037509994995740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t51 := traceStep (rowOf 1) steps 0 112875138 130770 67 0x8008008008008008008008008008008008008008000010cb800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001605800800800800800800800800800800800800800800800800 ⟨-670744021764262661460, 670741037509994995740⟩ ⟨-684890292986102135940, 684887165920503688800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t52 := traceStep (rowOf 1) steps 0 113005908 130327 67 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000012468008008008008008008008008008008008008008008008008008008008008008008008000012cf800800 ⟨-684890292986102135940, 684887165920503688800⟩ ⟨-699185838191186949960, 699182627396971991280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t53 := traceStep (rowOf 1) steps 0 113136235 130190 66 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000016c58008008008008008008000015c7800800800800800800800800800800 ⟨-699185838191186949960, 699182627396971991280⟩ ⟨-713733302103560557140, 713729952104883142380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t54 := traceStep (rowOf 1) steps 0 113266425 130843 67 0x8008008008008008008008008008008008008008008008008000014b4800800800800800800800800800800800800800800800800800800800800800800001265800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-713733302103560557140, 713729952104883142380⟩ ⟨-728703602057577643560, 728700046849097113140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t55 := traceStep (rowOf 1) steps 0 113397268 130572 68 0x15ae80080080080080080080080080080080080080080080080080080080080080000178a8008008008008008008008008008008008008008008008008008008008008000010d1800800800800800800800800800800800800800800800800800800800800 ⟨-728703602057577643560, 728700046849097113140⟩ ⟨-743917134627746482620, 743913487262559162780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t56 := traceStep (rowOf 1) steps 0 113527840 130629 69 0x118380080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000134380080080080080080080080080080080080080080080080080080080080080000117c800800800800800800800 ⟨-743917134627746482620, 743913487262559162780⟩ ⟨-759281498268495266400, 759277813645395093420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t57 := traceStep (rowOf 1) steps 0 113658469 129581 67 0x80080080080080080080080080080080080080080080000169c8008008008008008000014f080080080080080080080080080080080080080080080080080080080080000169e800800800800800800800800800800800800800800800800800800800800 ⟨-759281498268495266400, 759277813645395093420⟩ ⟨-774733263518325873720, 774729366295107084120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t58 := traceStep (rowOf 1) steps 0 113788050 129919 70 0x80080080080080080080080080080080080080080080080080080000150580080080080080080000128f8008008008008008008008008008008008008000011278008008008008008008008008008008008008008008008008008008008000012c0800800800800800 ⟨-774733263518325873720, 774729366295107084120⟩ ⟨-790321572081467747160, 790317619852973584260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t59 := traceStep (rowOf 1) steps 0 113917969 130877 69 0x80080080080000130980080080080080080000119d800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001294800800800800800800800800800800800800800800800800800800800800800 ⟨-790321572081467747160, 790317619852973584260⟩ ⟨-806260039751585722380, 806255854006085307300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t60 := traceStep (rowOf 1) steps 0 114048846 130137 69 0x8008008008008008008008008008008000011a58008008008008008000015da80080080080080080080080080080080080080080080080080080000173c80080080080080080080080080080080080080080080080080080000159a800800800800800800800800 ⟨-806260039751585722380, 806255854006085307300⟩ ⟨-822212759287842994680, 822208539382389232920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t61 := traceStep (rowOf 1) steps 0 114178983 129134 68 0x8008008008008008008000010908008008008008008008008008008008008008008008008008008000011168008008008008008008008008008008008000016c5800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-822212759287842994680, 822208539382389232920⟩ ⟨-838228045435324353600, 838223644894059499320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t62 := traceStep (rowOf 1) steps 0 114308117 129586 66 0x8008008008008008008008008008008008008008008008008000013678008008008008008008008008008008008008008008008008008008008008008008008008008008008008000016c9800800800800800800800800800800800800800800800800 ⟨-838228045435324353600, 838223644894059499320⟩ ⟨-854524138962971108520, 854519481547344802560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t63 := traceStep (rowOf 1) steps 0 114437703 130223 68 0x80080080080080080000154a8008008008008008008008008008008008008008008008008008008008008008000015778008008008008008008008008008008008008008008008008008008008008008008008008008008008000011eb800800800800800800 ⟨-854524138962971108520, 854519481547344802560⟩ ⟨-871188571055416815180, 871183827620682331140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t64 := traceStep (rowOf 1) steps 0 114567926 130084 69 0x8008008000017778008008008008008008008008008008008008008008008008008008008008000010708008008008008008008008008008008000015908008008008008008008008008008008008008008008008000016a9800800800800800800800800800800 ⟨-871188571055416815180, 871183827620682331140⟩ ⟨-888029497186447409220, 888024550091973997500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t65 := traceStep (rowOf 1) steps 0 114698010 129295 69 0x8008008008008008008000014ff80080080080080080080080080080000135580080080080080080080080080080080080080080080080080080080080080000165880080080080080080080080080080000125f800800800800800800800800800800800800800 ⟨-888029497186447409220, 888024550091973997500⟩ ⟨-904903419305179539000, 904898392666314923520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t66 := traceStep (rowOf 1) steps 0 114827305 130292 66 0x8008008008008008008008000016de800800800800800800800800800800800800800800800800800800800800800800800800800001614800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-904903419305179539000, 904898392666314923520⟩ ⟨-922170522147207142740, 922165252000994299620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t67 := traceStep (rowOf 1) steps 0 114957597 130547 70 0x8008008008008008000017dc8008008008000010c88008008008008008008008008008008008008008008008008008008008008008008008008000010748008008008008000014d7800800800800800800800800800800800800800800800800800800800800800800 ⟨-922170522147207142740, 922165252000994299620⟩ ⟨-939750872432523697140, 939745432275395055660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t68 := traceStep (rowOf 1) steps 0 115088144 129912 67 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000147380080080080080080080080080080080080080080080080080080080080080080080080000179380080080080000176f800800800 ⟨-939750872432523697140, 939745432275395055660⟩ ⟨-957314304683125000920, 957308670421829601540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t69 := traceStep (rowOf 1) steps 0 115218056 130496 70 0x8008008000017a780080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000141d8008008008008008008008008000016308008008008000014a6800800800800800800800800800001721800800800 ⟨-957314304683125000920, 957308670421829601540⟩ ⟨-975141000502779145560, 975135098837765192040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t70 := traceStep (rowOf 1) steps 0 115348552 129475 68 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000120d80080080080080080080080080000152680080080080000128d800800800800800800 ⟨-975141000502779145560, 975135098837765192040⟩ ⟨-992952315898067668500, 992946307379421785880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t71 := traceStep (rowOf 1) steps 0 115478027 130556 70 0x80080080080080080080080080080080080000115080080080080080080080080080080080080080080080080080080080080080080000173f800800800800800800800800800800800800800800800800800001018800800800800800800800800800001551800800 ⟨-992952315898067668500, 992946307379421785880⟩ ⟨-1011182869868728341960, 1011176576865504871920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t72 := traceStep (rowOf 1) steps 0 115608583 129509 69 0x80080080080080080080080080080080080080080080080080080080080080080080000177a8008008008008008008008008008008008000010228008008008008008008008008008008008008000015ca80080080080080080080080000147b800800800800800 ⟨-1011182869868728341960, 1011176576865504871920⟩ ⟨-1029431818662655627380, 1029425359438875003780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t73 := traceStep (rowOf 1) steps 0 115738092 129179 70 0x8008008008008008000014cb80080080080080080080080080080080080080080080080000144f8008008008008008008008008008008008000014ec8008008008008008008008008008008008000013a18008008008008008008008000016ef800800800800800800 ⟨-1029431818662655627380, 1029425359438875003780⟩ ⟨-1047809483219737489860, 1047802713379369744020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t74 := traceStep (rowOf 1) steps 0 115867271 25632 24 0x100100100200500a01402704e09d8008008008008008000012e5800800800800800800 ⟨-1047809483219737489860, 1047802713379369744020⟩ ⟨-1051468062924552753900, 1051461329413233582060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 106235160 115892903) :=
  ⟨finishTrace ⟨-199262326998873755400, 199261788178413515100⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add (Trail.add (Trail.add c0t0.down c0t1.down) (Trail.add c0t2.down c0t3.down)) (Trail.add (Trail.add c0t4.down c0t5.down) (Trail.add c0t6.down (Trail.add c0t7.down c0t8.down)))) (Trail.add (Trail.add (Trail.add c0t9.down c0t10.down) (Trail.add c0t11.down c0t12.down)) (Trail.add (Trail.add c0t13.down c0t14.down) (Trail.add c0t15.down (Trail.add c0t16.down c0t17.down))))) (Trail.add (Trail.add (Trail.add (Trail.add c0t18.down c0t19.down) (Trail.add c0t20.down c0t21.down)) (Trail.add (Trail.add c0t22.down c0t23.down) (Trail.add c0t24.down (Trail.add c0t25.down c0t26.down)))) (Trail.add (Trail.add (Trail.add c0t27.down c0t28.down) (Trail.add c0t29.down (Trail.add c0t30.down c0t31.down))) (Trail.add (Trail.add c0t32.down c0t33.down) (Trail.add c0t34.down (Trail.add c0t35.down c0t36.down)))))) (Trail.add (Trail.add (Trail.add (Trail.add (Trail.add c0t37.down c0t38.down) (Trail.add c0t39.down c0t40.down)) (Trail.add (Trail.add c0t41.down c0t42.down) (Trail.add c0t43.down (Trail.add c0t44.down c0t45.down)))) (Trail.add (Trail.add (Trail.add c0t46.down c0t47.down) (Trail.add c0t48.down (Trail.add c0t49.down c0t50.down))) (Trail.add (Trail.add c0t51.down c0t52.down) (Trail.add c0t53.down (Trail.add c0t54.down c0t55.down))))) (Trail.add (Trail.add (Trail.add (Trail.add c0t56.down c0t57.down) (Trail.add c0t58.down c0t59.down)) (Trail.add (Trail.add c0t60.down c0t61.down) (Trail.add c0t62.down (Trail.add c0t63.down c0t64.down)))) (Trail.add (Trail.add (Trail.add c0t65.down c0t66.down) (Trail.add c0t67.down (Trail.add c0t68.down c0t69.down))) (Trail.add (Trail.add c0t70.down c0t71.down) (Trail.add c0t72.down (Trail.add c0t73.down c0t74.down)))))))⟩
end
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P3
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 2) steps 1 106235160 130124 78 0x800800800001143800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001307800800800800800800800800800800800800800800800800800800800400200100080040020010008004002001001 ⟨-199262139820643765040, 199261634241183499440⟩ ⟨-204723734020432483500, 204723201714146454780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 2) steps 1 106365284 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-204723734020432483500, 204723201714146454780⟩ ⟨-210278162535838181400, 210277609583648402880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 2) steps 1 106496356 130980 67 0x800800800800800800800800800800800800800800800001769800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001039800800800800800800800800800800800 ⟨-210278162535838181400, 210277609583648402880⟩ ⟨-215906713823645049240, 215906146785620318160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 2) steps 1 106627336 130683 65 0x80080080080080000167a800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-215906713823645049240, 215906146785620318160⟩ ⟨-221606185944512830020, 221605587104224208760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 2) steps 1 106758019 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-221606185944512830020, 221605587104224208760⟩ ⟨-227419629359054770680, 227419022767470321480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 2) steps 1 106889091 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-227419629359054770680, 227419022767470321480⟩ ⟨-233429052300187692900, 233428401597833271480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t6 := traceStep (rowOf 2) steps 1 107020163 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-233429052300187692900, 233428401597833271480⟩ ⟨-239640578337987216180, 239639907335823967980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t7 := traceStep (rowOf 2) steps 1 107151235 129444 65 0x8008008008008008008008008008008008008008008008008008008008008000011a3800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-239640578337987216180, 239639907335823967980⟩ ⟨-245946869611497040140, 245946192269906997540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t8 := traceStep (rowOf 2) steps 1 107280679 130066 65 0x800800800800800800800800800800800800800800800800800800800800800001411800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-245946869611497040140, 245946192269906997540⟩ ⟨-252391887278760914580, 252391152756057737520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t9 := traceStep (rowOf 2) steps 1 107410745 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-252391887278760914580, 252391152756057737520⟩ ⟨-259035017630032770840, 259034263600642902960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t10 := traceStep (rowOf 2) steps 1 107541817 129840 66 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008000015738008008008008008008008008008008008008008008008008008008008008008008008008008008008008000015bb800800800800800800 ⟨-259035017630032770840, 259034263600642902960⟩ ⟨-265700739246574132200, 265699975017260881020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t11 := traceStep (rowOf 2) steps 1 107671657 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-265700739246574132200, 265699975017260881020⟩ ⟨-272584300590246178380, 272583546649796681880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t12 := traceStep (rowOf 2) steps 1 107802729 129596 65 0x80080080080080080080080080080080080000123b800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-272584300590246178380, 272583546649796681880⟩ ⟨-279599081870926033860, 279598240185023410980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t13 := traceStep (rowOf 2) steps 1 107932325 129653 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001274800800800800800800800800800800800800800800800 ⟨-279599081870926033860, 279598240185023410980⟩ ⟨-286688661327296274480, 286687860872886756780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t14 := traceStep (rowOf 2) steps 1 108061978 130667 65 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000166a800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-286688661327296274480, 286687860872886756780⟩ ⟨-293995603469897104860, 293994747059865445440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t15 := traceStep (rowOf 2) steps 1 108192645 130681 65 0x800800800800800800800800800800800800800800800800800800800001678800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-293995603469897104860, 293994747059865445440⟩ ⟨-301466208230847805740, 301465315127099345460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t16 := traceStep (rowOf 2) steps 1 108323326 130357 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001534800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-301466208230847805740, 301465315127099345460⟩ ⟨-309041131514513106240, 309040203198546964620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t17 := traceStep (rowOf 2) steps 1 108453683 129618 65 0x800800800800800800800800800800800800800800800800800800800800800800800800001251800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-309041131514513106240, 309040203198546964620⟩ ⟨-316736019369871274040, 316735060481450223480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t18 := traceStep (rowOf 2) steps 1 108583301 130713 65 0x800800800800800800800800800800800800800800800800800800001698800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-316736019369871274040, 316735060481450223480⟩ ⟨-324661273314387208920, 324660299710299980700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t19 := traceStep (rowOf 2) steps 1 108714014 130572 65 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000160b800800800800 ⟨-324661273314387208920, 324660299710299980700⟩ ⟨-332671783660795293540, 332670776578775742660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t20 := traceStep (rowOf 2) steps 1 108844586 129299 65 0x800800800800800800800800800800800800001112800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-332671783660795293540, 332670776578775742660⟩ ⟨-340842134132672325300, 340841060617987293000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t21 := traceStep (rowOf 2) steps 1 108973885 129731 67 0x8008008008008008008008008008008008000010178008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000012aa800800800800800800800800800 ⟨-340842134132672325300, 340841060617987293000⟩ ⟨-349120519752852734460, 349119420846951847680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t22 := traceStep (rowOf 2) steps 1 109103616 130431 65 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000157e800800800800800800800800 ⟨-349120519752852734460, 349119420846951847680⟩ ⟨-357530948486556888960, 357529829814865911840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t23 := traceStep (rowOf 2) steps 1 109234047 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-357530948486556888960, 357529829814865911840⟩ ⟨-366252773396130468540, 366251614647775965780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t24 := traceStep (rowOf 2) steps 1 109365119 130902 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001755 ⟨-366252773396130468540, 366251614647775965780⟩ ⟨-375153174901754345880, 375151973046850604640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t25 := traceStep (rowOf 2) steps 1 109496021 129602 65 0x800800800800800800800800800800800800800001241800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-375153174901754345880, 375151973046850604640⟩ ⟨-384238522258143443940, 384237290485791408120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t26 := traceStep (rowOf 2) steps 1 109625623 129792 66 0x8008008008008008008008008008008008008008008008008008008008008008000017b7800800800800800800800800800800800800800800800800800001347800800800800800800800800800800800800800800800800800800800800800800800 ⟨-384238522258143443940, 384237290485791408120⟩ ⟨-393455869695107818620, 393454601574203413860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t27 := traceStep (rowOf 2) steps 1 109755415 129975 65 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000013b6800800800800800800800800800800800800800 ⟨-393455869695107818620, 393454601574203413860⟩ ⟨-402803777000487757020, 402802420893102574260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t28 := traceStep (rowOf 2) steps 1 109885390 129305 67 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000108880080080080080080080080080080080080080080080080080000108f800800 ⟨-402803777000487757020, 402802420893102574260⟩ ⟨-412218024203771663220, 412216610509377107280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t29 := traceStep (rowOf 2) steps 1 110014695 129564 65 0x80080080080080080080080080080080080080080080080080080080080080080080080000121b800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-412218024203771663220, 412216610509377107280⟩ ⟨-421891422013047797580, 421889957898012584400⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t30 := traceStep (rowOf 2) steps 1 110144259 129802 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001309800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-421891422013047797580, 421889957898012584400⟩ ⟨-431776153956231638400, 431774665369527482520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t31 := traceStep (rowOf 2) steps 1 110274061 129969 67 0x80080080080080080080080080000119480080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000121b800800800800800800800800 ⟨-431776153956231638400, 431774665369527482520⟩ ⟨-441857870715153186840, 441856319846610321660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t32 := traceStep (rowOf 2) steps 1 110404030 129062 66 0x8008008008008008008008008008008008000016c880080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000115c800800800800800800 ⟨-441857870715153186840, 441856319846610321660⟩ ⟨-451984797434999942400, 451983244046649732480⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t33 := traceStep (rowOf 2) steps 1 110533092 130842 67 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000014328008008008008008008008008008008008008008000012e6800800800800800800800800800800800800800800800800800 ⟨-451984797434999942400, 451983244046649732480⟩ ⟨-462368695976592869100, 462367037289529318800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t34 := traceStep (rowOf 2) steps 1 110663934 129266 65 0x8008008008008008008008008008008008008008008008008008008008008008008008000010f1800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-462368695976592869100, 462367037289529318800⟩ ⟨-472850311963138333560, 472848539343953775240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t35 := traceStep (rowOf 2) steps 1 110793200 131072 64 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-472850311963138333560, 472848539343953775240⟩ ⟨-483768897215173736460, 483767036930450434980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t36 := traceStep (rowOf 2) steps 1 110924272 129496 68 0x8008008008008008008008008008008008008008008008000011058008008008008008008008008008008008008000014178008008008008008008008008008008008008008008008008008008008008008008008008008000014b9800800800800800800800 ⟨-483768897215173736460, 483767036930450434980⟩ ⟨-494751624994014270960, 494749771233568517520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t37 := traceStep (rowOf 2) steps 1 111053768 129038 65 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000100d800800800800800800800800800800 ⟨-494751624994014270960, 494749771233568517520⟩ ⟨-505822516035300368100, 505820605636154464320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t38 := traceStep (rowOf 2) steps 1 111182806 130064 65 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080000140f800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-505822516035300368100, 505820605636154464320⟩ ⟨-517292183348499022380, 517290225476789785860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t39 := traceStep (rowOf 2) steps 1 111312870 130644 65 0x800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001653800800800800800800800800 ⟨-517292183348499022380, 517290225476789785860⟩ ⟨-529048822111066694640, 529046844512760234780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t40 := traceStep (rowOf 2) steps 1 111443514 131066 68 0x8008008008008008008008008008008008008008008008008008008008008008008008000012b6800800800800800800800800800800800800800800800800800800800800800800800001628800800800800800800800800800800800001719800800800800 ⟨-529048822111066694640, 529046844512760234780⟩ ⟨-541008417222115884300, 541006299194091884580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t41 := traceStep (rowOf 2) steps 1 111574580 130364 67 0x800800800800800800800800001117800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001423800800800800800800800800800800 ⟨-541008417222115884300, 541006299194091884580⟩ ⟨-553100493996803821320, 553098259983656267160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t42 := traceStep (rowOf 2) steps 1 111704944 130853 67 0x8008008008008008000015738008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000011b0800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-553100493996803821320, 553098259983656267160⟩ ⟨-565459994271975434520, 565457673643005964380⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t43 := traceStep (rowOf 2) steps 1 111835797 129713 66 0x8008008008008008008008008008008008008008008008000016ad800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001402800800800800800800800800800800800800800800800 ⟨-565459994271975434520, 565457673643005964380⟩ ⟨-577878716124172700160, 577876324449034082640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t44 := traceStep (rowOf 2) steps 1 111965510 129480 66 0x800800800800800800800800800800800800800800800800800001440800800800800800800800800800800800800800800800800800800800800001586800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-577878716124172700160, 577876324449034082640⟩ ⟨-590492923741045835160, 590490440590415315160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t45 := traceStep (rowOf 2) steps 1 112094990 129957 65 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000013a4800800800800800800800800800800800800800800800800800800800800800800800 ⟨-590492923741045835160, 590490440590415315160⟩ ⟨-603388735863017162100, 603386176243299050700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t46 := traceStep (rowOf 2) steps 1 112224947 129481 66 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000016048008008008008008008008008000013c3800800800800800800800800800 ⟨-603388735863017162100, 603386176243299050700⟩ ⟨-616463918184165241680, 616461256374456135720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t47 := traceStep (rowOf 2) steps 1 112354428 129677 70 0x80080080000149a8008008008008008008008008008008008008008008008008008000011788008008008008008008008008008008008008008008008008008008008008008008008008008008008000013d980080080080080080080080080000109e800800800800 ⟨-616463918184165241680, 616461256374456135720⟩ ⟨-629724247355415903600, 629721548694828239160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t48 := traceStep (rowOf 2) steps 1 112484105 130500 67 0x80080080000115880080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000146a800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-629724247355415903600, 629721548694828239160⟩ ⟨-643241979404418481920, 643239160530899408700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t49 := traceStep (rowOf 2) steps 1 112614605 129702 67 0x8008008008008008008008008008008008008008008008008008008008008008000014f08008008008008008008008008008008008008008008008008000016ec8008008008008008008008000016c7800800800800800800800800800800800800800800 ⟨-643241979404418481920, 643239160530899408700⟩ ⟨-656800433114520375240, 656797440189932329260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t50 := traceStep (rowOf 2) steps 1 112744307 130831 66 0x175f8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000017ae800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-656800433114520375240, 656797440189932329260⟩ ⟨-670743352989877247640, 670740379117795204260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t51 := traceStep (rowOf 2) steps 1 112875138 130770 67 0x8008008008008008008008008008008008008008000010cb800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001605800800800800800800800800800800800800800800800800 ⟨-670743352989877247640, 670740379117795204260⟩ ⟨-684889938276825256080, 684886799630417070120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t52 := traceStep (rowOf 2) steps 1 113005908 130327 67 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000012468008008008008008008008008008008008008008008008008008008008008008008008000012cf800800 ⟨-684889938276825256080, 684886799630417070120⟩ ⟨-699185277530712675780, 699182059038656034240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t53 := traceStep (rowOf 2) steps 1 113136235 130190 66 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000016c58008008008008008008000015c7800800800800800800800800800800 ⟨-699185277530712675780, 699182059038656034240⟩ ⟨-713733112295021624820, 713729784893124070680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t54 := traceStep (rowOf 2) steps 1 113266425 130843 67 0x8008008008008008008008008008008008008008008008008000014b4800800800800800800800800800800800800800800800800800800800800800800001265800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-713733112295021624820, 713729784893124070680⟩ ⟨-728703665729355783600, 728700218538592297620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t55 := traceStep (rowOf 2) steps 1 113397268 130572 68 0x15ae80080080080080080080080080080080080080080080080080080080080080000178a8008008008008008008008008008008008008008008008008008008008008000010d1800800800800800800800800800800800800800800800800800800800800 ⟨-728703665729355783600, 728700218538592297620⟩ ⟨-743917716332508401460, 743914113597357268020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t56 := traceStep (rowOf 2) steps 1 113527840 130629 69 0x118380080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000134380080080080080080080080080080080080080080080080080080080080080000117c800800800800800800800 ⟨-743917716332508401460, 743914113597357268020⟩ ⟨-759282050118369520260, 759278386069706270880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t57 := traceStep (rowOf 2) steps 1 113658469 129581 67 0x80080080080080080080080080080080080080080080000169c8008008008008008000014f080080080080080080080080080080080080080080080080080080080080000169e800800800800800800800800800800800800800800800800800800800800 ⟨-759282050118369520260, 759278386069706270880⟩ ⟨-774734452870060202940, 774730643056501668600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t58 := traceStep (rowOf 2) steps 1 113788050 129919 70 0x80080080080080080080080080080080080080080080080080080000150580080080080080080000128f8008008008008008008008008008008008008000011278008008008008008008008008008008008008008008008008008008008000012c0800800800800800 ⟨-774734452870060202940, 774730643056501668600⟩ ⟨-790321991027503837560, 790317991240492987440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t59 := traceStep (rowOf 2) steps 1 113917969 130877 69 0x80080080080000130980080080080080080000119d800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800800001294800800800800800800800800800800800800800800800800800800800800800 ⟨-790321991027503837560, 790317991240492987440⟩ ⟨-806260280549318668500, 806256108024300568320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t60 := traceStep (rowOf 2) steps 1 114048846 130137 69 0x8008008008008008008008008008008000011a58008008008008008000015da80080080080080080080080080080080080080080080080080080000173c80080080080080080080080080080080080080080080080080080000159a800800800800800800800800 ⟨-806260280549318668500, 806256108024300568320⟩ ⟨-822213291758027044260, 822208952252390802120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t61 := traceStep (rowOf 2) steps 1 114178983 129134 68 0x8008008008008008008000010908008008008008008008008008008008008008008008008008008000011168008008008008008008008008008008008000016c5800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-822213291758027044260, 822208952252390802120⟩ ⟨-838227654755131955160, 838223131021684255260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t62 := traceStep (rowOf 2) steps 1 114308117 129586 66 0x8008008008008008008008008008008008008008008008008000013678008008008008008008008008008008008008008008008008008008008008008008008008008008008008000016c9800800800800800800800800800800800800800800800800 ⟨-838227654755131955160, 838223131021684255260⟩ ⟨-854524294623921798240, 854519815284899515080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t63 := traceStep (rowOf 2) steps 1 114437703 130223 68 0x80080080080080080000154a8008008008008008008008008008008008008008008008008008008008008008000015778008008008008008008008008008008008008008008008008008008008008008008008008008008008000011eb800800800800800800 ⟨-854524294623921798240, 854519815284899515080⟩ ⟨-871188878017523259180, 871184091035422944780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t64 := traceStep (rowOf 2) steps 1 114567926 130084 69 0x8008008000017778008008008008008008008008008008008008008008008008008008008008000010708008008008008008008008008008008000015908008008008008008008008008008008008008008008008000016a9800800800800800800800800800800 ⟨-871188878017523259180, 871184091035422944780⟩ ⟨-888029657907817906740, 888024776039930768820⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t65 := traceStep (rowOf 2) steps 1 114698010 129295 69 0x8008008008008008008000014ff80080080080080080080080080080000135580080080080080080080080080080080080080080080080080080080080080000165880080080080080080080080080080000125f800800800800800800800800800800800800800 ⟨-888029657907817906740, 888024776039930768820⟩ ⟨-904903970094928810020, 904898968003862355300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t66 := traceStep (rowOf 2) steps 1 114827305 130292 66 0x8008008008008008008008000016de800800800800800800800800800800800800800800800800800800800800800800800800800001614800800800800800800800800800800800800800800800800800800800800800800800800800800800800800 ⟨-904903970094928810020, 904898968003862355300⟩ ⟨-922170197901362001060, 922164875755274695740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t67 := traceStep (rowOf 2) steps 1 114957597 130547 70 0x8008008008008008000017dc8008008008000010c88008008008008008008008008008008008008008008008008008008008008008008008008000010748008008008008000014d7800800800800800800800800800800800800800800800800800800800800800800 ⟨-922170197901362001060, 922164875755274695740⟩ ⟨-939750063016630759740, 939744654761918061840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t68 := traceStep (rowOf 2) steps 1 115088144 129912 67 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000147380080080080080080080080080080080080080080080080080080080080080080080080000179380080080080000176f800800800 ⟨-939750063016630759740, 939744654761918061840⟩ ⟨-957313514501814803760, 957307790014508621220⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t69 := traceStep (rowOf 2) steps 1 115218056 130496 70 0x8008008000017a780080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000141d8008008008008008008008008000016308008008008000014a6800800800800800800800800800001721800800800 ⟨-957313514501814803760, 957307790014508621220⟩ ⟨-975140341616879723040, 975134471006039926680⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t70 := traceStep (rowOf 2) steps 1 115348552 129475 68 0x80080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080080000120d80080080080080080080080080000152680080080080000128d800800800800800800 ⟨-975140341616879723040, 975134471006039926680⟩ ⟨-992952002704666998000, 992945836170529056060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t71 := traceStep (rowOf 2) steps 1 115478027 130556 70 0x80080080080080080080080080080080080000115080080080080080080080080080080080080080080080080080080080080080080000173f800800800800800800800800800800800800800800800800800001018800800800800800800800800800001551800800 ⟨-992952002704666998000, 992945836170529056060⟩ ⟨-1011182639965224931260, 1011176392555610929620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t72 := traceStep (rowOf 2) steps 1 115608583 129509 69 0x80080080080080080080080080080080080080080080080080080080080080080080000177a8008008008008008008008008008008008000010228008008008008008008008008008008008008000015ca80080080080080080080080000147b800800800800800 ⟨-1011182639965224931260, 1011176392555610929620⟩ ⟨-1029431363568042505140, 1029424910663472303540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t73 := traceStep (rowOf 2) steps 1 115738092 129179 70 0x8008008008008008000014cb80080080080080080080080080080080080080080080080000144f8008008008008008008008008008008008000014ec8008008008008008008008008008008008000013a18008008008008008008008000016ef800800800800800800 ⟨-1029431363568042505140, 1029424910663472303540⟩ ⟨-1047809123177625687900, 1047802199217589343640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t74 := traceStep (rowOf 2) steps 1 115867271 25632 24 0x100100100200500a01402704e09d8008008008008008000012e5800800800800800800 ⟨-1047809123177625687900, 1047802199217589343640⟩ ⟨-1051467814701305071140, 1051461005354357813040⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 2) steps 1 106235160 115892903) :=
  ⟨finishTrace ⟨-199262139820643765040, 199261634241183499440⟩ (by decide +kernel)
    (Trail.add (Trail.add (Trail.add (Trail.add (Trail.add (Trail.add c1t0.down c1t1.down) (Trail.add c1t2.down c1t3.down)) (Trail.add (Trail.add c1t4.down c1t5.down) (Trail.add c1t6.down (Trail.add c1t7.down c1t8.down)))) (Trail.add (Trail.add (Trail.add c1t9.down c1t10.down) (Trail.add c1t11.down c1t12.down)) (Trail.add (Trail.add c1t13.down c1t14.down) (Trail.add c1t15.down (Trail.add c1t16.down c1t17.down))))) (Trail.add (Trail.add (Trail.add (Trail.add c1t18.down c1t19.down) (Trail.add c1t20.down c1t21.down)) (Trail.add (Trail.add c1t22.down c1t23.down) (Trail.add c1t24.down (Trail.add c1t25.down c1t26.down)))) (Trail.add (Trail.add (Trail.add c1t27.down c1t28.down) (Trail.add c1t29.down (Trail.add c1t30.down c1t31.down))) (Trail.add (Trail.add c1t32.down c1t33.down) (Trail.add c1t34.down (Trail.add c1t35.down c1t36.down)))))) (Trail.add (Trail.add (Trail.add (Trail.add (Trail.add c1t37.down c1t38.down) (Trail.add c1t39.down c1t40.down)) (Trail.add (Trail.add c1t41.down c1t42.down) (Trail.add c1t43.down (Trail.add c1t44.down c1t45.down)))) (Trail.add (Trail.add (Trail.add c1t46.down c1t47.down) (Trail.add c1t48.down (Trail.add c1t49.down c1t50.down))) (Trail.add (Trail.add c1t51.down c1t52.down) (Trail.add c1t53.down (Trail.add c1t54.down c1t55.down))))) (Trail.add (Trail.add (Trail.add (Trail.add c1t56.down c1t57.down) (Trail.add c1t58.down c1t59.down)) (Trail.add (Trail.add c1t60.down c1t61.down) (Trail.add c1t62.down (Trail.add c1t63.down c1t64.down)))) (Trail.add (Trail.add (Trail.add c1t65.down c1t66.down) (Trail.add c1t67.down (Trail.add c1t68.down c1t69.down))) (Trail.add (Trail.add c1t70.down c1t71.down) (Trail.add c1t72.down (Trail.add c1t73.down c1t74.down)))))))⟩
end
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to conclude the uniform inequality for all units of the prime modulus 3. -/

namespace Astra.P3
open Goldbach.PrimePilot Astra.Law Astra.Meter Astra.Final

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem all_rows : ∀ c<2, Completed (rowOf (Q3.g.residue c)) steps c 106235160 115892903 := by
  intro c hc
  interval_cases c
  · exact done0.down
  · exact done1.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem bound : ∀ a : ℕ, a<3 → a.Coprime 3 → ∀ x : ℕ, 10^11<x → x≤10^12 →
    |Abel.psi 3 a x - (x:ℝ)/↑(Nat.totient 3)|≤4*Real.sqrt x := by
  letI : NeZero plan3.q := ⟨by decide⟩
  exact finish_prime (s:=plan3) (g:=Q3.g) (f:=Q3.fast) (ρ:=Q3.rho) (E:=285)
    (first:=106235160) (limit:=115892903) aligns (by decide) Q3.correct Q3.uniform
    Q3.budget Q3.table_ok (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) steps ready all_rows

end Astra.P3
end
