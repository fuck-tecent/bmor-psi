import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests13P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeSeries
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms47P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows47
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P5
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P4

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P47
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At1 : PLift (load2 1 20 = reload 46 217088 raw2 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At2 : PLift (load2 2 20 = reload 46 217088 raw2 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At4 : PLift (load2 4 20 = reload 46 217088 raw2 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At5 : PLift (load2 5 20 = reload 46 217088 raw2 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At6 : PLift (load2 6 20 = reload 46 217088 raw2 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At7 : PLift (load2 7 20 = reload 46 217088 raw2 7 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At8 : PLift (load2 8 20 = reload 46 217088 raw2 8 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At10 : PLift (load2 10 20 = reload 46 217088 raw2 10 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At12 : PLift (load2 12 20 = reload 46 217088 raw2 12 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined2At13 : PLift (load2 13 20 = reload 46 217088 raw2 13 20) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (bill2C0.val≠0 ∧ bill2C1.val≠0 ∧ bill2C2.val≠0 ∧ bill2C3.val≠0 ∧ bill2C4.val≠0 ∧ bill2C5.val≠0 ∧ bill2C6.val≠0 ∧ bill2C7.val≠0 ∧ bill2C8.val≠0 ∧ bill2C9.val≠0 ∧ bill2C10.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At1 : PLift (load3 1 20 = reload 46 217088 Half3B0.raw 1 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At2 : PLift (load3 2 20 = reload 46 217088 Half3B0.raw 2 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At5 : PLift (load3 5 20 = reload 46 217088 Half3B0.raw 5 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
noncomputable def joined3At7 : PLift (load3 7 20 = reload 46 217088 Half3B0.raw 7 20) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (bill3C0.val≠0 ∧ bill3C1.val≠0 ∧ bill3C2.val≠0 ∧ bill3C3.val≠0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R0 : {v : Nat // v=operate false 46 217088 20 0 load3 load4 route7R0} :=
  ⟨value7R0,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z7R1 : {v : Nat // v=operate false 46 217088 20 1 load3 load4 route7R1} :=
  ⟨value7R1,by decide +kernel⟩
end Astra.P47

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify every initial block and the generator coordinates. -/

namespace Astra.P47
open Goldbach.PrimePilot Astra.Law

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem aligns : Aligned plan47 Q47.g := by
  refine ⟨?_,rfl,Q47.valid,Q47.cyclic,?_,by decide⟩
  · constructor <;> try unfold PrimePowerAP.SwapCore.ValidL
    all_goals decide +kernel
  · decide +kernel


theorem onPage0 : source 0 = panel 53 0 plate0 := rfl
theorem atomPage0 : source 0 20 = plate 20 46 217088 (shard 217088 0 (series plan47 Q47.g 1)) :=
  (congrFun onPage0 20).trans (sourceBlock aligns (n:=53) (i:=0) plate0)
theorem rootPage0 : load1 0 20 = plate 20 46 217088 (shard 217088 0 (series plan47 Q47.g 1)) ∧
    fee1 0 = size 46 217088 (shard 217088 0 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root0.val) (x:=source 0 20) (f:=(shard 217088 0 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 0)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 0) key0
    atomPage0 root0.property allRoots.down.1
  exact ⟨saved0.trans h.1,h.2⟩

theorem onPage1 : source 1 = panel 53 1 plate1 := rfl
theorem atomPage1 : source 1 20 = plate 20 46 217088 (shard 217088 1 (series plan47 Q47.g 1)) :=
  (congrFun onPage1 20).trans (sourceBlock aligns (n:=53) (i:=1) plate1)
theorem rootPage1 : load1 1 20 = plate 20 46 217088 (shard 217088 1 (series plan47 Q47.g 1)) ∧
    fee1 1 = size 46 217088 (shard 217088 1 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root1.val) (x:=source 1 20) (f:=(shard 217088 1 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 1)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 1) key1
    atomPage1 root1.property allRoots.down.2.1
  exact ⟨saved1.trans h.1,h.2⟩

theorem onPage2 : source 2 = panel 53 2 plate2 := rfl
theorem atomPage2 : source 2 20 = plate 20 46 217088 (shard 217088 2 (series plan47 Q47.g 1)) :=
  (congrFun onPage2 20).trans (sourceBlock aligns (n:=53) (i:=2) plate2)
theorem rootPage2 : load1 2 20 = plate 20 46 217088 (shard 217088 2 (series plan47 Q47.g 1)) ∧
    fee1 2 = size 46 217088 (shard 217088 2 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root2.val) (x:=source 2 20) (f:=(shard 217088 2 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 2)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 2) key2
    atomPage2 root2.property allRoots.down.2.2.1
  exact ⟨saved2.trans h.1,h.2⟩

theorem onPage3 : source 3 = panel 53 3 plate3 := rfl
theorem atomPage3 : source 3 20 = plate 20 46 217088 (shard 217088 3 (series plan47 Q47.g 1)) :=
  (congrFun onPage3 20).trans (sourceBlock aligns (n:=53) (i:=3) plate3)
theorem rootPage3 : load1 3 20 = plate 20 46 217088 (shard 217088 3 (series plan47 Q47.g 1)) ∧
    fee1 3 = size 46 217088 (shard 217088 3 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root3.val) (x:=source 3 20) (f:=(shard 217088 3 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 3)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 3) key3
    atomPage3 root3.property allRoots.down.2.2.2.1
  exact ⟨saved3.trans h.1,h.2⟩

theorem onPage4 : source 4 = panel 53 4 plate4 := rfl
theorem atomPage4 : source 4 20 = plate 20 46 217088 (shard 217088 4 (series plan47 Q47.g 1)) :=
  (congrFun onPage4 20).trans (sourceBlock aligns (n:=53) (i:=4) plate4)
theorem rootPage4 : load1 4 20 = plate 20 46 217088 (shard 217088 4 (series plan47 Q47.g 1)) ∧
    fee1 4 = size 46 217088 (shard 217088 4 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root4.val) (x:=source 4 20) (f:=(shard 217088 4 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 4)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 4) key4
    atomPage4 root4.property allRoots.down.2.2.2.2.1
  exact ⟨saved4.trans h.1,h.2⟩

theorem onPage5 : source 5 = panel 53 5 plate5 := rfl
theorem atomPage5 : source 5 20 = plate 20 46 217088 (shard 217088 5 (series plan47 Q47.g 1)) :=
  (congrFun onPage5 20).trans (sourceBlock aligns (n:=53) (i:=5) plate5)
theorem rootPage5 : load1 5 20 = plate 20 46 217088 (shard 217088 5 (series plan47 Q47.g 1)) ∧
    fee1 5 = size 46 217088 (shard 217088 5 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root5.val) (x:=source 5 20) (f:=(shard 217088 5 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 5)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 5) key5
    atomPage5 root5.property allRoots.down.2.2.2.2.2.1
  exact ⟨saved5.trans h.1,h.2⟩

theorem onPage6 : source 6 = panel 53 6 plate6 := rfl
theorem atomPage6 : source 6 20 = plate 20 46 217088 (shard 217088 6 (series plan47 Q47.g 1)) :=
  (congrFun onPage6 20).trans (sourceBlock aligns (n:=53) (i:=6) plate6)
theorem rootPage6 : load1 6 20 = plate 20 46 217088 (shard 217088 6 (series plan47 Q47.g 1)) ∧
    fee1 6 = size 46 217088 (shard 217088 6 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root6.val) (x:=source 6 20) (f:=(shard 217088 6 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 6)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 6) key6
    atomPage6 root6.property allRoots.down.2.2.2.2.2.2.1
  exact ⟨saved6.trans h.1,h.2⟩

theorem onPage7 : source 7 = panel 53 7 plate7 := rfl
theorem atomPage7 : source 7 20 = plate 20 46 217088 (shard 217088 7 (series plan47 Q47.g 1)) :=
  (congrFun onPage7 20).trans (sourceBlock aligns (n:=53) (i:=7) plate7)
theorem rootPage7 : load1 7 20 = plate 20 46 217088 (shard 217088 7 (series plan47 Q47.g 1)) ∧
    fee1 7 = size 46 217088 (shard 217088 7 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root7.val) (x:=source 7 20) (f:=(shard 217088 7 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 7)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 7) key7
    atomPage7 root7.property allRoots.down.2.2.2.2.2.2.2.1
  exact ⟨saved7.trans h.1,h.2⟩

theorem onPage8 : source 8 = panel 53 8 plate8 := rfl
theorem atomPage8 : source 8 20 = plate 20 46 217088 (shard 217088 8 (series plan47 Q47.g 1)) :=
  (congrFun onPage8 20).trans (sourceBlock aligns (n:=53) (i:=8) plate8)
theorem rootPage8 : load1 8 20 = plate 20 46 217088 (shard 217088 8 (series plan47 Q47.g 1)) ∧
    fee1 8 = size 46 217088 (shard 217088 8 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root8.val) (x:=source 8 20) (f:=(shard 217088 8 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 8)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 8) key8
    atomPage8 root8.property allRoots.down.2.2.2.2.2.2.2.2.1
  exact ⟨saved8.trans h.1,h.2⟩

theorem onPage9 : source 9 = panel 53 9 plate9 := rfl
theorem atomPage9 : source 9 20 = plate 20 46 217088 (shard 217088 9 (series plan47 Q47.g 1)) :=
  (congrFun onPage9 20).trans (sourceBlock aligns (n:=53) (i:=9) plate9)
theorem rootPage9 : load1 9 20 = plate 20 46 217088 (shard 217088 9 (series plan47 Q47.g 1)) ∧
    fee1 9 = size 46 217088 (shard 217088 9 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root9.val) (x:=source 9 20) (f:=(shard 217088 9 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 9)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 9) key9
    atomPage9 root9.property allRoots.down.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved9.trans h.1,h.2⟩

theorem onPage10 : source 10 = panel 53 10 plate10 := rfl
theorem atomPage10 : source 10 20 = plate 20 46 217088 (shard 217088 10 (series plan47 Q47.g 1)) :=
  (congrFun onPage10 20).trans (sourceBlock aligns (n:=53) (i:=10) plate10)
theorem rootPage10 : load1 10 20 = plate 20 46 217088 (shard 217088 10 (series plan47 Q47.g 1)) ∧
    fee1 10 = size 46 217088 (shard 217088 10 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root10.val) (x:=source 10 20) (f:=(shard 217088 10 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 10)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 10) key10
    atomPage10 root10.property allRoots.down.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved10.trans h.1,h.2⟩

theorem onPage11 : source 11 = panel 53 11 plate11 := rfl
theorem atomPage11 : source 11 20 = plate 20 46 217088 (shard 217088 11 (series plan47 Q47.g 1)) :=
  (congrFun onPage11 20).trans (sourceBlock aligns (n:=53) (i:=11) plate11)
theorem rootPage11 : load1 11 20 = plate 20 46 217088 (shard 217088 11 (series plan47 Q47.g 1)) ∧
    fee1 11 = size 46 217088 (shard 217088 11 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root11.val) (x:=source 11 20) (f:=(shard 217088 11 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 11)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 11) key11
    atomPage11 root11.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved11.trans h.1,h.2⟩

theorem onPage12 : source 12 = panel 53 12 plate12 := rfl
theorem atomPage12 : source 12 20 = plate 20 46 217088 (shard 217088 12 (series plan47 Q47.g 1)) :=
  (congrFun onPage12 20).trans (sourceBlock aligns (n:=53) (i:=12) plate12)
theorem rootPage12 : load1 12 20 = plate 20 46 217088 (shard 217088 12 (series plan47 Q47.g 1)) ∧
    fee1 12 = size 46 217088 (shard 217088 12 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root12.val) (x:=source 12 20) (f:=(shard 217088 12 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 12)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 12) key12
    atomPage12 root12.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved12.trans h.1,h.2⟩

theorem onPage13 : source 13 = panel 53 13 plate13 := rfl
theorem atomPage13 : source 13 20 = plate 20 46 217088 (shard 217088 13 (series plan47 Q47.g 1)) :=
  (congrFun onPage13 20).trans (sourceBlock aligns (n:=53) (i:=13) plate13)
theorem rootPage13 : load1 13 20 = plate 20 46 217088 (shard 217088 13 (series plan47 Q47.g 1)) ∧
    fee1 13 = size 46 217088 (shard 217088 13 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root13.val) (x:=source 13 20) (f:=(shard 217088 13 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 13)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 13) key13
    atomPage13 root13.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨saved13.trans h.1,h.2⟩

theorem onPage14 : source 14 = panel 53 14 plate14 := rfl
theorem atomPage14 : source 14 20 = plate 20 46 217088 (shard 217088 14 (series plan47 Q47.g 1)) :=
  (congrFun onPage14 20).trans (sourceBlock aligns (n:=53) (i:=14) plate14)
theorem rootPage14 : load1 14 20 = plate 20 46 217088 (shard 217088 14 (series plan47 Q47.g 1)) ∧
    fee1 14 = size 46 217088 (shard 217088 14 (series plan47 Q47.g 1)) := by
  have h := inventory_item (z:=root14.val) (x:=source 14 20) (f:=(shard 217088 14 (series plan47 Q47.g 1))) (m:=217088) (h:=46) (fee:=fee1 14)
    (by decide) (by unfold Room; decide) (oneBound aligns 217088 14) key14
    atomPage14 root14.property allRoots.down.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨saved14.trans h.1,h.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem baseReady : Inventory 46 217088 18 (series plan47 Q47.g 1) load1 fee1 := by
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
  · exact rootPage12
  · exact rootPage13
  · exact rootPage14
  · have h := inventoryOutside aligns (m:=217088) (i:=15) (by decide)
    exact ⟨(past 15 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=217088) (i:=16) (by decide)
    exact ⟨(past 16 (by decide)).trans h.1,h.2⟩
  · have h := inventoryOutside aligns (m:=217088) (i:=17) (by decide)
    exact ⟨(past 17 (by decide)).trans h.1,h.2⟩
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to read the early checked column totals without coefficient expansion. -/

namespace Astra.P47
open Goldbach.PrimePilot Law
theorem known1 : PriceRecord 46 217088 11 (series plan47 Q47.g 1) initialValues := by
  refine priceRoot (xs:=load1) (ys:=fee1) (by decide) baseReady (by decide) ?_ _ ?_
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan47 aligns.toSound _ _).trans_le (by decide : 2^8 ≤ (2:ℕ)^20))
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
    · exact price8.down
    · exact price9.down
    · exact price10.down
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P47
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
noncomputable def pass2R14 : PLift (z2R14.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R15 : PLift (z2R15.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R16 : PLift (z2R16.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass2R17 : PLift (z2R17.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P47
namespace Astra.P47
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed2 : CheckedLayer 46 217088 18 3394722 3833714 15 (series plan47 Q47.g 1) (series plan47 Q47.g 1) raw2 := by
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
    · exact accepted (r:=route2R14) z2R14.property pass2R14.down
    · exact accepted (r:=route2R15) z2R15.property pass2R15.down
    · exact accepted (r:=route2R16) z2R16.property pass2R16.down
    · exact accepted (r:=route2R17) z2R17.property pass2R17.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At0 : PLift (load2 0 20 = reload 46 217088 raw2 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At3 : PLift (load2 3 20 = reload 46 217088 raw2 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At9 : PLift (load2 9 20 = reload 46 217088 raw2 9 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At11 : PLift (load2 11 20 = reload 46 217088 raw2 11 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp2At14 : PLift (load2 14 20 = reload 46 217088 raw2 14 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw2 : ∀ i<15, load2 i 20 = reload 46 217088 raw2 i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp2At0.down
  · exact joined2At1.down
  · exact joined2At2.down
  · exact branchStamp2At3.down
  · exact joined2At4.down
  · exact joined2At5.down
  · exact joined2At6.down
  · exact joined2At7.down
  · exact joined2At8.down
  · exact branchStamp2At9.down
  · exact joined2At10.down
  · exact branchStamp2At11.down
  · exact joined2At12.down
  · exact joined2At13.down
  · exact branchStamp2At14.down
theorem available2 : Inventory 46 217088 15 (series plan47 Q47.g 2) load2 fee2 := by
  refine joinInventory (x:=reload 46 217088 raw2) ?_ joinLaw2
  exact buildInventory packed2 (fun c hc j => series_conv aligns hc 1 1 j)
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P47
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known2 : PriceRecord 46 217088 11 (series plan47 Q47.g 2) book2 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=0) (by decide) bill2C0.property ok2.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=1) (by decide) bill2C1.property ok2.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=2) (by decide) bill2C2.property ok2.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=3) (by decide) bill2C3.property ok2.down.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=4) (by decide) bill2C4.property ok2.down.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=5) (by decide) bill2C5.property ok2.down.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=6) (by decide) bill2C6.property ok2.down.2.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=7) (by decide) bill2C7.property ok2.down.2.2.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=8) (by decide) bill2C8.property ok2.down.2.2.2.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=9) (by decide) bill2C9.property ok2.down.2.2.2.2.2.2.2.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available2 (i:=10) (by decide) bill2C10.property ok2.down.2.2.2.2.2.2.2.2.2.2
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to consume checked restricted diagonals and supply the complete third power on its parent range. -/

namespace Astra.P47.Half3B1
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
noncomputable def ok12 : PLift (stored12.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok13 : PLift (stored13.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok14 : PLift (stored14.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P47.Half3B1
namespace Astra.P47.Half3B0
noncomputable def ok0 : PLift (z3R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok1 : PLift (z3R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok2 : PLift (z3R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok3 : PLift (z3R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok4 : PLift (z3R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok5 : PLift (z3R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok6 : PLift (z3R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok7 : PLift (z3R7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok8 : PLift (stored8.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok9 : PLift (stored9.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok10 : PLift (stored10.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok11 : PLift (stored11.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok12 : PLift (stored12.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok13 : PLift (stored13.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def ok14 : PLift (stored14.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P47.Half3B0
namespace Astra.P47
open Goldbach.PrimePilot Astra.Law Astra.Split
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B0 : CheckedLayer 46 217088 15 2677648 3116641 8
    (partField 217088 8 false (series plan47 Q47.g 1)) (series plan47 Q47.g 2) Half3B0.raw := by
  have l : Inventory 46 217088 15 (series plan47 Q47.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 46 217088 15 (series plan47 Q47.g 2) load2 fee2 := inventoryShort available2 (by decide)
  refine flexible (same:=false) (by decide) (by decide) (by unfold Room; decide) (by decide)
    (by decide) (by decide) (by intro e; cases e) (parts (by decide) l 8 false) r ?_ ?_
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
    · exact Or.inl (acceptEarlier (by decide) (accepted (r:=route3R7) z3R7.property Half3B0.ok7.down))
    · exact onlyPrice (v:=Half3B0.raw 8) (s:=8) (e:=9)
        (fun j hj => (cost_part (cut:=8) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 8 initialValues)) (ys:=book2) (h:=46) (s:=8) Half3B0.stored8.property)
    · exact onlyPrice (v:=Half3B0.raw 9) (s:=9) (e:=10)
        (fun j hj => (cost_part (cut:=8) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 8 initialValues)) (ys:=book2) (h:=46) (s:=9) Half3B0.stored9.property)
    · exact onlyPrice (v:=Half3B0.raw 10) (s:=10) (e:=11)
        (fun j hj => (cost_part (cut:=8) (by decide) known1 false) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount false 8 initialValues)) (ys:=book2) (h:=46) (s:=10) Half3B0.stored10.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg11) Half3B0.stored11.property Half3B0.ok11.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg12) Half3B0.stored12.property Half3B0.ok12.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg13) Half3B0.stored13.property Half3B0.ok13.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B0.cfg14) Half3B0.stored14.property Half3B0.ok14.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part3B1 : CheckedLayer 46 217088 15 2677648 3116641 0
    (partField 217088 8 true (series plan47 Q47.g 1)) (series plan47 Q47.g 2) Half3B1.raw := by
  have l : Inventory 46 217088 15 (series plan47 Q47.g 1) load1 fee1 := inventoryShort baseReady (by decide)
  have r : Inventory 46 217088 15 (series plan47 Q47.g 2) load2 fee2 := inventoryShort available2 (by decide)
  refine flexible (same:=false) (by decide) (by decide) (by unfold Room; decide) (by decide)
    (by decide) (by decide) (by intro e; cases e) (parts (by decide) l 8 true) r ?_ ?_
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
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg7) Half3B1.stored7.property Half3B1.ok7.down))
    · exact onlyPrice (v:=Half3B1.raw 8) (s:=8) (e:=9)
        (fun j hj => (cost_part (cut:=8) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 8 initialValues)) (ys:=book2) (h:=46) (s:=8) Half3B1.stored8.property)
    · exact onlyPrice (v:=Half3B1.raw 9) (s:=9) (e:=10)
        (fun j hj => (cost_part (cut:=8) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 8 initialValues)) (ys:=book2) (h:=46) (s:=9) Half3B1.stored9.property)
    · exact onlyPrice (v:=Half3B1.raw 10) (s:=10) (e:=11)
        (fun j hj => (cost_part (cut:=8) (by decide) known1 true) j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=(Astra.Split.sideAmount true 8 initialValues)) (ys:=book2) (h:=46) (s:=10) Half3B1.stored10.property)
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg11) Half3B1.stored11.property Half3B1.ok11.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg12) Half3B1.stored12.property Half3B1.ok12.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg13) Half3B1.stored13.property Half3B1.ok13.down))
    · exact Or.inl (acceptMask (accepted (r:=Half3B1.cfg14) Half3B1.stored14.property Half3B1.ok14.down))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At0 : PLift (load3 0 20 = reload 46 217088 Half3B0.raw 0 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At3 : PLift (load3 3 20 = reload 46 217088 Half3B0.raw 3 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At4 : PLift (load3 4 20 = reload 46 217088 Half3B0.raw 4 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
noncomputable def branchStamp3At6 : PLift (load3 6 20 = reload 46 217088 Half3B0.raw 6 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem joinLaw3 : ∀ i<8, load3 i 20 = reload 46 217088 Half3B0.raw i 20 := by
  intro i hi
  interval_cases i
  · exact branchStamp3At0.down
  · exact joined3At1.down
  · exact joined3At2.down
  · exact branchStamp3At3.down
  · exact branchStamp3At4.down
  · exact joined3At5.down
  · exact branchStamp3At6.down
  · exact joined3At7.down
theorem available3 : Inventory 46 217088 8 (series plan47 Q47.g 3) load3 fee3 := by
  refine joinInventory (x:=reload 46 217088 Half3B0.raw) ?_ joinLaw3
  exact first_part part3B0 (by decide) (fun c hc j => series_conv aligns hc 1 2 j)
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify each component mass and weighted sum directly. -/

namespace Astra.P47
open Goldbach.PrimePilot Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem known3 : PriceRecord 46 217088 4 (series plan47 Q47.g 3) book3 := by
  intro i hi
  interval_cases i
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=0) (by decide) bill3C0.property ok3.down.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=1) (by decide) bill3C1.property ok3.down.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=2) (by decide) bill3C2.property ok3.down.2.2.1
  · exact parentPrices (by decide) (by decide) (by unfold Room; decide) available3 (i:=3) (by decide) bill3C3.property ok3.down.2.2.2
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P47
noncomputable def pass5R0 : PLift (z5R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R1 : PLift (z5R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R2 : PLift (z5R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R3 : PLift (z5R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R4 : PLift (z5R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R5 : PLift (z5R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R6 : PLift (z5R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass5R7 : PLift (z5R7.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P47
namespace Astra.P47
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed5 : CheckedLayer 46 217088 8 1243500 1682495 0 (series plan47 Q47.g 2) (series plan47 Q47.g 3) raw5 := by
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
        (balanceID (xs:=book2) (ys:=book3) (h:=46) (s:=0) z5R0.property)
    · exact onlyPrice (v:=raw5 1) (s:=1) (e:=2)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=46) (s:=1) z5R1.property)
    · exact onlyPrice (v:=raw5 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=46) (s:=2) z5R2.property)
    · exact onlyPrice (v:=raw5 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book3) (h:=46) (s:=3) z5R3.property)
    · exact Or.inl (accepted (r:=route5R4) z5R4.property pass5R4.down)
    · exact Or.inl (accepted (r:=route5R5) z5R5.property pass5R5.down)
    · exact Or.inl (accepted (r:=route5R6) z5R6.property pass5R6.down)
    · exact Or.inl (accepted (r:=route5R7) z5R7.property pass5R7.down)
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P47
noncomputable def pass6R0 : PLift (z6R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R1 : PLift (z6R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R2 : PLift (z6R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R3 : PLift (z6R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass6R4 : PLift (z6R4.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P47
namespace Astra.P47
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed6 : CheckedLayer 46 217088 5 526426 965422 0 (series plan47 Q47.g 3) (series plan47 Q47.g 3) raw6 := by
  refine flexible (same:=true) (x:=load3) (y:=load3) (a:=fee3) (b:=fee3)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (inventoryShort available3 (by decide))
    (inventoryShort available3 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact onlyPrice (v:=raw6 0) (s:=0) (e:=1)
        (fun j hj => known3 j (by omega)) (fun j hj => known3 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book3) (ys:=book3) (h:=46) (s:=0) z6R0.property)
    · exact Or.inl (accepted (r:=route6R1) z6R1.property pass6R1.down)
    · exact Or.inl (accepted (r:=route6R2) z6R2.property pass6R2.down)
    · exact Or.inl (accepted (r:=route6R3) z6R3.property pass6R3.down)
    · exact Or.inl (accepted (r:=route6R4) z6R4.property pass6R4.down)
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P47
noncomputable def pass4R0 : PLift (z4R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R1 : PLift (z4R1.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R2 : PLift (z4R2.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R3 : PLift (z4R3.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R4 : PLift (z4R4.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R5 : PLift (z4R5.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R6 : PLift (z4R6.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R7 : PLift (z4R7.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R8 : PLift (z4R8.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R9 : PLift (z4R9.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R10 : PLift (z4R10.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass4R11 : PLift (z4R11.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P47
namespace Astra.P47
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed4 : CheckedLayer 46 217088 12 1960574 2399568 2 (series plan47 Q47.g 2) (series plan47 Q47.g 2) raw4 := by
  refine flexible (same:=true) (x:=load2) (y:=load2) (a:=fee2) (b:=fee2)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (inventoryShort available2 (by decide))
    (inventoryShort available2 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact Or.inl (accepted (r:=route4R0) z4R0.property pass4R0.down)
    · exact Or.inl (accepted (r:=route4R1) z4R1.property pass4R1.down)
    · exact onlyPrice (v:=raw4 2) (s:=2) (e:=3)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=46) (s:=2) z4R2.property)
    · exact onlyPrice (v:=raw4 3) (s:=3) (e:=4)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=46) (s:=3) z4R3.property)
    · exact onlyPrice (v:=raw4 4) (s:=4) (e:=5)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=46) (s:=4) z4R4.property)
    · exact onlyPrice (v:=raw4 5) (s:=5) (e:=6)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=46) (s:=5) z4R5.property)
    · exact onlyPrice (v:=raw4 6) (s:=6) (e:=7)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=46) (s:=6) z4R6.property)
    · exact onlyPrice (v:=raw4 7) (s:=7) (e:=8)
        (fun j hj => known2 j (by omega)) (fun j hj => known2 j (by omega)) (by decide)
        (by unfold tinyData; decide +kernel)
        (balanceID (xs:=book2) (ys:=book2) (h:=46) (s:=7) z4R7.property)
    · exact Or.inl (accepted (r:=route4R8) z4R8.property pass4R8.down)
    · exact Or.inl (accepted (r:=route4R9) z4R9.property pass4R9.down)
    · exact Or.inl (accepted (r:=route4R10) z4R10.property pass4R10.down)
    · exact Or.inl (accepted (r:=route4R11) z4R11.property pass4R11.down)

theorem available4 : Inventory 46 217088 2 (series plan47 Q47.g 4) load4 fee4 :=
  buildInventory packed4 (fun c hc j => series_conv aligns hc 2 2 j)
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to link every diagonal to its exact weighted moment and any required parent reads. -/

namespace Astra.P47
noncomputable def pass7R0 : PLift (z7R0.val ≠ 0) := ⟨by decide +kernel⟩
noncomputable def pass7R1 : PLift (z7R1.val ≠ 0) := ⟨by decide +kernel⟩
end Astra.P47
namespace Astra.P47
open Goldbach.PrimePilot Astra.Law
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem packed7 : CheckedLayer 46 217088 2 0 248349 0 (series plan47 Q47.g 3) (series plan47 Q47.g 4) raw7 := by
  refine stage (same:=false) (x:=load3) (y:=load4) (a:=fee3) (b:=fee4)
    (by decide) (by decide) (by unfold Room; decide) (by decide) (by decide) (by decide)
    (by intro e; cases e) (inventoryShort available3 (by decide))
    (inventoryShort available4 (by decide)) ?_ ?_
  · unfold widthOK
    decide +kernel
  · intro i hi
    interval_cases i
    · exact accepted (r:=route7R0) z7R0.property pass7R0.down
    · exact accepted (r:=route7R1) z7R1.property pass7R1.down
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to certify all seven powers on the full range of requested events. -/

namespace Astra.P47
open Goldbach.PrimePilot Astra.Law
theorem basisPrices : ∀ i<15, heads 46 217088 20 217088 (load1 i 20)=initialValues i := by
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
  · exact price12.down
  · exact price13.down
  · exact price14.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response1 : Responds 46 717073 4828869 5267860 (series plan47 Q47.g 1) (steps 1) := by
  refine initialRows (n:=15) (m:=217088) (x:=load1) (l:=fee1) (book:=initialValues)
    (inventoryShort baseReady (by decide)) ?_ (by decide) (by decide) ?_ basisPrices
  · intro c hc j
    exact (one_eq aligns hc j).trans_lt ((countBound plan47 aligns.toSound _ _).trans_le (by decide : (2:ℕ)^8≤2^20))
  · intro c hc i hi
    exact after_end aligns hc (by change 86919677 ≤ 22*(717073+i);omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response2 : Responds 46 1434146 4828868 5267860 (series plan47 Q47.g 2) (steps 2) := by
  have bits : ∀ s : Fin 18, (raw2 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4828868) (e:=5267860) (b:=1434146) packed2 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 1 1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response3 : Responds 46 2151219 4828867 5267860 (series plan47 Q47.g 3) (steps 3) := by
  have bits0 : ∀ s : Fin 15, (Half3B0.raw s.val).route.bits ≤ 80 := by decide +kernel
  have bits1 : ∀ s : Fin 15, (Half3B1.raw s.val).route.bits ≤ 80 := by decide +kernel
  have l := stated (F:=convSum 46 (partField 217088 8 false (series plan47 Q47.g 1)) (series plan47 Q47.g 2)) (a:=4828867) (e:=5267860) (b:=2151219) part3B0 (by decide) (by decide)
    (fun s sl => bits0 ⟨s,sl⟩) (fun _ _ _ => rfl)
  have r := stated (F:=convSum 46 (partField 217088 8 true (series plan47 Q47.g 1)) (series plan47 Q47.g 2)) (a:=4828867) (e:=5267860) (b:=2151219) part3B1 (by decide) (by decide)
    (fun s sl => bits1 ⟨s,sl⟩) (fun _ _ _ => rfl)
  refine mix l r (fun c hc i => (series_conv aligns hc 1 2 i).trans (add_parts _ 217088 8 _ _ _ _)) ?_ ?_
  · exact fun c hc => (paid_layer (a:=4828867) (e:=5267860) (b:=2151219) part3B0 (by decide) (by decide)
      (fun s sl => bits0 ⟨s,sl⟩) c hc).2.2.2
  · exact fun c hc => (paid_layer (a:=4828867) (e:=5267860) (b:=2151219) part3B1 (by decide) (by decide)
      (fun s sl => bits1 ⟨s,sl⟩) c hc).2.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response4 : Responds 46 2868292 4828866 5267860 (series plan47 Q47.g 4) (steps 4) := by
  have bits : ∀ s : Fin 12, (raw4 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4828866) (e:=5267860) (b:=2868292) packed4 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response5 : Responds 46 3585365 4828865 5267860 (series plan47 Q47.g 5) (steps 5) := by
  have bits : ∀ s : Fin 8, (raw5 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4828865) (e:=5267860) (b:=3585365) packed5 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 2 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response6 : Responds 46 4302438 4828864 5267860 (series plan47 Q47.g 6) (steps 6) := by
  have bits : ∀ s : Fin 5, (raw6 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4828864) (e:=5267860) (b:=4302438) packed6 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 3 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem response7 : Responds 46 5019511 4828863 5267860 (series plan47 Q47.g 7) (steps 7) := by
  have bits : ∀ s : Fin 2, (raw7 s.val).route.bits ≤ 80 := by decide +kernel
  exact stated (a:=4828863) (e:=5267860) (b:=5019511) packed7 (by decide) (by decide)
    (fun s sl => bits ⟨s,sl⟩) (fun c hc i => series_conv aligns hc 3 4 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem ready : ∀ k, 1 ≤ k → k ≤ 7 →
    Responds 46 (k*717073) (4828870-k) 5267860 (series plan47 Q47.g k) (steps k) := by
  intro k l h
  interval_cases k
  · exact response1
  · exact response2
  · exact response3
  · exact response4
  · exact response5
  · exact response6
  · exact response7
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to apply integral prices on the physical grid. -/

namespace Astra.P47
open Meter Goldbach.PrimePilot
noncomputable def rowOf (a : Nat) : Row := ⟨46,22,358,Q47.budget a,boundary⟩
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P47
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t0 := traceStep (rowOf 1) steps 0 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388696103423044200, 388674929502875400⟩ ⟨-668415320480252520, 668373328291425120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t1 := traceStep (rowOf 1) steps 0 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668415320480252520, 668373328291425120⟩ ⟨-1053090259825566060, 1053008769066422280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t2 := traceStep (rowOf 1) steps 0 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053090259825566060, 1053008769066422280⟩ ⟨-1479382668421839300, 1479243347029357140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t3 := traceStep (rowOf 1) steps 0 5158335 66265 96 0x16640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0017e4001 ⟨-1479382668421839300, 1479243347029357140⟩ ⟨-1854892329996633480, 1854680042327154000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c0t4 := traceStep (rowOf 1) steps 0 5224600 43260 91 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001 ⟨-1854892329996633480, 1854680042327154000⟩ ⟨-2131116948686318460, 2130848577867883860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done0 : PLift (Completed (rowOf 1) steps 0 4828870 5267860) :=
  ⟨finishTrace ⟨-388696103423044200, 388674929502875400⟩ (by decide +kernel)
    (Trail.add (Trail.add c0t0.down c0t1.down) (Trail.add c0t2.down (Trail.add c0t3.down c0t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t0 := traceStep (rowOf 5) steps 1 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388690793076656700, 388668761259770460⟩ ⟨-668426030736918300, 668383930387445160⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t1 := traceStep (rowOf 5) steps 1 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668426030736918300, 668383930387445160⟩ ⟨-1053092459586872040, 1053012151849302540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t2 := traceStep (rowOf 5) steps 1 5066069 86715 96 0x4004000011324004004004004004000012d900115a4004004004000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053092459586872040, 1053012151849302540⟩ ⟨-1450329310670307900, 1450191815185262100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t3 := traceStep (rowOf 5) steps 1 5152784 62000 96 0x12f62f60013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a00177f0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001036 ⟨-1450329310670307900, 1450191815185262100⟩ ⟨-1795687960510425660, 1795493088161002440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t4 := traceStep (rowOf 5) steps 1 5214784 52502 96 0x23f23f00130430400124724700124b24b0013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec ⟨-1795687960510425660, 1795493088161002440⟩ ⟨-2127328246478477700, 2127061622497042980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c1t5 := traceStep (rowOf 5) steps 1 5267286 574 12 0x100100100200400901202404808f11e001 ⟨-2127328246478477700, 2127061622497042980⟩ ⟨-2131138056015018540, 2130869116589645460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done1 : PLift (Completed (rowOf 5) steps 1 4828870 5267860) :=
  ⟨finishTrace ⟨-388690793076656700, 388668761259770460⟩ (by decide +kernel)
    (Trail.add (Trail.add c1t0.down (Trail.add c1t1.down c1t2.down)) (Trail.add c1t3.down (Trail.add c1t4.down c1t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t0 := traceStep (rowOf 25) steps 2 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388687904404123800, 388666886660350200⟩ ⟨-668426162439921480, 668383344526364880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t1 := traceStep (rowOf 25) steps 2 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668426162439921480, 668383344526364880⟩ ⟨-1053094432042334640, 1053013917882138660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t2 := traceStep (rowOf 25) steps 2 5066069 81288 96 0x4004004000012d900115a4004004004000010d34004000015f20014084004000016160014554004000012e440040040040000166700133900167c0015264004000012044004000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053094432042334640, 1053013917882138660⟩ ⟨-1422365104051602900, 1422229128554843280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t3 := traceStep (rowOf 25) steps 2 5147357 62839 96 0x161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001036400400001132400400400 ⟨-1422365104051602900, 1422229128554843280⟩ ⟨-1768390162874188560, 1768195842425093760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t4 := traceStep (rowOf 25) steps 2 5210196 54395 96 0x148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc001404 ⟨-1768390162874188560, 1768195842425093760⟩ ⟨-2109435523087090380, 2109167829631996560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c2t5 := traceStep (rowOf 25) steps 2 5264591 3269 16 0x100100100200400901202404808f11e00147e001304304 ⟨-2109435523087090380, 2109167829631996560⟩ ⟨-2131102501269989100, 2130838885173463080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done2 : PLift (Completed (rowOf 25) steps 2 4828870 5267860) :=
  ⟨finishTrace ⟨-388687904404123800, 388666886660350200⟩ (by decide +kernel)
    (Trail.add (Trail.add c2t0.down (Trail.add c2t1.down c2t2.down)) (Trail.add c2t3.down (Trail.add c2t4.down c2t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t0 := traceStep (rowOf 31) steps 3 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388700584169489760, 388680274223965920⟩ ⟨-668437547751532440, 668396734869642240⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t1 := traceStep (rowOf 31) steps 3 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668437547751532440, 668396734869642240⟩ ⟨-1053114769273302120, 1053033401874415080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t2 := traceStep (rowOf 31) steps 3 5066069 83336 96 0x4004004004004000012d900115a4004004004000010d34004000015f20014084004000016160014554004000012e440040040040000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053114769273302120, 1053033401874415080⟩ ⟨-1432874283910781040, 1432739950239362520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t3 := traceStep (rowOf 31) steps 3 5149405 61820 96 0x140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001036400400001132400 ⟨-1432874283910781040, 1432739950239362520⟩ ⟨-1774499665952435940, 1774306514903143620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t4 := traceStep (rowOf 31) steps 3 5211225 52782 96 0x24700124b24b0013120012db40040000125a25900125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc ⟨-1774499665952435940, 1774306514903143620⟩ ⟨-2105597834346311760, 2105332203151820580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c3t5 := traceStep (rowOf 31) steps 3 5264007 3853 19 0x100100100200400901202404808f11e00123f23f001304304001247 ⟨-2105597834346311760, 2105332203151820580⟩ ⟨-2131137539018454120, 2130862922349425880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done3 : PLift (Completed (rowOf 31) steps 3 4828870 5267860) :=
  ⟨finishTrace ⟨-388700584169489760, 388680274223965920⟩ (by decide +kernel)
    (Trail.add (Trail.add c3t0.down (Trail.add c3t1.down c3t2.down)) (Trail.add c3t3.down (Trail.add c3t4.down c3t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t0 := traceStep (rowOf 14) steps 4 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388685180330427960, 388664412030923700⟩ ⟨-668428708808932680, 668386088478690120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t1 := traceStep (rowOf 14) steps 4 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668428708808932680, 668386088478690120⟩ ⟨-1053094373907105600, 1053012749081405280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t2 := traceStep (rowOf 14) steps 4 5066069 86770 96 0x10364004000011324004008004004000012d900115a4004008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053094373907105600, 1053012749081405280⟩ ⟨-1450588665181918920, 1450452145108169700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t3 := traceStep (rowOf 14) steps 4 5152839 60428 96 0x13fd3fc00140400130930800161e00103d40040000126d4004000010724004000012b34004000010ab40040000134934800146900156540040000124000136836700137036f00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400 ⟨-1450588665181918920, 1450452145108169700⟩ ⟨-1786598183708787120, 1786402267312677840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t4 := traceStep (rowOf 14) steps 4 5213267 52869 96 0x130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d60013204004000011664004000012af2ae4004000013dc0013e53e40013ec0012f62f6 ⟨-1786598183708787120, 1786402267312677840⟩ ⟨-2119666861236015000, 2119399007459261640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c4t5 := traceStep (rowOf 14) steps 4 5266136 1724 13 0x100100100200400901202404808f11e00147e ⟨-2119666861236015000, 2119399007459261640⟩ ⟨-2131111577802312420, 2130847350989022540⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done4 : PLift (Completed (rowOf 14) steps 4 4828870 5267860) :=
  ⟨finishTrace ⟨-388685180330427960, 388664412030923700⟩ (by decide +kernel)
    (Trail.add (Trail.add c4t0.down (Trail.add c4t1.down c4t2.down)) (Trail.add c4t3.down (Trail.add c4t4.down c4t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t0 := traceStep (rowOf 23) steps 5 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388697905677880680, 388677092763976380⟩ ⟨-668433928862899500, 668390649187720620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t1 := traceStep (rowOf 23) steps 5 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668433928862899500, 668390649187720620⟩ ⟨-1053104722863275460, 1053024693859759740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t2 := traceStep (rowOf 23) steps 5 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053104722863275460, 1053024693859759740⟩ ⟨-1479384156867628200, 1479243862662986700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t3 := traceStep (rowOf 23) steps 5 5158335 66266 96 0x116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1479384156867628200, 1479243862662986700⟩ ⟨-1854925256350917660, 1854717199295637180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c5t4 := traceStep (rowOf 23) steps 5 5224601 43259 90 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400 ⟨-1854925256350917660, 1854717199295637180⟩ ⟨-2131121697535735800, 2130850523495032080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done5 : PLift (Completed (rowOf 23) steps 5 4828870 5267860) :=
  ⟨finishTrace ⟨-388697905677880680, 388677092763976380⟩ (by decide +kernel)
    (Trail.add (Trail.add c5t0.down c5t1.down) (Trail.add c5t2.down (Trail.add c5t3.down c5t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t0 := traceStep (rowOf 21) steps 6 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388688537213032140, 388667730398715180⟩ ⟨-668427658276604100, 668385320814470280⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t1 := traceStep (rowOf 21) steps 6 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668427658276604100, 668385320814470280⟩ ⟨-1053086070278046840, 1053001785785822460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t2 := traceStep (rowOf 21) steps 6 5066069 86770 96 0x10368000011328004004004004000012d900115a4004004004000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053086070278046840, 1053001785785822460⟩ ⟨-1450591851953842080, 1450453481480535000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t3 := traceStep (rowOf 21) steps 6 5152839 69355 96 0x155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e40017fa00157d800 ⟨-1450591851953842080, 1450453481480535000⟩ ⟨-1840192001463267060, 1839987228556006320⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t4 := traceStep (rowOf 21) steps 6 5222194 45663 96 0x200400901202404808f11e00123f23f00130430400124724700124b24b0013120012db40040000125a25900125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001166400400 ⟨-1840192001463267060, 1839987228556006320⟩ ⟨-2131070425323853860, 2130800714025154500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c6t5 := traceStep (rowOf 21) steps 6 5267857 3 3 0x1001001 ⟨-2131070425323853860, 2130800714025154500⟩ ⟨-2131088306898294240, 2130822807907741080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done6 : PLift (Completed (rowOf 21) steps 6 4828870 5267860) :=
  ⟨finishTrace ⟨-388688537213032140, 388667730398715180⟩ (by decide +kernel)
    (Trail.add (Trail.add c6t0.down (Trail.add c6t1.down c6t2.down)) (Trail.add c6t3.down (Trail.add c6t4.down c6t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t0 := traceStep (rowOf 11) steps 7 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388685685995973660, 388665163110868140⟩ ⟨-668431981734173160, 668389717071703200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t1 := traceStep (rowOf 11) steps 7 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668431981734173160, 668389717071703200⟩ ⟨-1053112505509322580, 1053030448737844920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t2 := traceStep (rowOf 11) steps 7 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053112505509322580, 1053030448737844920⟩ ⟨-1479385989796096200, 1479246011887698180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t3 := traceStep (rowOf 11) steps 7 5158335 66266 96 0x116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1479385989796096200, 1479246011887698180⟩ ⟨-1854896403693654720, 1854694339344937020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c7t4 := traceStep (rowOf 11) steps 7 5224601 43259 90 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400 ⟨-1854896403693654720, 1854694339344937020⟩ ⟨-2131120256952101940, 2130852826484988900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done7 : PLift (Completed (rowOf 11) steps 7 4828870 5267860) :=
  ⟨finishTrace ⟨-388685685995973660, 388665163110868140⟩ (by decide +kernel)
    (Trail.add (Trail.add c7t0.down c7t1.down) (Trail.add c7t2.down (Trail.add c7t3.down c7t4.down)))⟩
end
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P47
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t0 := traceStep (rowOf 8) steps 8 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388696850616117540, 388676185764770820⟩ ⟨-668444394295249320, 668402008982967840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t1 := traceStep (rowOf 8) steps 8 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668444394295249320, 668402008982967840⟩ ⟨-1053116606246609940, 1053034343048856420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t2 := traceStep (rowOf 8) steps 8 5066069 85691 96 0x4000011328008004004000012d900115a8008000010d34004000015f20014084004000016160014558000012e480080000166700133900167c0015264004000012044004000016c000123f40040000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053116606246609940, 1053034343048856420⟩ ⟨-1445012306669867880, 1444874941632637620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t3 := traceStep (rowOf 8) steps 8 5151760 67011 96 0x3dc0013e53e40013ec0015ec0013fd3fc00140400130930800161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0017e40017fa00157d800001036400 ⟨-1445012306669867880, 1444874941632637620⟩ ⟨-1819547058119288400, 1819341469965591180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t4 := traceStep (rowOf 8) steps 8 5218771 49084 96 0x400901202404808f11e00147e0013043040012472470014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d400400001 ⟨-1819547058119288400, 1819341469965591180⟩ ⟨-2131091426709272580, 2130820160252295960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c8t5 := traceStep (rowOf 8) steps 8 5267855 5 4 0x1001001002 ⟨-2131091426709272580, 2130820160252295960⟩ ⟨-2131123499355134760, 2130854663941801980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done8 : PLift (Completed (rowOf 8) steps 8 4828870 5267860) :=
  ⟨finishTrace ⟨-388696850616117540, 388676185764770820⟩ (by decide +kernel)
    (Trail.add (Trail.add c8t0.down (Trail.add c8t1.down c8t2.down)) (Trail.add c8t3.down (Trail.add c8t4.down c8t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t0 := traceStep (rowOf 40) steps 9 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388693953278281560, 388673219457017460⟩ ⟨-668430917729795640, 668387527821726300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t1 := traceStep (rowOf 40) steps 9 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668430917729795640, 668387527821726300⟩ ⟨-1053093392896235040, 1053011655308142600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t2 := traceStep (rowOf 40) steps 9 5066069 90223 96 0x57d4004000010368000011324004008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053093392896235040, 1053011655308142600⟩ ⟨-1468620387568839540, 1468481216516675760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t3 := traceStep (rowOf 40) steps 9 5156292 63504 96 0x4000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a0013c03bf0017910014cb4004000013e43e400129c0013f23f20013fd3fd001 ⟨-1468620387568839540, 1468481216516675760⟩ ⟨-1825679412552444960, 1825475965576099620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t4 := traceStep (rowOf 40) steps 9 5219796 48063 96 0x100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d400 ⟨-1825679412552444960, 1825475965576099620⟩ ⟨-2131115719923243900, 2130844641120326880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c9t5 := traceStep (rowOf 40) steps 9 5267859 1 1 0x1 ⟨-2131115719923243900, 2130844641120326880⟩ ⟨-2131121288836861860, 2130851240961232020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done9 : PLift (Completed (rowOf 40) steps 9 4828870 5267860) :=
  ⟨finishTrace ⟨-388693953278281560, 388673219457017460⟩ (by decide +kernel)
    (Trail.add (Trail.add c9t0.down (Trail.add c9t1.down c9t2.down)) (Trail.add c9t3.down (Trail.add c9t4.down c9t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t0 := traceStep (rowOf 12) steps 10 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388693375366392600, 388671791757115440⟩ ⟨-668427312506791740, 668383851892524180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t1 := traceStep (rowOf 12) steps 10 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668427312506791740, 668383851892524180⟩ ⟨-1053105098326379280, 1053023260726196340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t2 := traceStep (rowOf 12) steps 10 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053105098326379280, 1053023260726196340⟩ ⟨-1479387714818830740, 1479249779998937520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t3 := traceStep (rowOf 12) steps 10 5158335 66265 96 0x16640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0017e4001 ⟨-1479387714818830740, 1479249779998937520⟩ ⟨-1854874873616164680, 1854664786878608880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c10t4 := traceStep (rowOf 12) steps 10 5224600 43260 96 0x100100100200400901202404808f11e00123f23f00130430400124724700124b24b0013120012db40040000125a25900125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001 ⟨-1854874873616164680, 1854664786878608880⟩ ⟨-2131096412707419780, 2130827046298438740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done10 : PLift (Completed (rowOf 12) steps 10 4828870 5267860) :=
  ⟨finishTrace ⟨-388693375366392600, 388671791757115440⟩ (by decide +kernel)
    (Trail.add (Trail.add c10t0.down c10t1.down) (Trail.add c10t2.down (Trail.add c10t3.down c10t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t0 := traceStep (rowOf 13) steps 11 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388687775178876180, 388667534204582640⟩ ⟨-668427676199757180, 668386276789900200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t1 := traceStep (rowOf 13) steps 11 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668427676199757180, 668386276789900200⟩ ⟨-1053102143598159060, 1053020959179333060⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t2 := traceStep (rowOf 13) steps 11 5066069 86769 96 0x364004000011324004004004004004000012d900115a4004008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053102143598159060, 1053020959179333060⟩ ⟨-1450610174577692100, 1450474340546031360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t3 := traceStep (rowOf 13) steps 11 5152838 59407 96 0x3fc00140400130930800130f30f00103d40040000126d4004000010724004000012b34004000010ab40040000134934800146900156540040000124000136836700137036f00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001 ⟨-1450610174577692100, 1450474340546031360⟩ ⟨-1780570298027201520, 1780374950390992200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t4 := traceStep (rowOf 13) steps 11 5212245 53890 96 0x30430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec0012f62f60013fd ⟨-1780570298027201520, 1780374950390992200⟩ ⟨-2119679612650095720, 2119410073735762080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c11t5 := traceStep (rowOf 13) steps 11 5266135 1725 14 0x100100100200400901202404808f11e00147e001 ⟨-2119679612650095720, 2119410073735762080⟩ ⟨-2131129799938168260, 2130857039628874620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done11 : PLift (Completed (rowOf 13) steps 11 4828870 5267860) :=
  ⟨finishTrace ⟨-388687775178876180, 388667534204582640⟩ (by decide +kernel)
    (Trail.add (Trail.add c11t0.down (Trail.add c11t1.down c11t2.down)) (Trail.add c11t3.down (Trail.add c11t4.down c11t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t0 := traceStep (rowOf 18) steps 12 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388700699589286560, 388680472799331300⟩ ⟨-668432669892251460, 668391016767297180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t1 := traceStep (rowOf 18) steps 12 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668432669892251460, 668391016767297180⟩ ⟨-1053119543128407720, 1053040052411221140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t2 := traceStep (rowOf 18) steps 12 5066069 77485 96 0x15a4004004004000010d34004000015f20014084004000016160014554004000012e440040040040000166700133900167c0015264004000012044004000016c000123f40040000137100117b40040040040000138b0011fc4004004004000016b54004000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053119543128407720, 1053040052411221140⟩ ⟨-1403262869784889260, 1403131694917437660⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t3 := traceStep (rowOf 18) steps 12 5143554 62435 96 0x40000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400013683670016df00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d4004000010364004000011324004004004004004000012d9001 ⟨-1403262869784889260, 1403131694917437660⟩ ⟨-1743583805862310860, 1743396397049643000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t4 := traceStep (rowOf 18) steps 12 5205989 53205 96 0x20000125a25900125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d400 ⟨-1743583805862310860, 1743396397049643000⟩ ⟨-2073899855620775700, 2073643798512940920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c12t5 := traceStep (rowOf 18) steps 12 5259194 8666 30 0x100100100200400901202404808f11e00123f23f00130430400124724700124b24b0013120012db200200200 ⟨-2073899855620775700, 2073643798512940920⟩ ⟨-2131149522932745840, 2130874457080293960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done12 : PLift (Completed (rowOf 18) steps 12 4828870 5267860) :=
  ⟨finishTrace ⟨-388700699589286560, 388680472799331300⟩ (by decide +kernel)
    (Trail.add (Trail.add c12t0.down (Trail.add c12t1.down c12t2.down)) (Trail.add c12t3.down (Trail.add c12t4.down c12t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t0 := traceStep (rowOf 43) steps 13 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388684459979455920, 388663223197601520⟩ ⟨-668427203148681900, 668384649367901760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t1 := traceStep (rowOf 43) steps 13 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668427203148681900, 668384649367901760⟩ ⟨-1053103060771602120, 1053022859438266920⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t2 := traceStep (rowOf 43) steps 13 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053103060771602120, 1053022859438266920⟩ ⟨-1479391270113324960, 1479254065349545800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t3 := traceStep (rowOf 43) steps 13 5158335 64883 96 0x40000155d4004000013dc0013e53e40013ec0012f62f60013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000013e43e400129c0017e4001 ⟨-1479391270113324960, 1479254065349545800⟩ ⟨-1846416577210905000, 1846207209396799200⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c13t4 := traceStep (rowOf 43) steps 13 5223218 44642 96 0x100100100200400901202404808f11e00123f23f00130430400124724700124b24b0013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400001166400 ⟨-1846416577210905000, 1846207209396799200⟩ ⟨-2131096369989030360, 2130827025702290580⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done13 : PLift (Completed (rowOf 43) steps 13 4828870 5267860) :=
  ⟨finishTrace ⟨-388684459979455920, 388663223197601520⟩ (by decide +kernel)
    (Trail.add (Trail.add c13t0.down c13t1.down) (Trail.add c13t2.down (Trail.add c13t3.down c13t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t0 := traceStep (rowOf 27) steps 14 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388698532011302100, 388678017228181380⟩ ⟨-668432855959079820, 668391263133570900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t1 := traceStep (rowOf 27) steps 14 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668432855959079820, 668391263133570900⟩ ⟨-1053111946259299080, 1053030519307920300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t2 := traceStep (rowOf 27) steps 14 5066069 83336 96 0x4004004004004000012d900115a4004004004000010d34004000015f20014084004000016160014554004000012e440040040040000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053111946259299080, 1053030519307920300⟩ ⟨-1432874572961259540, 1432737929437255140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t3 := traceStep (rowOf 27) steps 14 5149405 61820 96 0x140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001036400400001132400 ⟨-1432874572961259540, 1432737929437255140⟩ ⟨-1774492438792655400, 1774300358021763600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t4 := traceStep (rowOf 27) steps 14 5211225 54910 96 0x30430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc ⟨-1774492438792655400, 1774300358021763600⟩ ⟨-2119659090101495880, 2119389566545140120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c14t5 := traceStep (rowOf 27) steps 14 5266135 1725 15 0x100100100200400901202404808f11e00123f23f001 ⟨-2119659090101495880, 2119389566545140120⟩ ⟨-2131104981678694980, 2130834980228689140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done14 : PLift (Completed (rowOf 27) steps 14 4828870 5267860) :=
  ⟨finishTrace ⟨-388698532011302100, 388678017228181380⟩ (by decide +kernel)
    (Trail.add (Trail.add c14t0.down (Trail.add c14t1.down c14t2.down)) (Trail.add c14t3.down (Trail.add c14t4.down c14t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t0 := traceStep (rowOf 41) steps 15 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388690232819958300, 388669318493886360⟩ ⟨-668440170547729860, 668398353079603440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t1 := traceStep (rowOf 41) steps 15 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668440170547729860, 668398353079603440⟩ ⟨-1053105566355059280, 1053023367015002460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t2 := traceStep (rowOf 41) steps 15 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053105566355059280, 1053023367015002460⟩ ⟨-1479388670363603160, 1479245416776593760⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t3 := traceStep (rowOf 41) steps 15 5158335 66266 96 0x116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1479388670363603160, 1479245416776593760⟩ ⟨-1854898647585475380, 1854685056375723180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c15t4 := traceStep (rowOf 41) steps 15 5224601 43259 93 0x100100100200400901202404808f11e00147e00130430400148e00124b24b0013120012db40040000125a25900125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400 ⟨-1854898647585475380, 1854685056375723180⟩ ⟨-2131105780435714740, 2130836265747120120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done15 : PLift (Completed (rowOf 41) steps 15 4828870 5267860) :=
  ⟨finishTrace ⟨-388690232819958300, 388669318493886360⟩ (by decide +kernel)
    (Trail.add (Trail.add c15t0.down c15t1.down) (Trail.add c15t2.down (Trail.add c15t3.down c15t4.down)))⟩
end
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify every physical step and the exact score passed between successive windows. -/

namespace Astra.P47
open Meter
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t0 := traceStep (rowOf 17) steps 16 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388696872248021400, 388675237960910460⟩ ⟨-668418999511322640, 668377552267510260⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t1 := traceStep (rowOf 17) steps 16 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668418999511322640, 668377552267510260⟩ ⟨-1053098443237147020, 1053017088660831840⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t2 := traceStep (rowOf 17) steps 16 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053098443237147020, 1053017088660831840⟩ ⟨-1479384776226510720, 1479243676107677340⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t3 := traceStep (rowOf 17) steps 16 5158335 66266 96 0x116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1479384776226510720, 1479243676107677340⟩ ⟨-1854894066122527500, 1854687178619197860⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c16t4 := traceStep (rowOf 17) steps 16 5224601 43259 96 0x100100100200400901202404808f11e00123f23f00130430400124724700124b24b0013120012db40020020000125a25900125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400 ⟨-1854894066122527500, 1854687178619197860⟩ ⟨-2131096075696058940, 2130827280099044940⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done16 : PLift (Completed (rowOf 17) steps 16 4828870 5267860) :=
  ⟨finishTrace ⟨-388696872248021400, 388675237960910460⟩ (by decide +kernel)
    (Trail.add (Trail.add c16t0.down c16t1.down) (Trail.add c16t2.down (Trail.add c16t3.down c16t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t0 := traceStep (rowOf 38) steps 17 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388697980317807300, 388678098321393720⟩ ⟨-668425395875717340, 668384054693811960⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t1 := traceStep (rowOf 38) steps 17 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668425395875717340, 668384054693811960⟩ ⟨-1053111264675193500, 1053030458987422020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t2 := traceStep (rowOf 38) steps 17 5066069 88818 96 0x8000010368000011324004004004004004000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053111264675193500, 1053030458987422020⟩ ⟨-1461255584920511100, 1461116705697172020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t3 := traceStep (rowOf 38) steps 17 5154887 64909 96 0x4000013dc0013e53e40013ec0012f62f60013fd3fc00140400130930800130f30f00103d40040000126d4004000010724004000012b34004000010ab4004000013493480014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e40017fa00157d ⟨-1461255584920511100, 1461116705697172020⟩ ⟨-1825706233774338300, 1825500403821773700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t4 := traceStep (rowOf 38) steps 17 5219796 44795 96 0x124724700124b24b0013120012db20020020020000125a25900125e25d00132b00119919819919800100e20020020020000134134100134600109a20020020020020020020020000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d60013204004000011664004000012af2ae400 ⟨-1825706233774338300, 1825500403821773700⟩ ⟨-2109473930513621700, 2109212092118122740⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c17t5 := traceStep (rowOf 38) steps 17 5264591 3269 18 0x100100100200400901202404808f11e00123f23f001182182304 ⟨-2109473930513621700, 2109212092118122740⟩ ⟨-2131151679226184580, 2130880777357841460⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done17 : PLift (Completed (rowOf 38) steps 17 4828870 5267860) :=
  ⟨finishTrace ⟨-388697980317807300, 388678098321393720⟩ (by decide +kernel)
    (Trail.add (Trail.add c17t0.down (Trail.add c17t1.down c17t2.down)) (Trail.add c17t3.down (Trail.add c17t4.down c17t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t0 := traceStep (rowOf 2) steps 18 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388692642446089800, 388672563713802060⟩ ⟨-668426626765575720, 668383068361824900⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t1 := traceStep (rowOf 2) steps 18 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668426626765575720, 668383068361824900⟩ ⟨-1053098881909378500, 1053015805939516020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t2 := traceStep (rowOf 2) steps 18 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053098881909378500, 1053015805939516020⟩ ⟨-1479388794730145040, 1479245584444608120⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t3 := traceStep (rowOf 2) steps 18 5158335 66266 96 0x116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1479388794730145040, 1479245584444608120⟩ ⟨-1854910017820224540, 1854702114315881880⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c18t4 := traceStep (rowOf 2) steps 18 5224601 43259 90 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400 ⟨-1854910017820224540, 1854702114315881880⟩ ⟨-2131119023946168900, 2130844723664762700⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done18 : PLift (Completed (rowOf 2) steps 18 4828870 5267860) :=
  ⟨finishTrace ⟨-388692642446089800, 388672563713802060⟩ (by decide +kernel)
    (Trail.add (Trail.add c18t0.down c18t1.down) (Trail.add c18t2.down (Trail.add c18t3.down c18t4.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t0 := traceStep (rowOf 10) steps 19 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388691962922153940, 388670531423252400⟩ ⟨-668432451254324400, 668390789775378600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t1 := traceStep (rowOf 10) steps 19 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668432451254324400, 668390789775378600⟩ ⟨-1053105578212086840, 1053022915040241180⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t2 := traceStep (rowOf 10) steps 19 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053105578212086840, 1053022915040241180⟩ ⟨-1479384929724875880, 1479246383901869520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t3 := traceStep (rowOf 10) steps 19 5158335 66266 96 0x116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1479384929724875880, 1479246383901869520⟩ ⟨-1854891252265417380, 1854685663824951720⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t4 := traceStep (rowOf 10) steps 19 5224601 43258 96 0x100100200400901202404808f11e00123f23f00130430400124724700124b24b0013120012db20020020020000125a25900125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400 ⟨-1854891252265417380, 1854685663824951720⟩ ⟨-2131087429754361540, 2130818390902417020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c19t5 := traceStep (rowOf 10) steps 19 5267859 1 1 0x1 ⟨-2131087429754361540, 2130818390902417020⟩ ⟨-2131093987656668160, 2130824979680199600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done19 : PLift (Completed (rowOf 10) steps 19 4828870 5267860) :=
  ⟨finishTrace ⟨-388691962922153940, 388670531423252400⟩ (by decide +kernel)
    (Trail.add (Trail.add c19t0.down (Trail.add c19t1.down c19t2.down)) (Trail.add c19t3.down (Trail.add c19t4.down c19t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t0 := traceStep (rowOf 3) steps 20 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388696371011671800, 388676081348837100⟩ ⟨-668438979535660200, 668397563505445620⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t1 := traceStep (rowOf 3) steps 20 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668438979535660200, 668397563505445620⟩ ⟨-1053116610050983380, 1053032857455087600⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t2 := traceStep (rowOf 3) steps 20 5066069 84667 96 0x11324004004004004004000012d900115a4004004004000010d34004000015f20014084004000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053116610050983380, 1053032857455087600⟩ ⟨-1439740377021184560, 1439604083325079980⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t3 := traceStep (rowOf 3) steps 20 5150736 60488 96 0x40400161100130f30f00103d40040000126d4004000010724004000012b34004000010ab40040000134934800146900156540040000124000136836700137036f00149d0012510013b540040000164c4004000012680014d70013a93a90013b33b200127a0013c03bf0013c93c80014cb4004000013e43e400129c0013f23f20013fd3fd00157d400400001036400400 ⟨-1439740377021184560, 1439604083325079980⟩ ⟨-1774509309752493720, 1774311415841194020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t4 := traceStep (rowOf 3) steps 20 5211224 53367 96 0x148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d4004000013dc0013e53e40013ec0012f62f60013fd3fc001 ⟨-1774509309752493720, 1774311415841194020⟩ ⟨-2109455418909373080, 2109189901132944000⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c20t5 := traceStep (rowOf 3) steps 20 5264591 3269 16 0x100100100200400901202404808f11e00147e001304304 ⟨-2109455418909373080, 2109189901132944000⟩ ⟨-2131119875870157060, 2130851679887059500⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done20 : PLift (Completed (rowOf 3) steps 20 4828870 5267860) :=
  ⟨finishTrace ⟨-388696371011671800, 388676081348837100⟩ (by decide +kernel)
    (Trail.add (Trail.add c20t0.down (Trail.add c20t1.down c20t2.down)) (Trail.add c20t3.down (Trail.add c20t4.down c20t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t0 := traceStep (rowOf 15) steps 21 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388695761803111140, 388675867626865980⟩ ⟨-668426406446156400, 668384299866447780⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t1 := traceStep (rowOf 15) steps 21 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668426406446156400, 668384299866447780⟩ ⟨-1053102020272828260, 1053019737971152560⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t2 := traceStep (rowOf 15) steps 21 5066069 91245 96 0x3fd00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053102020272828260, 1053019737971152560⟩ ⟨-1473982686109066560, 1473844306372657800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t3 := traceStep (rowOf 15) steps 21 5157314 63506 96 0x4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100130f30f00103d40040000126d4004000010724004000012b34004000010ab40040000169100146900156540040000124000136836700137036f00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000017c800129c0013f23f20013fd ⟨-1473982686109066560, 1473844306372657800⟩ ⟨-1831840415829202800, 1831632280340116800⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t4 := traceStep (rowOf 15) steps 21 5220820 46896 96 0x8f11e00123f23f00130430400124724700124b24b0013120012db40040000125a25900125e25d00132b00133133100100e20020040000134134100134600109a40040040020020000135d0011af0013630013fb2002004000013750011bb00137b0012292294004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d ⟨-1831840415829202800, 1831632280340116800⟩ ⟨-2130139485287503200, 2129874031439440440⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c21t5 := traceStep (rowOf 15) steps 21 5267716 144 9 0x1001001002004009012024048 ⟨-2130139485287503200, 2129874031439440440⟩ ⟨-2131102673886236400, 2130826176569614020⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done21 : PLift (Completed (rowOf 15) steps 21 4828870 5267860) :=
  ⟨finishTrace ⟨-388695761803111140, 388675867626865980⟩ (by decide +kernel)
    (Trail.add (Trail.add c21t0.down (Trail.add c21t1.down c21t2.down)) (Trail.add c21t3.down (Trail.add c21t4.down c21t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t0 := traceStep (rowOf 28) steps 22 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388692036787280100, 388670915604397860⟩ ⟨-668420333956707360, 668378974073062140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t1 := traceStep (rowOf 28) steps 22 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668420333956707360, 668378974073062140⟩ ⟨-1053112812813132120, 1053031736931748140⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t2 := traceStep (rowOf 28) steps 22 5066069 90223 96 0x57d4004000010368000011324004008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053112812813132120, 1053031736931748140⟩ ⟨-1468636069080184620, 1468495115726331420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t3 := traceStep (rowOf 28) steps 22 5156292 63504 96 0x4000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000013493480014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb4004000013e43e400129c0013f23f20013fd3fd001 ⟨-1468636069080184620, 1468495115726331420⟩ ⟨-1825692218577645600, 1825491132737667360⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t4 := traceStep (rowOf 28) steps 22 5219796 48061 96 0x200400901202404808f11e00147e00130430400148e00124b24b0013120012db4004000014b300125e25d00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d600132040040000116640040000155d400 ⟨-1825692218577645600, 1825491132737667360⟩ ⟨-2131103411630060280, 2130829016498080080⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c22t5 := traceStep (rowOf 28) steps 22 5267857 3 3 0x1001001 ⟨-2131103411630060280, 2130829016498080080⟩ ⟨-2131122828685160940, 2130849656762087520⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done22 : PLift (Completed (rowOf 28) steps 22 4828870 5267860) :=
  ⟨finishTrace ⟨-388692036787280100, 388670915604397860⟩ (by decide +kernel)
    (Trail.add (Trail.add c22t0.down (Trail.add c22t1.down c22t2.down)) (Trail.add c22t3.down (Trail.add c22t4.down c22t5.down)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t0 := traceStep (rowOf 46) steps 23 4828870 123359 96 0x80080080080080000104580000116380080080000124980080080000120d8008000013ed8008008000015048008008000011ed8000013bc8008008008008008000012ca8000011598008008008000017178008000016fb8008008008008008008008008008000012d68008008000015c980000145f80080080000169a8000013b51da0ed07703b01e00f007004002001 ⟨-388689436753567320, 388670428880017200⟩ ⟨-668422553910200460, 668379623674409640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t1 := traceStep (rowOf 46) steps 23 4952229 113840 96 0x5c680080000156080000102e8008008008000011748000014c60011a38000012c18008008008000011dc8008008000015470012ac80000104e8008000015830010cc80080000112f8008000011968008000016478008008000016330012ef8008000014e480000168700153d80000113080080080080080000139b8008008008008000017840017468000017c100100c ⟨-668422553910200460, 668379623674409640⟩ ⟨-1053105668906733540, 1053020792843229420⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t2 := traceStep (rowOf 46) steps 23 5066069 92266 96 0x7fa00157d8000010368000011328008008000012d900115a8008000010d38000015f20014088000016160014558000012e480080000166700133900167c0015268000012048000016c000123f80000137100117b80080000138b0011fc8008000016b58000017770017288000013928000017d10013e180000141380000106980080000148c80000107c800001446001 ⟨-1053105668906733540, 1053020792843229420⟩ ⟨-1479384035302925220, 1479243277456037100⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t3 := traceStep (rowOf 46) steps 23 5158335 66266 96 0x116640040000155d4004000013dc0013e53e40013ec0015ec0013fd3fc00140400161100161e00103d40040000126d4004000010724004000012b34004000010ab4004000016910014690015654004000012400016cf0016df00149d0012510013b540040000164c4004000012680014d700175200176500127a00177f0017910014cb8000017c800129c0017e4001 ⟨-1479384035302925220, 1479243277456037100⟩ ⟨-1854911805453416640, 1854704220168288300⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private noncomputable def c23t4 := traceStep (rowOf 46) steps 23 5224601 43259 90 0x100100100200400901202404808f11e00147e00130430400148e0014960013120012db4004000014b30014bb00132b00133133100100e40040000134134100134600109a40040040040000135d0011af0013630013fb4004000013750011bb00137b0014524004000010ed4004000011cb00139c0011cf00111f4004000011d6001320400400 ⟨-1854911805453416640, 1854704220168288300⟩ ⟨-2131106797597527960, 2130841300844693640⟩ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
noncomputable def done23 : PLift (Completed (rowOf 46) steps 23 4828870 5267860) :=
  ⟨finishTrace ⟨-388689436753567320, 388670428880017200⟩ (by decide +kernel)
    (Trail.add (Trail.add c23t0.down c23t1.down) (Trail.add c23t2.down (Trail.add c23t3.down c23t4.down)))⟩
end
end Astra.P47
end
