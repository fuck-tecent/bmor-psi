import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LaneQ20
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.BridgeAndCheck
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q28Blocks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q28FacA
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q28FacB
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q36FacA
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.ThresholdSet2

/-!
The certified row family is adapted from Q28Checks, Taskdb224990207d55f40b279c8c,
1t1b5i7, commit 97e63d23f, Apache-2.0. We retain the factor and histogram
certificates, rename the family, and use a separate grid below.
-/

namespace Even4AP.Quad28Bank
open Even4AP.GroupEven Even4AP.ScalarLayersEven Even4AP.SignedRowsEven Even4AP.FactorCycloEven Even4AP.TraceIdentitiesEven

private theorem hq : Even4AP.Good20 28 := by simp [Even4AP.Good20]

private noncomputable def fallbackLayer {k : ℕ} (p mIdx : ℕ) : LayerEven 28 p mIdx k where
  data r := Int.toNat (Int.emod (evaluationEven 28 p mIdx k r.val) (period20 28 k : ℤ))
  valid r := by
    have hp0 : (0 : ℤ) < period20 28 k := by exact_mod_cast period20_pos hq k
    have hnn : 0 ≤ Int.emod (evaluationEven 28 p mIdx k r.val) (period20 28 k : ℤ) := Int.emod_nonneg _ hp0.ne'
    have hcoe : ((Int.toNat (Int.emod (evaluationEven 28 p mIdx k r.val) (period20 28 k : ℤ)) : ℕ) : ℤ) = Int.emod (evaluationEven 28 p mIdx k r.val) (period20 28 k : ℤ) := Int.toNat_of_nonneg hnn
    rw [hcoe, Int.ModEq]
    exact Int.emod_emod _ _

private theorem hq_36 : Even4AP.Good20 36 := by simp [Even4AP.Good20]
private noncomputable def xferP0M0 {k : ℕ} (u : LayerEven 36 0 0 k) : LayerEven 28 0 0 k :=
  transferLayer hq_36 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP1M0 {k : ℕ} (u : LayerEven 36 1 0 k) : LayerEven 28 1 0 k :=
  transferLayer hq_36 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u

noncomputable def layers2 : (p mIdx : ℕ) → LayerEven 28 p mIdx 2
  | 0, 0 => xferP0M0 Q36FacP0M0.layer2
  | 0, 1 => Q28FacP0M1.layer2
  | 0, 2 => Q28FacP0M2.layer2
  | 0, 3 => Q28FacP0M3.layer2
  | 1, 0 => xferP1M0 Q36FacP1M0.layer2
  | 1, 1 => Q28FacP1M1.layer2
  | 1, 2 => Q28FacP1M2.layer2
  | 1, 3 => Q28FacP1M3.layer2
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c2 : Rows20 28 2 :=
  rows20 hq (combinedData20 layers2) (asValid20 hq layers2)

noncomputable def layers3 : (p mIdx : ℕ) → LayerEven 28 p mIdx 3
  | 0, 0 => xferP0M0 Q36FacP0M0.layer3
  | 0, 1 => Q28FacP0M1.layer3
  | 0, 2 => Q28FacP0M2.layer3
  | 0, 3 => Q28FacP0M3.layer3
  | 1, 0 => xferP1M0 Q36FacP1M0.layer3
  | 1, 1 => Q28FacP1M1.layer3
  | 1, 2 => Q28FacP1M2.layer3
  | 1, 3 => Q28FacP1M3.layer3
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c3 : Rows20 28 3 :=
  rows20 hq (combinedData20 layers3) (asValid20 hq layers3)

noncomputable def layers4 : (p mIdx : ℕ) → LayerEven 28 p mIdx 4
  | 0, 0 => xferP0M0 Q36FacP0M0.layer4
  | 0, 1 => Q28FacP0M1.layer4
  | 0, 2 => Q28FacP0M2.layer4
  | 0, 3 => Q28FacP0M3.layer4
  | 1, 0 => xferP1M0 Q36FacP1M0.layer4
  | 1, 1 => Q28FacP1M1.layer4
  | 1, 2 => Q28FacP1M2.layer4
  | 1, 3 => Q28FacP1M3.layer4
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c4 : Rows20 28 4 :=
  rows20 hq (combinedData20 layers4) (asValid20 hq layers4)

noncomputable def layers5 : (p mIdx : ℕ) → LayerEven 28 p mIdx 5
  | 0, 0 => xferP0M0 Q36FacP0M0.layer5
  | 0, 1 => Q28FacP0M1.layer5
  | 0, 2 => Q28FacP0M2.layer5
  | 0, 3 => Q28FacP0M3.layer5
  | 1, 0 => xferP1M0 Q36FacP1M0.layer5
  | 1, 1 => Q28FacP1M1.layer5
  | 1, 2 => Q28FacP1M2.layer5
  | 1, 3 => Q28FacP1M3.layer5
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c5 : Rows20 28 5 :=
  rows20 hq (combinedData20 layers5) (asValid20 hq layers5)

noncomputable def layers6 : (p mIdx : ℕ) → LayerEven 28 p mIdx 6
  | 0, 0 => xferP0M0 Q36FacP0M0.layer6
  | 0, 1 => Q28FacP0M1.layer6
  | 0, 2 => Q28FacP0M2.layer6
  | 0, 3 => Q28FacP0M3.layer6
  | 1, 0 => xferP1M0 Q36FacP1M0.layer6
  | 1, 1 => Q28FacP1M1.layer6
  | 1, 2 => Q28FacP1M2.layer6
  | 1, 3 => Q28FacP1M3.layer6
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c6 : Rows20 28 6 :=
  rows20 hq (combinedData20 layers6) (asValid20 hq layers6)

noncomputable def layers7 : (p mIdx : ℕ) → LayerEven 28 p mIdx 7
  | 0, 0 => xferP0M0 Q36FacP0M0.layer7
  | 0, 1 => Q28FacP0M1.layer7
  | 0, 2 => Q28FacP0M2.layer7
  | 0, 3 => Q28FacP0M3.layer7
  | 1, 0 => xferP1M0 Q36FacP1M0.layer7
  | 1, 1 => Q28FacP1M1.layer7
  | 1, 2 => Q28FacP1M2.layer7
  | 1, 3 => Q28FacP1M3.layer7
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c7 : Rows20 28 7 :=
  rows20 hq (combinedData20 layers7) (asValid20 hq layers7)

noncomputable def family : Family20 28 where
  rows
    | ⟨0, _⟩ => Q28Hist.c1
    | ⟨1, _⟩ => c2
    | ⟨2, _⟩ => c3
    | ⟨3, _⟩ => c4
    | ⟨4, _⟩ => c5
    | ⟨5, _⟩ => c6
    | ⟨6, _⟩ => c7
  scalar m := Even4AP.ScalarExt.scalarOf20 hq (m.val + 1) (by omega) (by omega)

end Even4AP.Quad28Bank

/-!
The residue check layout and the reduced classes come from Even4AP,
Taskdb224990207d55f40b279c8c, 1t1b5i7, 97e63d23f, Apache-2.0.
The comparisons below are for the new strict grid and both signed bounds.
-/
namespace QuadAP.Cert28
open Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate0 : {_u : PUnit // Q20Joint.run Quad28Bank.family 0 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate1 : {_u : PUnit // Q20Joint.run Quad28Bank.family 1 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate2 : {_u : PUnit // Q20Joint.run Quad28Bank.family 2 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate3 : {_u : PUnit // Q20Joint.run Quad28Bank.family 3 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate4 : {_u : PUnit // Q20Joint.run Quad28Bank.family 4 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate5 : {_u : PUnit // Q20Joint.run Quad28Bank.family 5 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate6 : {_u : PUnit // Q20Joint.run Quad28Bank.family 6 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate7 : {_u : PUnit // Q20Joint.run Quad28Bank.family 7 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate8 : {_u : PUnit // Q20Joint.run Quad28Bank.family 8 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate9 : {_u : PUnit // Q20Joint.run Quad28Bank.family 9 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate10 : {_u : PUnit // Q20Joint.run Quad28Bank.family 10 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate11 : {_u : PUnit // Q20Joint.run Quad28Bank.family 11 (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem covered {a : ℕ} (ha : a < 28) (hc : a.Coprime 28) : LaneBridge.Covered 28 a := by
  have hm : Good20 28 := by unfold Good20; decide
  obtain ⟨hr, eqn⟩ := cls_spec hm hc
  have he : res 28 (cls 28 a) = a := eqn.trans (Nat.mod_eq_of_lt ha)
  have all (c : ℕ) (bound : c < 12) : Q20Joint.run Quad28Bank.family c (LaneCheck.batch (4*width 28) (Q20Word.N 28) Th28.thr) = true := by
    interval_cases c
    · exact gate0.property
    · exact gate1.property
    · exact gate2.property
    · exact gate3.property
    · exact gate4.property
    · exact gate5.property
    · exact gate6.property
    · exact gate7.property
    · exact gate8.property
    · exact gate9.property
    · exact gate10.property
    · exact gate11.property
  rw [← he]
  exact LaneBridge.q20 hm hr Quad28Bank.family Th28.certified (all _ hr)

end QuadAP.Cert28
