import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LaneQ20
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.BridgeAndCheck
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q84Blocks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q84Fac
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q52FacA
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q56FacA
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q56FacB
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q72FacA
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q72FacB
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.ThresholdSet5

/-!
The certified row family is adapted from Q84Checks, Taskdb224990207d55f40b279c8c,
1t1b5i7, commit 97e63d23f, Apache-2.0. We retain the factor and histogram
certificates, rename the family, and use a separate grid below.
-/

namespace Even4AP.Quad84Bank
open Even4AP.GroupEven Even4AP.ScalarLayersEven Even4AP.SignedRowsEven Even4AP.FactorCycloEven Even4AP.TraceIdentitiesEven

private theorem hq : Even4AP.Good20 84 := by simp [Even4AP.Good20]

private noncomputable def fallbackLayer {k : ℕ} (p mIdx : ℕ) : LayerEven 84 p mIdx k where
  data r := Int.toNat (Int.emod (evaluationEven 84 p mIdx k r.val) (period20 84 k : ℤ))
  valid r := by
    have hp0 : (0 : ℤ) < period20 84 k := by exact_mod_cast period20_pos hq k
    have hnn : 0 ≤ Int.emod (evaluationEven 84 p mIdx k r.val) (period20 84 k : ℤ) := Int.emod_nonneg _ hp0.ne'
    have hcoe : ((Int.toNat (Int.emod (evaluationEven 84 p mIdx k r.val) (period20 84 k : ℤ)) : ℕ) : ℤ) = Int.emod (evaluationEven 84 p mIdx k r.val) (period20 84 k : ℤ) := Int.toNat_of_nonneg hnn
    rw [hcoe, Int.ModEq]
    exact Int.emod_emod _ _

private theorem hq_52 : Even4AP.Good20 52 := by simp [Even4AP.Good20]
private theorem hq_56 : Even4AP.Good20 56 := by simp [Even4AP.Good20]
private theorem hq_72 : Even4AP.Good20 72 := by simp [Even4AP.Good20]
private noncomputable def xferP0M0 {k : ℕ} (u : LayerEven 52 0 0 k) : LayerEven 84 0 0 k :=
  transferLayer hq_52 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP0M1 {k : ℕ} (u : LayerEven 56 0 1 k) : LayerEven 84 0 1 k :=
  transferLayer hq_56 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP0M2 {k : ℕ} (u : LayerEven 56 0 2 k) : LayerEven 84 0 2 k :=
  transferLayer hq_56 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP0M3 {k : ℕ} (u : LayerEven 56 0 3 k) : LayerEven 84 0 3 k :=
  transferLayer hq_56 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP1M0 {k : ℕ} (u : LayerEven 52 1 0 k) : LayerEven 84 1 0 k :=
  transferLayer hq_52 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP1M1 {k : ℕ} (u : LayerEven 56 1 1 k) : LayerEven 84 1 1 k :=
  transferLayer hq_56 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP1M2 {k : ℕ} (u : LayerEven 56 1 2 k) : LayerEven 84 1 2 k :=
  transferLayer hq_56 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP1M3 {k : ℕ} (u : LayerEven 56 1 3 k) : LayerEven 84 1 3 k :=
  transferLayer hq_56 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP2M0 {k : ℕ} (u : LayerEven 72 0 1 k) : LayerEven 84 2 0 k :=
  transferLayer hq_72 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP3M0 {k : ℕ} (u : LayerEven 72 1 1 k) : LayerEven 84 3 0 k :=
  transferLayer hq_72 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u

noncomputable def layers2 : (p mIdx : ℕ) → LayerEven 84 p mIdx 2
  | 0, 0 => xferP0M0 Q52FacP0M0.layer2
  | 0, 1 => xferP0M1 Q56FacP0M1.layer2
  | 0, 2 => xferP0M2 Q56FacP0M2.layer2
  | 0, 3 => xferP0M3 Q56FacP0M3.layer2
  | 1, 0 => xferP1M0 Q52FacP1M0.layer2
  | 1, 1 => xferP1M1 Q56FacP1M1.layer2
  | 1, 2 => xferP1M2 Q56FacP1M2.layer2
  | 1, 3 => xferP1M3 Q56FacP1M3.layer2
  | 2, 0 => xferP2M0 Q72FacP0M1.layer2
  | 2, 1 => Q84FacP2M1.layer2
  | 2, 2 => Q84FacP2M2.layer2
  | 2, 3 => Q84FacP2M3.layer2
  | 3, 0 => xferP3M0 Q72FacP1M1.layer2
  | 3, 1 => Q84FacP3M1.layer2
  | 3, 2 => Q84FacP3M2.layer2
  | 3, 3 => Q84FacP3M3.layer2
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c2 : Rows20 84 2 :=
  rows20 hq (combinedData20 layers2) (asValid20 hq layers2)

noncomputable def layers3 : (p mIdx : ℕ) → LayerEven 84 p mIdx 3
  | 0, 0 => xferP0M0 Q52FacP0M0.layer3
  | 0, 1 => xferP0M1 Q56FacP0M1.layer3
  | 0, 2 => xferP0M2 Q56FacP0M2.layer3
  | 0, 3 => xferP0M3 Q56FacP0M3.layer3
  | 1, 0 => xferP1M0 Q52FacP1M0.layer3
  | 1, 1 => xferP1M1 Q56FacP1M1.layer3
  | 1, 2 => xferP1M2 Q56FacP1M2.layer3
  | 1, 3 => xferP1M3 Q56FacP1M3.layer3
  | 2, 0 => xferP2M0 Q72FacP0M1.layer3
  | 2, 1 => Q84FacP2M1.layer3
  | 2, 2 => Q84FacP2M2.layer3
  | 2, 3 => Q84FacP2M3.layer3
  | 3, 0 => xferP3M0 Q72FacP1M1.layer3
  | 3, 1 => Q84FacP3M1.layer3
  | 3, 2 => Q84FacP3M2.layer3
  | 3, 3 => Q84FacP3M3.layer3
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c3 : Rows20 84 3 :=
  rows20 hq (combinedData20 layers3) (asValid20 hq layers3)

noncomputable def layers4 : (p mIdx : ℕ) → LayerEven 84 p mIdx 4
  | 0, 0 => xferP0M0 Q52FacP0M0.layer4
  | 0, 1 => xferP0M1 Q56FacP0M1.layer4
  | 0, 2 => xferP0M2 Q56FacP0M2.layer4
  | 0, 3 => xferP0M3 Q56FacP0M3.layer4
  | 1, 0 => xferP1M0 Q52FacP1M0.layer4
  | 1, 1 => xferP1M1 Q56FacP1M1.layer4
  | 1, 2 => xferP1M2 Q56FacP1M2.layer4
  | 1, 3 => xferP1M3 Q56FacP1M3.layer4
  | 2, 0 => xferP2M0 Q72FacP0M1.layer4
  | 2, 1 => Q84FacP2M1.layer4
  | 2, 2 => Q84FacP2M2.layer4
  | 2, 3 => Q84FacP2M3.layer4
  | 3, 0 => xferP3M0 Q72FacP1M1.layer4
  | 3, 1 => Q84FacP3M1.layer4
  | 3, 2 => Q84FacP3M2.layer4
  | 3, 3 => Q84FacP3M3.layer4
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c4 : Rows20 84 4 :=
  rows20 hq (combinedData20 layers4) (asValid20 hq layers4)

noncomputable def layers5 : (p mIdx : ℕ) → LayerEven 84 p mIdx 5
  | 0, 0 => xferP0M0 Q52FacP0M0.layer5
  | 0, 1 => xferP0M1 Q56FacP0M1.layer5
  | 0, 2 => xferP0M2 Q56FacP0M2.layer5
  | 0, 3 => xferP0M3 Q56FacP0M3.layer5
  | 1, 0 => xferP1M0 Q52FacP1M0.layer5
  | 1, 1 => xferP1M1 Q56FacP1M1.layer5
  | 1, 2 => xferP1M2 Q56FacP1M2.layer5
  | 1, 3 => xferP1M3 Q56FacP1M3.layer5
  | 2, 0 => xferP2M0 Q72FacP0M1.layer5
  | 2, 1 => Q84FacP2M1.layer5
  | 2, 2 => Q84FacP2M2.layer5
  | 2, 3 => Q84FacP2M3.layer5
  | 3, 0 => xferP3M0 Q72FacP1M1.layer5
  | 3, 1 => Q84FacP3M1.layer5
  | 3, 2 => Q84FacP3M2.layer5
  | 3, 3 => Q84FacP3M3.layer5
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c5 : Rows20 84 5 :=
  rows20 hq (combinedData20 layers5) (asValid20 hq layers5)

noncomputable def layers6 : (p mIdx : ℕ) → LayerEven 84 p mIdx 6
  | 0, 0 => xferP0M0 Q52FacP0M0.layer6
  | 0, 1 => xferP0M1 Q56FacP0M1.layer6
  | 0, 2 => xferP0M2 Q56FacP0M2.layer6
  | 0, 3 => xferP0M3 Q56FacP0M3.layer6
  | 1, 0 => xferP1M0 Q52FacP1M0.layer6
  | 1, 1 => xferP1M1 Q56FacP1M1.layer6
  | 1, 2 => xferP1M2 Q56FacP1M2.layer6
  | 1, 3 => xferP1M3 Q56FacP1M3.layer6
  | 2, 0 => xferP2M0 Q72FacP0M1.layer6
  | 2, 1 => Q84FacP2M1.layer6
  | 2, 2 => Q84FacP2M2.layer6
  | 2, 3 => Q84FacP2M3.layer6
  | 3, 0 => xferP3M0 Q72FacP1M1.layer6
  | 3, 1 => Q84FacP3M1.layer6
  | 3, 2 => Q84FacP3M2.layer6
  | 3, 3 => Q84FacP3M3.layer6
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c6 : Rows20 84 6 :=
  rows20 hq (combinedData20 layers6) (asValid20 hq layers6)

noncomputable def layers7 : (p mIdx : ℕ) → LayerEven 84 p mIdx 7
  | 0, 0 => xferP0M0 Q52FacP0M0.layer7
  | 0, 1 => xferP0M1 Q56FacP0M1.layer7
  | 0, 2 => xferP0M2 Q56FacP0M2.layer7
  | 0, 3 => xferP0M3 Q56FacP0M3.layer7
  | 1, 0 => xferP1M0 Q52FacP1M0.layer7
  | 1, 1 => xferP1M1 Q56FacP1M1.layer7
  | 1, 2 => xferP1M2 Q56FacP1M2.layer7
  | 1, 3 => xferP1M3 Q56FacP1M3.layer7
  | 2, 0 => xferP2M0 Q72FacP0M1.layer7
  | 2, 1 => Q84FacP2M1.layer7
  | 2, 2 => Q84FacP2M2.layer7
  | 2, 3 => Q84FacP2M3.layer7
  | 3, 0 => xferP3M0 Q72FacP1M1.layer7
  | 3, 1 => Q84FacP3M1.layer7
  | 3, 2 => Q84FacP3M2.layer7
  | 3, 3 => Q84FacP3M3.layer7
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c7 : Rows20 84 7 :=
  rows20 hq (combinedData20 layers7) (asValid20 hq layers7)

noncomputable def family : Family20 84 where
  rows
    | ⟨0, _⟩ => Q84Hist.c1
    | ⟨1, _⟩ => c2
    | ⟨2, _⟩ => c3
    | ⟨3, _⟩ => c4
    | ⟨4, _⟩ => c5
    | ⟨5, _⟩ => c6
    | ⟨6, _⟩ => c7
  scalar m := Even4AP.ScalarExt.scalarOf20 hq (m.val + 1) (by omega) (by omega)

end Even4AP.Quad84Bank

/-!
The residue check layout and the reduced classes come from Even4AP,
Taskdb224990207d55f40b279c8c, 1t1b5i7, 97e63d23f, Apache-2.0.
The comparisons below are for the new strict grid and both signed bounds.
-/
namespace QuadAP.Cert84
open Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate0 : {_u : PUnit // Q20Joint.run Quad84Bank.family 0 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate1 : {_u : PUnit // Q20Joint.run Quad84Bank.family 1 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate2 : {_u : PUnit // Q20Joint.run Quad84Bank.family 2 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate3 : {_u : PUnit // Q20Joint.run Quad84Bank.family 3 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate4 : {_u : PUnit // Q20Joint.run Quad84Bank.family 4 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate5 : {_u : PUnit // Q20Joint.run Quad84Bank.family 5 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate6 : {_u : PUnit // Q20Joint.run Quad84Bank.family 6 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate7 : {_u : PUnit // Q20Joint.run Quad84Bank.family 7 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate8 : {_u : PUnit // Q20Joint.run Quad84Bank.family 8 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate9 : {_u : PUnit // Q20Joint.run Quad84Bank.family 9 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate10 : {_u : PUnit // Q20Joint.run Quad84Bank.family 10 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate11 : {_u : PUnit // Q20Joint.run Quad84Bank.family 11 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate12 : {_u : PUnit // Q20Joint.run Quad84Bank.family 12 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate13 : {_u : PUnit // Q20Joint.run Quad84Bank.family 13 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate14 : {_u : PUnit // Q20Joint.run Quad84Bank.family 14 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate15 : {_u : PUnit // Q20Joint.run Quad84Bank.family 15 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate16 : {_u : PUnit // Q20Joint.run Quad84Bank.family 16 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate17 : {_u : PUnit // Q20Joint.run Quad84Bank.family 17 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate18 : {_u : PUnit // Q20Joint.run Quad84Bank.family 18 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate19 : {_u : PUnit // Q20Joint.run Quad84Bank.family 19 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate20 : {_u : PUnit // Q20Joint.run Quad84Bank.family 20 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate21 : {_u : PUnit // Q20Joint.run Quad84Bank.family 21 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate22 : {_u : PUnit // Q20Joint.run Quad84Bank.family 22 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate23 : {_u : PUnit // Q20Joint.run Quad84Bank.family 23 (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem covered {a : ℕ} (ha : a < 84) (hc : a.Coprime 84) : LaneBridge.Covered 84 a := by
  have hm : Good20 84 := by unfold Good20; decide
  obtain ⟨hr, eqn⟩ := cls_spec hm hc
  have he : res 84 (cls 84 a) = a := eqn.trans (Nat.mod_eq_of_lt ha)
  have all (c : ℕ) (bound : c < 24) : Q20Joint.run Quad84Bank.family c (LaneCheck.batch (4*width 84) (Q20Word.N 84) Th84.thr) = true := by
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
    · exact gate12.property
    · exact gate13.property
    · exact gate14.property
    · exact gate15.property
    · exact gate16.property
    · exact gate17.property
    · exact gate18.property
    · exact gate19.property
    · exact gate20.property
    · exact gate21.property
    · exact gate22.property
    · exact gate23.property
  rw [← he]
  exact LaneBridge.q20 hm hr Quad84Bank.family Th84.certified (all _ hr)

end QuadAP.Cert84
