import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LaneQ20
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.BridgeAndCheck
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q80Blocks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q80FacA
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q80FacB
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q68FacA
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q96FacA
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q96FacB
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.ThresholdSet5

/-!
The certified row family is adapted from Q80Checks, Taskdb224990207d55f40b279c8c,
1t1b5i7, commit 97e63d23f, Apache-2.0. We retain the factor and histogram
certificates, rename the family, and use a separate grid below.
-/

namespace Even4AP.Quad80Bank
open Even4AP.GroupEven Even4AP.ScalarLayersEven Even4AP.SignedRowsEven Even4AP.FactorCycloEven Even4AP.TraceIdentitiesEven

private theorem hq : Even4AP.Good20 80 := by simp [Even4AP.Good20]

private noncomputable def fallbackLayer {k : ℕ} (p mIdx : ℕ) : LayerEven 80 p mIdx k where
  data r := Int.toNat (Int.emod (evaluationEven 80 p mIdx k r.val) (period20 80 k : ℤ))
  valid r := by
    have hp0 : (0 : ℤ) < period20 80 k := by exact_mod_cast period20_pos hq k
    have hnn : 0 ≤ Int.emod (evaluationEven 80 p mIdx k r.val) (period20 80 k : ℤ) := Int.emod_nonneg _ hp0.ne'
    have hcoe : ((Int.toNat (Int.emod (evaluationEven 80 p mIdx k r.val) (period20 80 k : ℤ)) : ℕ) : ℤ) = Int.emod (evaluationEven 80 p mIdx k r.val) (period20 80 k : ℤ) := Int.toNat_of_nonneg hnn
    rw [hcoe, Int.ModEq]
    exact Int.emod_emod _ _

private theorem hq_68 : Even4AP.Good20 68 := by simp [Even4AP.Good20]
private theorem hq_96 : Even4AP.Good20 96 := by simp [Even4AP.Good20]
private noncomputable def xferP0M0 {k : ℕ} (u : LayerEven 68 0 0 k) : LayerEven 80 0 0 k :=
  transferLayer hq_68 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP0M1 {k : ℕ} (u : LayerEven 96 0 1 k) : LayerEven 80 0 1 k :=
  transferLayer hq_96 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP0M4 {k : ℕ} (u : LayerEven 96 0 2 k) : LayerEven 80 0 4 k :=
  transferLayer hq_96 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP1M0 {k : ℕ} (u : LayerEven 68 1 0 k) : LayerEven 80 1 0 k :=
  transferLayer hq_68 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP1M1 {k : ℕ} (u : LayerEven 96 1 1 k) : LayerEven 80 1 1 k :=
  transferLayer hq_96 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u
private noncomputable def xferP1M4 {k : ℕ} (u : LayerEven 96 1 2 k) : LayerEven 80 1 4 k :=
  transferLayer hq_96 hq (by decide)
    (period20_dvd_of_le (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide +kernel) u

noncomputable def layers2 : (p mIdx : ℕ) → LayerEven 80 p mIdx 2
  | 0, 0 => xferP0M0 Q68FacP0M0.layer2
  | 0, 1 => xferP0M1 Q96FacP0M1.layer2
  | 0, 2 => Q80FacP0M2.layer2
  | 0, 3 => Q80FacP0M3.layer2
  | 0, 4 => xferP0M4 Q96FacP0M2.layer2
  | 0, 5 => Q80FacP0M5.layer2
  | 0, 6 => Q80FacP0M6.layer2
  | 0, 7 => Q80FacP0M7.layer2
  | 0, 8 => Q80FacP0M8.layer2
  | 0, 9 => Q80FacP0M9.layer2
  | 1, 0 => xferP1M0 Q68FacP1M0.layer2
  | 1, 1 => xferP1M1 Q96FacP1M1.layer2
  | 1, 2 => Q80FacP1M2.layer2
  | 1, 3 => Q80FacP1M3.layer2
  | 1, 4 => xferP1M4 Q96FacP1M2.layer2
  | 1, 5 => Q80FacP1M5.layer2
  | 1, 6 => Q80FacP1M6.layer2
  | 1, 7 => Q80FacP1M7.layer2
  | 1, 8 => Q80FacP1M8.layer2
  | 1, 9 => Q80FacP1M9.layer2
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c2 : Rows20 80 2 :=
  rows20 hq (combinedData20 layers2) (asValid20 hq layers2)

noncomputable def layers3 : (p mIdx : ℕ) → LayerEven 80 p mIdx 3
  | 0, 0 => xferP0M0 Q68FacP0M0.layer3
  | 0, 1 => xferP0M1 Q96FacP0M1.layer3
  | 0, 2 => Q80FacP0M2.layer3
  | 0, 3 => Q80FacP0M3.layer3
  | 0, 4 => xferP0M4 Q96FacP0M2.layer3
  | 0, 5 => Q80FacP0M5.layer3
  | 0, 6 => Q80FacP0M6.layer3
  | 0, 7 => Q80FacP0M7.layer3
  | 0, 8 => Q80FacP0M8.layer3
  | 0, 9 => Q80FacP0M9.layer3
  | 1, 0 => xferP1M0 Q68FacP1M0.layer3
  | 1, 1 => xferP1M1 Q96FacP1M1.layer3
  | 1, 2 => Q80FacP1M2.layer3
  | 1, 3 => Q80FacP1M3.layer3
  | 1, 4 => xferP1M4 Q96FacP1M2.layer3
  | 1, 5 => Q80FacP1M5.layer3
  | 1, 6 => Q80FacP1M6.layer3
  | 1, 7 => Q80FacP1M7.layer3
  | 1, 8 => Q80FacP1M8.layer3
  | 1, 9 => Q80FacP1M9.layer3
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c3 : Rows20 80 3 :=
  rows20 hq (combinedData20 layers3) (asValid20 hq layers3)

noncomputable def layers4 : (p mIdx : ℕ) → LayerEven 80 p mIdx 4
  | 0, 0 => xferP0M0 Q68FacP0M0.layer4
  | 0, 1 => xferP0M1 Q96FacP0M1.layer4
  | 0, 2 => Q80FacP0M2.layer4
  | 0, 3 => Q80FacP0M3.layer4
  | 0, 4 => xferP0M4 Q96FacP0M2.layer4
  | 0, 5 => Q80FacP0M5.layer4
  | 0, 6 => Q80FacP0M6.layer4
  | 0, 7 => Q80FacP0M7.layer4
  | 0, 8 => Q80FacP0M8.layer4
  | 0, 9 => Q80FacP0M9.layer4
  | 1, 0 => xferP1M0 Q68FacP1M0.layer4
  | 1, 1 => xferP1M1 Q96FacP1M1.layer4
  | 1, 2 => Q80FacP1M2.layer4
  | 1, 3 => Q80FacP1M3.layer4
  | 1, 4 => xferP1M4 Q96FacP1M2.layer4
  | 1, 5 => Q80FacP1M5.layer4
  | 1, 6 => Q80FacP1M6.layer4
  | 1, 7 => Q80FacP1M7.layer4
  | 1, 8 => Q80FacP1M8.layer4
  | 1, 9 => Q80FacP1M9.layer4
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c4 : Rows20 80 4 :=
  rows20 hq (combinedData20 layers4) (asValid20 hq layers4)

noncomputable def layers5 : (p mIdx : ℕ) → LayerEven 80 p mIdx 5
  | 0, 0 => xferP0M0 Q68FacP0M0.layer5
  | 0, 1 => xferP0M1 Q96FacP0M1.layer5
  | 0, 2 => Q80FacP0M2.layer5
  | 0, 3 => Q80FacP0M3.layer5
  | 0, 4 => xferP0M4 Q96FacP0M2.layer5
  | 0, 5 => Q80FacP0M5.layer5
  | 0, 6 => Q80FacP0M6.layer5
  | 0, 7 => Q80FacP0M7.layer5
  | 0, 8 => Q80FacP0M8.layer5
  | 0, 9 => Q80FacP0M9.layer5
  | 1, 0 => xferP1M0 Q68FacP1M0.layer5
  | 1, 1 => xferP1M1 Q96FacP1M1.layer5
  | 1, 2 => Q80FacP1M2.layer5
  | 1, 3 => Q80FacP1M3.layer5
  | 1, 4 => xferP1M4 Q96FacP1M2.layer5
  | 1, 5 => Q80FacP1M5.layer5
  | 1, 6 => Q80FacP1M6.layer5
  | 1, 7 => Q80FacP1M7.layer5
  | 1, 8 => Q80FacP1M8.layer5
  | 1, 9 => Q80FacP1M9.layer5
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c5 : Rows20 80 5 :=
  rows20 hq (combinedData20 layers5) (asValid20 hq layers5)

noncomputable def layers6 : (p mIdx : ℕ) → LayerEven 80 p mIdx 6
  | 0, 0 => xferP0M0 Q68FacP0M0.layer6
  | 0, 1 => xferP0M1 Q96FacP0M1.layer6
  | 0, 2 => Q80FacP0M2.layer6
  | 0, 3 => Q80FacP0M3.layer6
  | 0, 4 => xferP0M4 Q96FacP0M2.layer6
  | 0, 5 => Q80FacP0M5.layer6
  | 0, 6 => Q80FacP0M6.layer6
  | 0, 7 => Q80FacP0M7.layer6
  | 0, 8 => Q80FacP0M8.layer6
  | 0, 9 => Q80FacP0M9.layer6
  | 1, 0 => xferP1M0 Q68FacP1M0.layer6
  | 1, 1 => xferP1M1 Q96FacP1M1.layer6
  | 1, 2 => Q80FacP1M2.layer6
  | 1, 3 => Q80FacP1M3.layer6
  | 1, 4 => xferP1M4 Q96FacP1M2.layer6
  | 1, 5 => Q80FacP1M5.layer6
  | 1, 6 => Q80FacP1M6.layer6
  | 1, 7 => Q80FacP1M7.layer6
  | 1, 8 => Q80FacP1M8.layer6
  | 1, 9 => Q80FacP1M9.layer6
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c6 : Rows20 80 6 :=
  rows20 hq (combinedData20 layers6) (asValid20 hq layers6)

noncomputable def layers7 : (p mIdx : ℕ) → LayerEven 80 p mIdx 7
  | 0, 0 => xferP0M0 Q68FacP0M0.layer7
  | 0, 1 => xferP0M1 Q96FacP0M1.layer7
  | 0, 2 => Q80FacP0M2.layer7
  | 0, 3 => Q80FacP0M3.layer7
  | 0, 4 => xferP0M4 Q96FacP0M2.layer7
  | 0, 5 => Q80FacP0M5.layer7
  | 0, 6 => Q80FacP0M6.layer7
  | 0, 7 => Q80FacP0M7.layer7
  | 0, 8 => Q80FacP0M8.layer7
  | 0, 9 => Q80FacP0M9.layer7
  | 1, 0 => xferP1M0 Q68FacP1M0.layer7
  | 1, 1 => xferP1M1 Q96FacP1M1.layer7
  | 1, 2 => Q80FacP1M2.layer7
  | 1, 3 => Q80FacP1M3.layer7
  | 1, 4 => xferP1M4 Q96FacP1M2.layer7
  | 1, 5 => Q80FacP1M5.layer7
  | 1, 6 => Q80FacP1M6.layer7
  | 1, 7 => Q80FacP1M7.layer7
  | 1, 8 => Q80FacP1M8.layer7
  | 1, 9 => Q80FacP1M9.layer7
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c7 : Rows20 80 7 :=
  rows20 hq (combinedData20 layers7) (asValid20 hq layers7)

noncomputable def family : Family20 80 where
  rows
    | ⟨0, _⟩ => Q80Hist.c1
    | ⟨1, _⟩ => c2
    | ⟨2, _⟩ => c3
    | ⟨3, _⟩ => c4
    | ⟨4, _⟩ => c5
    | ⟨5, _⟩ => c6
    | ⟨6, _⟩ => c7
  scalar m := Even4AP.ScalarExt.scalarOf20 hq (m.val + 1) (by omega) (by omega)

end Even4AP.Quad80Bank

/-!
The residue check layout and the reduced classes come from Even4AP,
Taskdb224990207d55f40b279c8c, 1t1b5i7, 97e63d23f, Apache-2.0.
The comparisons below are for the new strict grid and both signed bounds.
-/
namespace QuadAP.Cert80
open Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate0 : {_u : PUnit // Q20Joint.run Quad80Bank.family 0 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate1 : {_u : PUnit // Q20Joint.run Quad80Bank.family 1 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate2 : {_u : PUnit // Q20Joint.run Quad80Bank.family 2 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate3 : {_u : PUnit // Q20Joint.run Quad80Bank.family 3 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate4 : {_u : PUnit // Q20Joint.run Quad80Bank.family 4 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate5 : {_u : PUnit // Q20Joint.run Quad80Bank.family 5 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate6 : {_u : PUnit // Q20Joint.run Quad80Bank.family 6 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate7 : {_u : PUnit // Q20Joint.run Quad80Bank.family 7 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate8 : {_u : PUnit // Q20Joint.run Quad80Bank.family 8 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate9 : {_u : PUnit // Q20Joint.run Quad80Bank.family 9 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate10 : {_u : PUnit // Q20Joint.run Quad80Bank.family 10 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate11 : {_u : PUnit // Q20Joint.run Quad80Bank.family 11 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate12 : {_u : PUnit // Q20Joint.run Quad80Bank.family 12 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate13 : {_u : PUnit // Q20Joint.run Quad80Bank.family 13 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate14 : {_u : PUnit // Q20Joint.run Quad80Bank.family 14 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate15 : {_u : PUnit // Q20Joint.run Quad80Bank.family 15 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate16 : {_u : PUnit // Q20Joint.run Quad80Bank.family 16 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate17 : {_u : PUnit // Q20Joint.run Quad80Bank.family 17 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate18 : {_u : PUnit // Q20Joint.run Quad80Bank.family 18 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate19 : {_u : PUnit // Q20Joint.run Quad80Bank.family 19 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate20 : {_u : PUnit // Q20Joint.run Quad80Bank.family 20 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate21 : {_u : PUnit // Q20Joint.run Quad80Bank.family 21 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate22 : {_u : PUnit // Q20Joint.run Quad80Bank.family 22 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate23 : {_u : PUnit // Q20Joint.run Quad80Bank.family 23 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate24 : {_u : PUnit // Q20Joint.run Quad80Bank.family 24 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate25 : {_u : PUnit // Q20Joint.run Quad80Bank.family 25 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate26 : {_u : PUnit // Q20Joint.run Quad80Bank.family 26 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate27 : {_u : PUnit // Q20Joint.run Quad80Bank.family 27 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate28 : {_u : PUnit // Q20Joint.run Quad80Bank.family 28 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate29 : {_u : PUnit // Q20Joint.run Quad80Bank.family 29 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate30 : {_u : PUnit // Q20Joint.run Quad80Bank.family 30 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate31 : {_u : PUnit // Q20Joint.run Quad80Bank.family 31 (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem covered {a : ℕ} (ha : a < 80) (hc : a.Coprime 80) : LaneBridge.Covered 80 a := by
  have hm : Good20 80 := by unfold Good20; decide
  obtain ⟨hr, eqn⟩ := cls_spec hm hc
  have he : res 80 (cls 80 a) = a := eqn.trans (Nat.mod_eq_of_lt ha)
  have all (c : ℕ) (bound : c < 32) : Q20Joint.run Quad80Bank.family c (LaneCheck.batch (4*width 80) (Q20Word.N 80) Th80.thr) = true := by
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
    · exact gate24.property
    · exact gate25.property
    · exact gate26.property
    · exact gate27.property
    · exact gate28.property
    · exact gate29.property
    · exact gate30.property
    · exact gate31.property
  rw [← he]
  exact LaneBridge.q20 hm hr Quad80Bank.family Th80.certified (all _ hr)

end QuadAP.Cert80
