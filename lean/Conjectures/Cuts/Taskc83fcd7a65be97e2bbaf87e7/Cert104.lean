import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LaneQ20
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q104Blocks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q104FacA
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q104FacB
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q104FacC
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.ThresholdSet6

/-!
The certified row family is adapted from Q104Checks, Taskdb224990207d55f40b279c8c,
1t1b5i7, commit 97e63d23f, Apache-2.0. We retain the factor and histogram
certificates, rename the family, and use a separate grid below.
-/

namespace Even4AP.Quad104Bank
open Even4AP.GroupEven Even4AP.ScalarLayersEven Even4AP.SignedRowsEven Even4AP.FactorCycloEven Even4AP.TraceIdentitiesEven

private theorem hq : Even4AP.Good20 104 := by simp [Even4AP.Good20]

private noncomputable def fallbackLayer {k : ℕ} (p mIdx : ℕ) : LayerEven 104 p mIdx k where
  data r := Int.toNat (Int.emod (evaluationEven 104 p mIdx k r.val) (period20 104 k : ℤ))
  valid r := by
    have hp0 : (0 : ℤ) < period20 104 k := by exact_mod_cast period20_pos hq k
    have hnn : 0 ≤ Int.emod (evaluationEven 104 p mIdx k r.val) (period20 104 k : ℤ) := Int.emod_nonneg _ hp0.ne'
    have hcoe : ((Int.toNat (Int.emod (evaluationEven 104 p mIdx k r.val) (period20 104 k : ℤ)) : ℕ) : ℤ) = Int.emod (evaluationEven 104 p mIdx k r.val) (period20 104 k : ℤ) := Int.toNat_of_nonneg hnn
    rw [hcoe, Int.ModEq]
    exact Int.emod_emod _ _

noncomputable def layers2 : (p mIdx : ℕ) → LayerEven 104 p mIdx 2
  | 0, 0 => Q104FacP0M0.layer2
  | 0, 1 => Q104FacP0M1.layer2
  | 0, 2 => Q104FacP0M2.layer2
  | 0, 3 => Q104FacP0M3.layer2
  | 0, 4 => Q104FacP0M4.layer2
  | 0, 5 => Q104FacP0M5.layer2
  | 1, 0 => Q104FacP1M0.layer2
  | 1, 1 => Q104FacP1M1.layer2
  | 1, 2 => Q104FacP1M2.layer2
  | 1, 3 => Q104FacP1M3.layer2
  | 1, 4 => Q104FacP1M4.layer2
  | 1, 5 => Q104FacP1M5.layer2
  | 2, 0 => Q104FacP2M0.layer2
  | 2, 1 => Q104FacP2M1.layer2
  | 2, 2 => Q104FacP2M2.layer2
  | 2, 3 => Q104FacP2M3.layer2
  | 2, 4 => Q104FacP2M4.layer2
  | 2, 5 => Q104FacP2M5.layer2
  | 3, 0 => Q104FacP3M0.layer2
  | 3, 1 => Q104FacP3M1.layer2
  | 3, 2 => Q104FacP3M2.layer2
  | 3, 3 => Q104FacP3M3.layer2
  | 3, 4 => Q104FacP3M4.layer2
  | 3, 5 => Q104FacP3M5.layer2
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c2 : Rows20 104 2 :=
  rows20 hq (combinedData20 layers2) (asValid20 hq layers2)

noncomputable def layers3 : (p mIdx : ℕ) → LayerEven 104 p mIdx 3
  | 0, 0 => Q104FacP0M0.layer3
  | 0, 1 => Q104FacP0M1.layer3
  | 0, 2 => Q104FacP0M2.layer3
  | 0, 3 => Q104FacP0M3.layer3
  | 0, 4 => Q104FacP0M4.layer3
  | 0, 5 => Q104FacP0M5.layer3
  | 1, 0 => Q104FacP1M0.layer3
  | 1, 1 => Q104FacP1M1.layer3
  | 1, 2 => Q104FacP1M2.layer3
  | 1, 3 => Q104FacP1M3.layer3
  | 1, 4 => Q104FacP1M4.layer3
  | 1, 5 => Q104FacP1M5.layer3
  | 2, 0 => Q104FacP2M0.layer3
  | 2, 1 => Q104FacP2M1.layer3
  | 2, 2 => Q104FacP2M2.layer3
  | 2, 3 => Q104FacP2M3.layer3
  | 2, 4 => Q104FacP2M4.layer3
  | 2, 5 => Q104FacP2M5.layer3
  | 3, 0 => Q104FacP3M0.layer3
  | 3, 1 => Q104FacP3M1.layer3
  | 3, 2 => Q104FacP3M2.layer3
  | 3, 3 => Q104FacP3M3.layer3
  | 3, 4 => Q104FacP3M4.layer3
  | 3, 5 => Q104FacP3M5.layer3
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c3 : Rows20 104 3 :=
  rows20 hq (combinedData20 layers3) (asValid20 hq layers3)

noncomputable def layers4 : (p mIdx : ℕ) → LayerEven 104 p mIdx 4
  | 0, 0 => Q104FacP0M0.layer4
  | 0, 1 => Q104FacP0M1.layer4
  | 0, 2 => Q104FacP0M2.layer4
  | 0, 3 => Q104FacP0M3.layer4
  | 0, 4 => Q104FacP0M4.layer4
  | 0, 5 => Q104FacP0M5.layer4
  | 1, 0 => Q104FacP1M0.layer4
  | 1, 1 => Q104FacP1M1.layer4
  | 1, 2 => Q104FacP1M2.layer4
  | 1, 3 => Q104FacP1M3.layer4
  | 1, 4 => Q104FacP1M4.layer4
  | 1, 5 => Q104FacP1M5.layer4
  | 2, 0 => Q104FacP2M0.layer4
  | 2, 1 => Q104FacP2M1.layer4
  | 2, 2 => Q104FacP2M2.layer4
  | 2, 3 => Q104FacP2M3.layer4
  | 2, 4 => Q104FacP2M4.layer4
  | 2, 5 => Q104FacP2M5.layer4
  | 3, 0 => Q104FacP3M0.layer4
  | 3, 1 => Q104FacP3M1.layer4
  | 3, 2 => Q104FacP3M2.layer4
  | 3, 3 => Q104FacP3M3.layer4
  | 3, 4 => Q104FacP3M4.layer4
  | 3, 5 => Q104FacP3M5.layer4
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c4 : Rows20 104 4 :=
  rows20 hq (combinedData20 layers4) (asValid20 hq layers4)

noncomputable def layers5 : (p mIdx : ℕ) → LayerEven 104 p mIdx 5
  | 0, 0 => Q104FacP0M0.layer5
  | 0, 1 => Q104FacP0M1.layer5
  | 0, 2 => Q104FacP0M2.layer5
  | 0, 3 => Q104FacP0M3.layer5
  | 0, 4 => Q104FacP0M4.layer5
  | 0, 5 => Q104FacP0M5.layer5
  | 1, 0 => Q104FacP1M0.layer5
  | 1, 1 => Q104FacP1M1.layer5
  | 1, 2 => Q104FacP1M2.layer5
  | 1, 3 => Q104FacP1M3.layer5
  | 1, 4 => Q104FacP1M4.layer5
  | 1, 5 => Q104FacP1M5.layer5
  | 2, 0 => Q104FacP2M0.layer5
  | 2, 1 => Q104FacP2M1.layer5
  | 2, 2 => Q104FacP2M2.layer5
  | 2, 3 => Q104FacP2M3.layer5
  | 2, 4 => Q104FacP2M4.layer5
  | 2, 5 => Q104FacP2M5.layer5
  | 3, 0 => Q104FacP3M0.layer5
  | 3, 1 => Q104FacP3M1.layer5
  | 3, 2 => Q104FacP3M2.layer5
  | 3, 3 => Q104FacP3M3.layer5
  | 3, 4 => Q104FacP3M4.layer5
  | 3, 5 => Q104FacP3M5.layer5
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c5 : Rows20 104 5 :=
  rows20 hq (combinedData20 layers5) (asValid20 hq layers5)

noncomputable def layers6 : (p mIdx : ℕ) → LayerEven 104 p mIdx 6
  | 0, 0 => Q104FacP0M0.layer6
  | 0, 1 => Q104FacP0M1.layer6
  | 0, 2 => Q104FacP0M2.layer6
  | 0, 3 => Q104FacP0M3.layer6
  | 0, 4 => Q104FacP0M4.layer6
  | 0, 5 => Q104FacP0M5.layer6
  | 1, 0 => Q104FacP1M0.layer6
  | 1, 1 => Q104FacP1M1.layer6
  | 1, 2 => Q104FacP1M2.layer6
  | 1, 3 => Q104FacP1M3.layer6
  | 1, 4 => Q104FacP1M4.layer6
  | 1, 5 => Q104FacP1M5.layer6
  | 2, 0 => Q104FacP2M0.layer6
  | 2, 1 => Q104FacP2M1.layer6
  | 2, 2 => Q104FacP2M2.layer6
  | 2, 3 => Q104FacP2M3.layer6
  | 2, 4 => Q104FacP2M4.layer6
  | 2, 5 => Q104FacP2M5.layer6
  | 3, 0 => Q104FacP3M0.layer6
  | 3, 1 => Q104FacP3M1.layer6
  | 3, 2 => Q104FacP3M2.layer6
  | 3, 3 => Q104FacP3M3.layer6
  | 3, 4 => Q104FacP3M4.layer6
  | 3, 5 => Q104FacP3M5.layer6
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c6 : Rows20 104 6 :=
  rows20 hq (combinedData20 layers6) (asValid20 hq layers6)

noncomputable def layers7 : (p mIdx : ℕ) → LayerEven 104 p mIdx 7
  | 0, 0 => Q104FacP0M0.layer7
  | 0, 1 => Q104FacP0M1.layer7
  | 0, 2 => Q104FacP0M2.layer7
  | 0, 3 => Q104FacP0M3.layer7
  | 0, 4 => Q104FacP0M4.layer7
  | 0, 5 => Q104FacP0M5.layer7
  | 1, 0 => Q104FacP1M0.layer7
  | 1, 1 => Q104FacP1M1.layer7
  | 1, 2 => Q104FacP1M2.layer7
  | 1, 3 => Q104FacP1M3.layer7
  | 1, 4 => Q104FacP1M4.layer7
  | 1, 5 => Q104FacP1M5.layer7
  | 2, 0 => Q104FacP2M0.layer7
  | 2, 1 => Q104FacP2M1.layer7
  | 2, 2 => Q104FacP2M2.layer7
  | 2, 3 => Q104FacP2M3.layer7
  | 2, 4 => Q104FacP2M4.layer7
  | 2, 5 => Q104FacP2M5.layer7
  | 3, 0 => Q104FacP3M0.layer7
  | 3, 1 => Q104FacP3M1.layer7
  | 3, 2 => Q104FacP3M2.layer7
  | 3, 3 => Q104FacP3M3.layer7
  | 3, 4 => Q104FacP3M4.layer7
  | 3, 5 => Q104FacP3M5.layer7
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c7 : Rows20 104 7 :=
  rows20 hq (combinedData20 layers7) (asValid20 hq layers7)

noncomputable def family : Family20 104 where
  rows
    | ⟨0, _⟩ => Q104Hist.c1
    | ⟨1, _⟩ => c2
    | ⟨2, _⟩ => c3
    | ⟨3, _⟩ => c4
    | ⟨4, _⟩ => c5
    | ⟨5, _⟩ => c6
    | ⟨6, _⟩ => c7
  scalar m := Even4AP.ScalarExt.scalarOf20 hq (m.val + 1) (by omega) (by omega)

end Even4AP.Quad104Bank

/-!
The residue check layout and the reduced classes come from Even4AP,
Taskdb224990207d55f40b279c8c, 1t1b5i7, 97e63d23f, Apache-2.0.
The comparisons below are for the new strict grid and both signed bounds.
-/
namespace QuadAP.Cert104
open Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate0 : {_u : PUnit // Q20Joint.run Quad104Bank.family 0 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate1 : {_u : PUnit // Q20Joint.run Quad104Bank.family 1 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate2 : {_u : PUnit // Q20Joint.run Quad104Bank.family 2 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate3 : {_u : PUnit // Q20Joint.run Quad104Bank.family 3 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate4 : {_u : PUnit // Q20Joint.run Quad104Bank.family 4 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate5 : {_u : PUnit // Q20Joint.run Quad104Bank.family 5 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate6 : {_u : PUnit // Q20Joint.run Quad104Bank.family 6 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate7 : {_u : PUnit // Q20Joint.run Quad104Bank.family 7 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate8 : {_u : PUnit // Q20Joint.run Quad104Bank.family 8 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate9 : {_u : PUnit // Q20Joint.run Quad104Bank.family 9 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate10 : {_u : PUnit // Q20Joint.run Quad104Bank.family 10 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate11 : {_u : PUnit // Q20Joint.run Quad104Bank.family 11 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate12 : {_u : PUnit // Q20Joint.run Quad104Bank.family 12 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate13 : {_u : PUnit // Q20Joint.run Quad104Bank.family 13 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate14 : {_u : PUnit // Q20Joint.run Quad104Bank.family 14 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate15 : {_u : PUnit // Q20Joint.run Quad104Bank.family 15 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate16 : {_u : PUnit // Q20Joint.run Quad104Bank.family 16 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate17 : {_u : PUnit // Q20Joint.run Quad104Bank.family 17 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate18 : {_u : PUnit // Q20Joint.run Quad104Bank.family 18 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate19 : {_u : PUnit // Q20Joint.run Quad104Bank.family 19 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate20 : {_u : PUnit // Q20Joint.run Quad104Bank.family 20 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate21 : {_u : PUnit // Q20Joint.run Quad104Bank.family 21 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate22 : {_u : PUnit // Q20Joint.run Quad104Bank.family 22 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate23 : {_u : PUnit // Q20Joint.run Quad104Bank.family 23 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate24 : {_u : PUnit // Q20Joint.run Quad104Bank.family 24 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate25 : {_u : PUnit // Q20Joint.run Quad104Bank.family 25 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate26 : {_u : PUnit // Q20Joint.run Quad104Bank.family 26 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate27 : {_u : PUnit // Q20Joint.run Quad104Bank.family 27 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate28 : {_u : PUnit // Q20Joint.run Quad104Bank.family 28 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate29 : {_u : PUnit // Q20Joint.run Quad104Bank.family 29 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate30 : {_u : PUnit // Q20Joint.run Quad104Bank.family 30 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate31 : {_u : PUnit // Q20Joint.run Quad104Bank.family 31 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate32 : {_u : PUnit // Q20Joint.run Quad104Bank.family 32 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate33 : {_u : PUnit // Q20Joint.run Quad104Bank.family 33 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate34 : {_u : PUnit // Q20Joint.run Quad104Bank.family 34 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate35 : {_u : PUnit // Q20Joint.run Quad104Bank.family 35 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate36 : {_u : PUnit // Q20Joint.run Quad104Bank.family 36 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate37 : {_u : PUnit // Q20Joint.run Quad104Bank.family 37 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate38 : {_u : PUnit // Q20Joint.run Quad104Bank.family 38 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate39 : {_u : PUnit // Q20Joint.run Quad104Bank.family 39 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate40 : {_u : PUnit // Q20Joint.run Quad104Bank.family 40 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate41 : {_u : PUnit // Q20Joint.run Quad104Bank.family 41 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate42 : {_u : PUnit // Q20Joint.run Quad104Bank.family 42 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate43 : {_u : PUnit // Q20Joint.run Quad104Bank.family 43 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate44 : {_u : PUnit // Q20Joint.run Quad104Bank.family 44 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate45 : {_u : PUnit // Q20Joint.run Quad104Bank.family 45 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate46 : {_u : PUnit // Q20Joint.run Quad104Bank.family 46 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate47 : {_u : PUnit // Q20Joint.run Quad104Bank.family 47 (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem covered {a : ℕ} (ha : a < 104) (hc : a.Coprime 104) : LaneBridge.Covered 104 a := by
  have hm : Good20 104 := by unfold Good20; decide
  obtain ⟨hr, eqn⟩ := cls_spec hm hc
  have he : res 104 (cls 104 a) = a := eqn.trans (Nat.mod_eq_of_lt ha)
  have all (c : ℕ) (bound : c < 48) : Q20Joint.run Quad104Bank.family c (LaneCheck.batch (4*width 104) (Q20Word.N 104) Th104.thr) = true := by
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
    · exact gate32.property
    · exact gate33.property
    · exact gate34.property
    · exact gate35.property
    · exact gate36.property
    · exact gate37.property
    · exact gate38.property
    · exact gate39.property
    · exact gate40.property
    · exact gate41.property
    · exact gate42.property
    · exact gate43.property
    · exact gate44.property
    · exact gate45.property
    · exact gate46.property
    · exact gate47.property
  rw [← he]
  exact LaneBridge.q20 hm hr Quad104Bank.family Th104.certified (all _ hr)

end QuadAP.Cert104
