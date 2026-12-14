import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LaneQ20
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q52Blocks
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q52FacA
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q52FacB
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.ThresholdSet4

/-!
The certified row family is adapted from Q52Checks, Taskdb224990207d55f40b279c8c,
1t1b5i7, commit 97e63d23f, Apache-2.0. We retain the factor and histogram
certificates, rename the family, and use a separate grid below.
-/

namespace Even4AP.Quad52Bank
open Even4AP.GroupEven Even4AP.ScalarLayersEven Even4AP.SignedRowsEven Even4AP.FactorCycloEven Even4AP.TraceIdentitiesEven

private theorem hq : Even4AP.Good20 52 := by simp [Even4AP.Good20]

private noncomputable def fallbackLayer {k : ℕ} (p mIdx : ℕ) : LayerEven 52 p mIdx k where
  data r := Int.toNat (Int.emod (evaluationEven 52 p mIdx k r.val) (period20 52 k : ℤ))
  valid r := by
    have hp0 : (0 : ℤ) < period20 52 k := by exact_mod_cast period20_pos hq k
    have hnn : 0 ≤ Int.emod (evaluationEven 52 p mIdx k r.val) (period20 52 k : ℤ) := Int.emod_nonneg _ hp0.ne'
    have hcoe : ((Int.toNat (Int.emod (evaluationEven 52 p mIdx k r.val) (period20 52 k : ℤ)) : ℕ) : ℤ) = Int.emod (evaluationEven 52 p mIdx k r.val) (period20 52 k : ℤ) := Int.toNat_of_nonneg hnn
    rw [hcoe, Int.ModEq]
    exact Int.emod_emod _ _

noncomputable def layers2 : (p mIdx : ℕ) → LayerEven 52 p mIdx 2
  | 0, 0 => Q52FacP0M0.layer2
  | 0, 1 => Q52FacP0M1.layer2
  | 0, 2 => Q52FacP0M2.layer2
  | 0, 3 => Q52FacP0M3.layer2
  | 0, 4 => Q52FacP0M4.layer2
  | 0, 5 => Q52FacP0M5.layer2
  | 1, 0 => Q52FacP1M0.layer2
  | 1, 1 => Q52FacP1M1.layer2
  | 1, 2 => Q52FacP1M2.layer2
  | 1, 3 => Q52FacP1M3.layer2
  | 1, 4 => Q52FacP1M4.layer2
  | 1, 5 => Q52FacP1M5.layer2
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c2 : Rows20 52 2 :=
  rows20 hq (combinedData20 layers2) (asValid20 hq layers2)

noncomputable def layers3 : (p mIdx : ℕ) → LayerEven 52 p mIdx 3
  | 0, 0 => Q52FacP0M0.layer3
  | 0, 1 => Q52FacP0M1.layer3
  | 0, 2 => Q52FacP0M2.layer3
  | 0, 3 => Q52FacP0M3.layer3
  | 0, 4 => Q52FacP0M4.layer3
  | 0, 5 => Q52FacP0M5.layer3
  | 1, 0 => Q52FacP1M0.layer3
  | 1, 1 => Q52FacP1M1.layer3
  | 1, 2 => Q52FacP1M2.layer3
  | 1, 3 => Q52FacP1M3.layer3
  | 1, 4 => Q52FacP1M4.layer3
  | 1, 5 => Q52FacP1M5.layer3
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c3 : Rows20 52 3 :=
  rows20 hq (combinedData20 layers3) (asValid20 hq layers3)

noncomputable def layers4 : (p mIdx : ℕ) → LayerEven 52 p mIdx 4
  | 0, 0 => Q52FacP0M0.layer4
  | 0, 1 => Q52FacP0M1.layer4
  | 0, 2 => Q52FacP0M2.layer4
  | 0, 3 => Q52FacP0M3.layer4
  | 0, 4 => Q52FacP0M4.layer4
  | 0, 5 => Q52FacP0M5.layer4
  | 1, 0 => Q52FacP1M0.layer4
  | 1, 1 => Q52FacP1M1.layer4
  | 1, 2 => Q52FacP1M2.layer4
  | 1, 3 => Q52FacP1M3.layer4
  | 1, 4 => Q52FacP1M4.layer4
  | 1, 5 => Q52FacP1M5.layer4
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c4 : Rows20 52 4 :=
  rows20 hq (combinedData20 layers4) (asValid20 hq layers4)

noncomputable def layers5 : (p mIdx : ℕ) → LayerEven 52 p mIdx 5
  | 0, 0 => Q52FacP0M0.layer5
  | 0, 1 => Q52FacP0M1.layer5
  | 0, 2 => Q52FacP0M2.layer5
  | 0, 3 => Q52FacP0M3.layer5
  | 0, 4 => Q52FacP0M4.layer5
  | 0, 5 => Q52FacP0M5.layer5
  | 1, 0 => Q52FacP1M0.layer5
  | 1, 1 => Q52FacP1M1.layer5
  | 1, 2 => Q52FacP1M2.layer5
  | 1, 3 => Q52FacP1M3.layer5
  | 1, 4 => Q52FacP1M4.layer5
  | 1, 5 => Q52FacP1M5.layer5
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c5 : Rows20 52 5 :=
  rows20 hq (combinedData20 layers5) (asValid20 hq layers5)

noncomputable def layers6 : (p mIdx : ℕ) → LayerEven 52 p mIdx 6
  | 0, 0 => Q52FacP0M0.layer6
  | 0, 1 => Q52FacP0M1.layer6
  | 0, 2 => Q52FacP0M2.layer6
  | 0, 3 => Q52FacP0M3.layer6
  | 0, 4 => Q52FacP0M4.layer6
  | 0, 5 => Q52FacP0M5.layer6
  | 1, 0 => Q52FacP1M0.layer6
  | 1, 1 => Q52FacP1M1.layer6
  | 1, 2 => Q52FacP1M2.layer6
  | 1, 3 => Q52FacP1M3.layer6
  | 1, 4 => Q52FacP1M4.layer6
  | 1, 5 => Q52FacP1M5.layer6
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c6 : Rows20 52 6 :=
  rows20 hq (combinedData20 layers6) (asValid20 hq layers6)

noncomputable def layers7 : (p mIdx : ℕ) → LayerEven 52 p mIdx 7
  | 0, 0 => Q52FacP0M0.layer7
  | 0, 1 => Q52FacP0M1.layer7
  | 0, 2 => Q52FacP0M2.layer7
  | 0, 3 => Q52FacP0M3.layer7
  | 0, 4 => Q52FacP0M4.layer7
  | 0, 5 => Q52FacP0M5.layer7
  | 1, 0 => Q52FacP1M0.layer7
  | 1, 1 => Q52FacP1M1.layer7
  | 1, 2 => Q52FacP1M2.layer7
  | 1, 3 => Q52FacP1M3.layer7
  | 1, 4 => Q52FacP1M4.layer7
  | 1, 5 => Q52FacP1M5.layer7
  | p, mIdx => fallbackLayer p mIdx

noncomputable def c7 : Rows20 52 7 :=
  rows20 hq (combinedData20 layers7) (asValid20 hq layers7)

noncomputable def family : Family20 52 where
  rows
    | ⟨0, _⟩ => Q52Hist.c1
    | ⟨1, _⟩ => c2
    | ⟨2, _⟩ => c3
    | ⟨3, _⟩ => c4
    | ⟨4, _⟩ => c5
    | ⟨5, _⟩ => c6
    | ⟨6, _⟩ => c7
  scalar m := Even4AP.ScalarExt.scalarOf20 hq (m.val + 1) (by omega) (by omega)

end Even4AP.Quad52Bank

/-!
The residue check layout and the reduced classes come from Even4AP,
Taskdb224990207d55f40b279c8c, 1t1b5i7, 97e63d23f, Apache-2.0.
The comparisons below are for the new strict grid and both signed bounds.
-/
namespace QuadAP.Cert52
open Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate0 : {_u : PUnit // Q20Joint.run Quad52Bank.family 0 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate1 : {_u : PUnit // Q20Joint.run Quad52Bank.family 1 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate2 : {_u : PUnit // Q20Joint.run Quad52Bank.family 2 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate3 : {_u : PUnit // Q20Joint.run Quad52Bank.family 3 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate4 : {_u : PUnit // Q20Joint.run Quad52Bank.family 4 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate5 : {_u : PUnit // Q20Joint.run Quad52Bank.family 5 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate6 : {_u : PUnit // Q20Joint.run Quad52Bank.family 6 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate7 : {_u : PUnit // Q20Joint.run Quad52Bank.family 7 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate8 : {_u : PUnit // Q20Joint.run Quad52Bank.family 8 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate9 : {_u : PUnit // Q20Joint.run Quad52Bank.family 9 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate10 : {_u : PUnit // Q20Joint.run Quad52Bank.family 10 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate11 : {_u : PUnit // Q20Joint.run Quad52Bank.family 11 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate12 : {_u : PUnit // Q20Joint.run Quad52Bank.family 12 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate13 : {_u : PUnit // Q20Joint.run Quad52Bank.family 13 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate14 : {_u : PUnit // Q20Joint.run Quad52Bank.family 14 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate15 : {_u : PUnit // Q20Joint.run Quad52Bank.family 15 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate16 : {_u : PUnit // Q20Joint.run Quad52Bank.family 16 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate17 : {_u : PUnit // Q20Joint.run Quad52Bank.family 17 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate18 : {_u : PUnit // Q20Joint.run Quad52Bank.family 18 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate19 : {_u : PUnit // Q20Joint.run Quad52Bank.family 19 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate20 : {_u : PUnit // Q20Joint.run Quad52Bank.family 20 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate21 : {_u : PUnit // Q20Joint.run Quad52Bank.family 21 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate22 : {_u : PUnit // Q20Joint.run Quad52Bank.family 22 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate23 : {_u : PUnit // Q20Joint.run Quad52Bank.family 23 (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem covered {a : ℕ} (ha : a < 52) (hc : a.Coprime 52) : LaneBridge.Covered 52 a := by
  have hm : Good20 52 := by unfold Good20; decide
  obtain ⟨hr, eqn⟩ := cls_spec hm hc
  have he : res 52 (cls 52 a) = a := eqn.trans (Nat.mod_eq_of_lt ha)
  have all (c : ℕ) (bound : c < 24) : Q20Joint.run Quad52Bank.family c (LaneCheck.batch (4*width 52) (Q20Word.N 52) Th52.thr) = true := by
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
  exact LaneBridge.q20 hm hr Quad52Bank.family Th52.certified (all _ hr)

end QuadAP.Cert52
