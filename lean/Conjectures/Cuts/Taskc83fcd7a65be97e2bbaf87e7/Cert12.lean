import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LaneQ12
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.ThresholdSet2

/-!
The residue check layout and the reduced classes come from Even4AP,
Taskdb224990207d55f40b279c8c, 1t1b5i7, 97e63d23f, Apache-2.0.
The comparisons below are for the new strict grid and both signed bounds.
-/
namespace QuadAP.Cert12
open Even4AP.Q12Mesh

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate0 : {_u : PUnit // Q12Word.run 0 (LaneCheck.batch 96 Q12Word.N Th12.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate1 : {_u : PUnit // Q12Word.run 1 (LaneCheck.batch 96 Q12Word.N Th12.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate2 : {_u : PUnit // Q12Word.run 2 (LaneCheck.batch 96 Q12Word.N Th12.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def gate3 : {_u : PUnit // Q12Word.run 3 (LaneCheck.batch 96 Q12Word.N Th12.thr) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem covered {a : ℕ} (ha : a < 12) (hc : a.Coprime 12) : LaneBridge.Covered 12 a := by
  have repr : ∃ c < 4, res12 c = a := by
    have ha' : a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 := by
      have hcd : Nat.gcd a 12 = 1 := hc
      interval_cases a <;> simp_all (config := {decide := true})
    rcases ha' with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
  obtain ⟨r, hr, he⟩ := repr
  have all (c : ℕ) (bound : c < 4) : Q12Word.run c (LaneCheck.batch 96 Q12Word.N Th12.thr) = true := by
    interval_cases c
    · exact gate0.property
    · exact gate1.property
    · exact gate2.property
    · exact gate3.property
  have ok := all r hr
  rw [Q12Word.run_eq hr] at ok
  rw [← he]
  exact LaneBridge.q12 hr Th12.certified ok

end QuadAP.Cert12
