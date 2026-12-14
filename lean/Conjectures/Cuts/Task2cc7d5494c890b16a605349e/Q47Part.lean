import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3

namespace PrimeAP.Q47Part
open PrimePowerAP PrimeAP.Group3 PrimeAP.PackedPower3 PrimeAP.ClassProduct3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 47 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c0 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 0 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c0_ok : BandSliceOK 47 c0.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c0.property) (evalSlice_sound hm 0 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c1 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 16 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c1_ok : BandSliceOK 47 c1.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c1.property) (evalSlice_sound hm 16 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c2 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 32 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c2_ok : BandSliceOK 47 c2.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c2.property) (evalSlice_sound hm 32 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c3 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 48 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c3_ok : BandSliceOK 47 c3.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c3.property) (evalSlice_sound hm 48 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c4 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 64 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c4_ok : BandSliceOK 47 c4.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c4.property) (evalSlice_sound hm 64 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c5 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 80 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c5_ok : BandSliceOK 47 c5.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c5.property) (evalSlice_sound hm 80 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c6 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 96 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c6_ok : BandSliceOK 47 c6.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c6.property) (evalSlice_sound hm 96 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c7 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 112 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c7_ok : BandSliceOK 47 c7.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c7.property) (evalSlice_sound hm 112 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c8 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 128 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c8_ok : BandSliceOK 47 c8.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c8.property) (evalSlice_sound hm 128 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c9 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 144 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c9_ok : BandSliceOK 47 c9.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c9.property) (evalSlice_sound hm 144 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c10 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 160 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c10_ok : BandSliceOK 47 c10.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c10.property) (evalSlice_sound hm 160 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c11 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 176 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c11_ok : BandSliceOK 47 c11.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c11.property) (evalSlice_sound hm 176 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c12 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 192 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c12_ok : BandSliceOK 47 c12.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c12.property) (evalSlice_sound hm 192 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c13 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 208 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c13_ok : BandSliceOK 47 c13.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c13.property) (evalSlice_sound hm 208 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c14 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 224 16} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c14_ok : BandSliceOK 47 c14.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c14.property) (evalSlice_sound hm 224 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c15 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 240 5} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c15_ok : BandSliceOK 47 c15.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c15.property) (evalSlice_sound hm 240 5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c16 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 245 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c16_ok : BandSliceOK 47 c16.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c16.property) (evalSlice_sound hm 245 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c17 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 257 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c17_ok : BandSliceOK 47 c17.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c17.property) (evalSlice_sound hm 257 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c18 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 269 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c18_ok : BandSliceOK 47 c18.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c18.property) (evalSlice_sound hm 269 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c19 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 281 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c19_ok : BandSliceOK 47 c19.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c19.property) (evalSlice_sound hm 281 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c20 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 293 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c20_ok : BandSliceOK 47 c20.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c20.property) (evalSlice_sound hm 293 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c21 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 305 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c21_ok : BandSliceOK 47 c21.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c21.property) (evalSlice_sound hm 305 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c22 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 317 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c22_ok : BandSliceOK 47 c22.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c22.property) (evalSlice_sound hm 317 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c23 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 329 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c23_ok : BandSliceOK 47 c23.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c23.property) (evalSlice_sound hm 329 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c24 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 47 341 5} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c24_ok : BandSliceOK 47 c24.val :=
  Eq.mpr (congrArg (BandSliceOK 47) c24.property) (evalSlice_sound hm 341 5)

noncomputable def chunks : List (Bool × ℕ × ℕ × List ℕ) := [
  c0.val,
  c1.val,
  c2.val,
  c3.val,
  c4.val,
  c5.val,
  c6.val,
  c7.val,
  c8.val,
  c9.val,
  c10.val,
  c11.val,
  c12.val,
  c13.val,
  c14.val,
  c15.val,
  c16.val,
  c17.val,
  c18.val,
  c19.val,
  c20.val,
  c21.val,
  c22.val,
  c23.val,
  c24.val
]

theorem chunks_ok : ∀ x ∈ chunks, BandSliceOK 47 x := by
  intro x hx
  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0_ok
  · exact c1_ok
  · exact c2_ok
  · exact c3_ok
  · exact c4_ok
  · exact c5_ok
  · exact c6_ok
  · exact c7_ok
  · exact c8_ok
  · exact c9_ok
  · exact c10_ok
  · exact c11_ok
  · exact c12_ok
  · exact c13_ok
  · exact c14_ok
  · exact c15_ok
  · exact c16_ok
  · exact c17_ok
  · exact c18_ok
  · exact c19_ok
  · exact c20_ok
  · exact c21_ok
  · exact c22_ok
  · exact c23_ok
  · exact c24_ok

set_option maxHeartbeats 0 in
theorem chunks_cover : (mergeList (PrimeAP.width 47) chunks).1 = true ∧
    PrimeAP.baseLength 47 ≤ (mergeList (PrimeAP.width 47) chunks).2.1 :=
  mergeList_cover_of_meta (q := 47) chunks (by decide +kernel) (by decide +kernel)

end PrimeAP.Q47Part
