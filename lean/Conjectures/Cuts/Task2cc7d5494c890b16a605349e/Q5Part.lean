import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3

namespace PrimeAP.Q5Part
open PrimePowerAP PrimeAP.Group3 PrimeAP.PackedPower3 PrimeAP.ClassProduct3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c0 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 0 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c0_ok : BandSliceOK 5 c0.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c0.property) (evalSlice_sound hm 0 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c1 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 12 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c1_ok : BandSliceOK 5 c1.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c1.property) (evalSlice_sound hm 12 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c2 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 24 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c2_ok : BandSliceOK 5 c2.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c2.property) (evalSlice_sound hm 24 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c3 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 36 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c3_ok : BandSliceOK 5 c3.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c3.property) (evalSlice_sound hm 36 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c4 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 48 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c4_ok : BandSliceOK 5 c4.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c4.property) (evalSlice_sound hm 48 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c5 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 60 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c5_ok : BandSliceOK 5 c5.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c5.property) (evalSlice_sound hm 60 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c6 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 72 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c6_ok : BandSliceOK 5 c6.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c6.property) (evalSlice_sound hm 72 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c7 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 84 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c7_ok : BandSliceOK 5 c7.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c7.property) (evalSlice_sound hm 84 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c8 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 96 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c8_ok : BandSliceOK 5 c8.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c8.property) (evalSlice_sound hm 96 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c9 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 108 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c9_ok : BandSliceOK 5 c9.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c9.property) (evalSlice_sound hm 108 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c10 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 120 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c10_ok : BandSliceOK 5 c10.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c10.property) (evalSlice_sound hm 120 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c11 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 132 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c11_ok : BandSliceOK 5 c11.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c11.property) (evalSlice_sound hm 132 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c12 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 144 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c12_ok : BandSliceOK 5 c12.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c12.property) (evalSlice_sound hm 144 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c13 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 156 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c13_ok : BandSliceOK 5 c13.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c13.property) (evalSlice_sound hm 156 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c14 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 168 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c14_ok : BandSliceOK 5 c14.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c14.property) (evalSlice_sound hm 168 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c15 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 180 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c15_ok : BandSliceOK 5 c15.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c15.property) (evalSlice_sound hm 180 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c16 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 192 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c16_ok : BandSliceOK 5 c16.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c16.property) (evalSlice_sound hm 192 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c17 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 204 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c17_ok : BandSliceOK 5 c17.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c17.property) (evalSlice_sound hm 204 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c18 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 216 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c18_ok : BandSliceOK 5 c18.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c18.property) (evalSlice_sound hm 216 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c19 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 228 12} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c19_ok : BandSliceOK 5 c19.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c19.property) (evalSlice_sound hm 228 12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c20 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 240 5} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c20_ok : BandSliceOK 5 c20.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c20.property) (evalSlice_sound hm 240 5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c21 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 245 10} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c21_ok : BandSliceOK 5 c21.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c21.property) (evalSlice_sound hm 245 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c22 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 255 10} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c22_ok : BandSliceOK 5 c22.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c22.property) (evalSlice_sound hm 255 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c23 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 265 10} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c23_ok : BandSliceOK 5 c23.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c23.property) (evalSlice_sound hm 265 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c24 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 275 10} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c24_ok : BandSliceOK 5 c24.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c24.property) (evalSlice_sound hm 275 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c25 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 285 10} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c25_ok : BandSliceOK 5 c25.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c25.property) (evalSlice_sound hm 285 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c26 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 295 10} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c26_ok : BandSliceOK 5 c26.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c26.property) (evalSlice_sound hm 295 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c27 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 305 10} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c27_ok : BandSliceOK 5 c27.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c27.property) (evalSlice_sound hm 305 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c28 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 315 10} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c28_ok : BandSliceOK 5 c28.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c28.property) (evalSlice_sound hm 315 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c29 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 325 10} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c29_ok : BandSliceOK 5 c29.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c29.property) (evalSlice_sound hm 325 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c30 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 335 10} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c30_ok : BandSliceOK 5 c30.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c30.property) (evalSlice_sound hm 335 10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c31 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 5 345 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c31_ok : BandSliceOK 5 c31.val :=
  Eq.mpr (congrArg (BandSliceOK 5) c31.property) (evalSlice_sound hm 345 1)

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
  c24.val,
  c25.val,
  c26.val,
  c27.val,
  c28.val,
  c29.val,
  c30.val,
  c31.val
]

theorem chunks_ok : ∀ x ∈ chunks, BandSliceOK 5 x := by
  intro x hx
  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact c25_ok
  · exact c26_ok
  · exact c27_ok
  · exact c28_ok
  · exact c29_ok
  · exact c30_ok
  · exact c31_ok

set_option maxHeartbeats 0 in
theorem chunks_cover : (mergeList (PrimeAP.width 5) chunks).1 = true ∧
    PrimeAP.baseLength 5 ≤ (mergeList (PrimeAP.width 5) chunks).2.1 :=
  mergeList_cover_of_meta (q := 5) chunks (by decide +kernel) (by decide +kernel)

end PrimeAP.Q5Part
