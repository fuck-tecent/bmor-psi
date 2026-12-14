import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3

namespace PrimeAP.Q3Part
open PrimePowerAP PrimeAP.Group3 PrimeAP.PackedPower3 PrimeAP.ClassProduct3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c0 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 0 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c0_ok : BandSliceOK 3 c0.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c0.property) (evalSlice_sound hm 0 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c1 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 4 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c1_ok : BandSliceOK 3 c1.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c1.property) (evalSlice_sound hm 4 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c2 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 8 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c2_ok : BandSliceOK 3 c2.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c2.property) (evalSlice_sound hm 8 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c3 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 12 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c3_ok : BandSliceOK 3 c3.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c3.property) (evalSlice_sound hm 12 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c4 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 16 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c4_ok : BandSliceOK 3 c4.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c4.property) (evalSlice_sound hm 16 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c5 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 20 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c5_ok : BandSliceOK 3 c5.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c5.property) (evalSlice_sound hm 20 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c6 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 24 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c6_ok : BandSliceOK 3 c6.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c6.property) (evalSlice_sound hm 24 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c7 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 28 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c7_ok : BandSliceOK 3 c7.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c7.property) (evalSlice_sound hm 28 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c8 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 32 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c8_ok : BandSliceOK 3 c8.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c8.property) (evalSlice_sound hm 32 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c9 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 36 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c9_ok : BandSliceOK 3 c9.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c9.property) (evalSlice_sound hm 36 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c10 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 40 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c10_ok : BandSliceOK 3 c10.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c10.property) (evalSlice_sound hm 40 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c11 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 44 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c11_ok : BandSliceOK 3 c11.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c11.property) (evalSlice_sound hm 44 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c12 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 48 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c12_ok : BandSliceOK 3 c12.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c12.property) (evalSlice_sound hm 48 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c13 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 52 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c13_ok : BandSliceOK 3 c13.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c13.property) (evalSlice_sound hm 52 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c14 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 56 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c14_ok : BandSliceOK 3 c14.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c14.property) (evalSlice_sound hm 56 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c15 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 60 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c15_ok : BandSliceOK 3 c15.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c15.property) (evalSlice_sound hm 60 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c16 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 64 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c16_ok : BandSliceOK 3 c16.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c16.property) (evalSlice_sound hm 64 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c17 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 68 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c17_ok : BandSliceOK 3 c17.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c17.property) (evalSlice_sound hm 68 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c18 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 72 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c18_ok : BandSliceOK 3 c18.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c18.property) (evalSlice_sound hm 72 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c19 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 76 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c19_ok : BandSliceOK 3 c19.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c19.property) (evalSlice_sound hm 76 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c20 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 80 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c20_ok : BandSliceOK 3 c20.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c20.property) (evalSlice_sound hm 80 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c21 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 84 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c21_ok : BandSliceOK 3 c21.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c21.property) (evalSlice_sound hm 84 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c22 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 88 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c22_ok : BandSliceOK 3 c22.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c22.property) (evalSlice_sound hm 88 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c23 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 92 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c23_ok : BandSliceOK 3 c23.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c23.property) (evalSlice_sound hm 92 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c24 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 96 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c24_ok : BandSliceOK 3 c24.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c24.property) (evalSlice_sound hm 96 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c25 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 100 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c25_ok : BandSliceOK 3 c25.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c25.property) (evalSlice_sound hm 100 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c26 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 104 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c26_ok : BandSliceOK 3 c26.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c26.property) (evalSlice_sound hm 104 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c27 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 108 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c27_ok : BandSliceOK 3 c27.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c27.property) (evalSlice_sound hm 108 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c28 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 112 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c28_ok : BandSliceOK 3 c28.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c28.property) (evalSlice_sound hm 112 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c29 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 116 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c29_ok : BandSliceOK 3 c29.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c29.property) (evalSlice_sound hm 116 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c30 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 120 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c30_ok : BandSliceOK 3 c30.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c30.property) (evalSlice_sound hm 120 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c31 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 124 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c31_ok : BandSliceOK 3 c31.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c31.property) (evalSlice_sound hm 124 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c32 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 128 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c32_ok : BandSliceOK 3 c32.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c32.property) (evalSlice_sound hm 128 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c33 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 132 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c33_ok : BandSliceOK 3 c33.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c33.property) (evalSlice_sound hm 132 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c34 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 136 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c34_ok : BandSliceOK 3 c34.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c34.property) (evalSlice_sound hm 136 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c35 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 140 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c35_ok : BandSliceOK 3 c35.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c35.property) (evalSlice_sound hm 140 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c36 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 144 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c36_ok : BandSliceOK 3 c36.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c36.property) (evalSlice_sound hm 144 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c37 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 148 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c37_ok : BandSliceOK 3 c37.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c37.property) (evalSlice_sound hm 148 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c38 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 152 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c38_ok : BandSliceOK 3 c38.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c38.property) (evalSlice_sound hm 152 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c39 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 156 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c39_ok : BandSliceOK 3 c39.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c39.property) (evalSlice_sound hm 156 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c40 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 160 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c40_ok : BandSliceOK 3 c40.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c40.property) (evalSlice_sound hm 160 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c41 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 164 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c41_ok : BandSliceOK 3 c41.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c41.property) (evalSlice_sound hm 164 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c42 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 168 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c42_ok : BandSliceOK 3 c42.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c42.property) (evalSlice_sound hm 168 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c43 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 172 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c43_ok : BandSliceOK 3 c43.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c43.property) (evalSlice_sound hm 172 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c44 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 176 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c44_ok : BandSliceOK 3 c44.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c44.property) (evalSlice_sound hm 176 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c45 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 180 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c45_ok : BandSliceOK 3 c45.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c45.property) (evalSlice_sound hm 180 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c46 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 184 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c46_ok : BandSliceOK 3 c46.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c46.property) (evalSlice_sound hm 184 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c47 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 188 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c47_ok : BandSliceOK 3 c47.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c47.property) (evalSlice_sound hm 188 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c48 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 192 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c48_ok : BandSliceOK 3 c48.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c48.property) (evalSlice_sound hm 192 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c49 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 196 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c49_ok : BandSliceOK 3 c49.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c49.property) (evalSlice_sound hm 196 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c50 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 200 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c50_ok : BandSliceOK 3 c50.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c50.property) (evalSlice_sound hm 200 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c51 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 204 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c51_ok : BandSliceOK 3 c51.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c51.property) (evalSlice_sound hm 204 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c52 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 208 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c52_ok : BandSliceOK 3 c52.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c52.property) (evalSlice_sound hm 208 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c53 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 212 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c53_ok : BandSliceOK 3 c53.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c53.property) (evalSlice_sound hm 212 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c54 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 216 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c54_ok : BandSliceOK 3 c54.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c54.property) (evalSlice_sound hm 216 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c55 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 220 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c55_ok : BandSliceOK 3 c55.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c55.property) (evalSlice_sound hm 220 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c56 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 224 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c56_ok : BandSliceOK 3 c56.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c56.property) (evalSlice_sound hm 224 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c57 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 228 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c57_ok : BandSliceOK 3 c57.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c57.property) (evalSlice_sound hm 228 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c58 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 232 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c58_ok : BandSliceOK 3 c58.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c58.property) (evalSlice_sound hm 232 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c59 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 236 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c59_ok : BandSliceOK 3 c59.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c59.property) (evalSlice_sound hm 236 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c60 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 240 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c60_ok : BandSliceOK 3 c60.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c60.property) (evalSlice_sound hm 240 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c61 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 244 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c61_ok : BandSliceOK 3 c61.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c61.property) (evalSlice_sound hm 244 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c62 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 245 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c62_ok : BandSliceOK 3 c62.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c62.property) (evalSlice_sound hm 245 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c63 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 249 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c63_ok : BandSliceOK 3 c63.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c63.property) (evalSlice_sound hm 249 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c64 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 253 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c64_ok : BandSliceOK 3 c64.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c64.property) (evalSlice_sound hm 253 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c65 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 257 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c65_ok : BandSliceOK 3 c65.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c65.property) (evalSlice_sound hm 257 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c66 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 261 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c66_ok : BandSliceOK 3 c66.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c66.property) (evalSlice_sound hm 261 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c67 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 265 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c67_ok : BandSliceOK 3 c67.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c67.property) (evalSlice_sound hm 265 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c68 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 269 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c68_ok : BandSliceOK 3 c68.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c68.property) (evalSlice_sound hm 269 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c69 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 273 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c69_ok : BandSliceOK 3 c69.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c69.property) (evalSlice_sound hm 273 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c70 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 277 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c70_ok : BandSliceOK 3 c70.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c70.property) (evalSlice_sound hm 277 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c71 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 281 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c71_ok : BandSliceOK 3 c71.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c71.property) (evalSlice_sound hm 281 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c72 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 285 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c72_ok : BandSliceOK 3 c72.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c72.property) (evalSlice_sound hm 285 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c73 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 289 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c73_ok : BandSliceOK 3 c73.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c73.property) (evalSlice_sound hm 289 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c74 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 293 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c74_ok : BandSliceOK 3 c74.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c74.property) (evalSlice_sound hm 293 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c75 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 297 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c75_ok : BandSliceOK 3 c75.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c75.property) (evalSlice_sound hm 297 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c76 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 301 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c76_ok : BandSliceOK 3 c76.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c76.property) (evalSlice_sound hm 301 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c77 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 305 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c77_ok : BandSliceOK 3 c77.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c77.property) (evalSlice_sound hm 305 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c78 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 309 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c78_ok : BandSliceOK 3 c78.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c78.property) (evalSlice_sound hm 309 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c79 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 313 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c79_ok : BandSliceOK 3 c79.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c79.property) (evalSlice_sound hm 313 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c80 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 317 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c80_ok : BandSliceOK 3 c80.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c80.property) (evalSlice_sound hm 317 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c81 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 321 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c81_ok : BandSliceOK 3 c81.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c81.property) (evalSlice_sound hm 321 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c82 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 325 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c82_ok : BandSliceOK 3 c82.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c82.property) (evalSlice_sound hm 325 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c83 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 329 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c83_ok : BandSliceOK 3 c83.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c83.property) (evalSlice_sound hm 329 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c84 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 333 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c84_ok : BandSliceOK 3 c84.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c84.property) (evalSlice_sound hm 333 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c85 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 337 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c85_ok : BandSliceOK 3 c85.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c85.property) (evalSlice_sound hm 337 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c86 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 341 4} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c86_ok : BandSliceOK 3 c86.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c86.property) (evalSlice_sound hm 341 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
noncomputable def c87 : {v : Bool × ℕ × ℕ × List ℕ // v = evalSlice 3 345 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem c87_ok : BandSliceOK 3 c87.val :=
  Eq.mpr (congrArg (BandSliceOK 3) c87.property) (evalSlice_sound hm 345 1)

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
  c31.val,
  c32.val,
  c33.val,
  c34.val,
  c35.val,
  c36.val,
  c37.val,
  c38.val,
  c39.val,
  c40.val,
  c41.val,
  c42.val,
  c43.val,
  c44.val,
  c45.val,
  c46.val,
  c47.val,
  c48.val,
  c49.val,
  c50.val,
  c51.val,
  c52.val,
  c53.val,
  c54.val,
  c55.val,
  c56.val,
  c57.val,
  c58.val,
  c59.val,
  c60.val,
  c61.val,
  c62.val,
  c63.val,
  c64.val,
  c65.val,
  c66.val,
  c67.val,
  c68.val,
  c69.val,
  c70.val,
  c71.val,
  c72.val,
  c73.val,
  c74.val,
  c75.val,
  c76.val,
  c77.val,
  c78.val,
  c79.val,
  c80.val,
  c81.val,
  c82.val,
  c83.val,
  c84.val,
  c85.val,
  c86.val,
  c87.val
]

theorem chunks_ok : ∀ x ∈ chunks, BandSliceOK 3 x := by
  intro x hx
  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact c32_ok
  · exact c33_ok
  · exact c34_ok
  · exact c35_ok
  · exact c36_ok
  · exact c37_ok
  · exact c38_ok
  · exact c39_ok
  · exact c40_ok
  · exact c41_ok
  · exact c42_ok
  · exact c43_ok
  · exact c44_ok
  · exact c45_ok
  · exact c46_ok
  · exact c47_ok
  · exact c48_ok
  · exact c49_ok
  · exact c50_ok
  · exact c51_ok
  · exact c52_ok
  · exact c53_ok
  · exact c54_ok
  · exact c55_ok
  · exact c56_ok
  · exact c57_ok
  · exact c58_ok
  · exact c59_ok
  · exact c60_ok
  · exact c61_ok
  · exact c62_ok
  · exact c63_ok
  · exact c64_ok
  · exact c65_ok
  · exact c66_ok
  · exact c67_ok
  · exact c68_ok
  · exact c69_ok
  · exact c70_ok
  · exact c71_ok
  · exact c72_ok
  · exact c73_ok
  · exact c74_ok
  · exact c75_ok
  · exact c76_ok
  · exact c77_ok
  · exact c78_ok
  · exact c79_ok
  · exact c80_ok
  · exact c81_ok
  · exact c82_ok
  · exact c83_ok
  · exact c84_ok
  · exact c85_ok
  · exact c86_ok
  · exact c87_ok

set_option maxHeartbeats 0 in
theorem chunks_cover : (mergeList (PrimeAP.width 3) chunks).1 = true ∧
    PrimeAP.baseLength 3 ≤ (mergeList (PrimeAP.width 3) chunks).2.1 :=
  mergeList_cover_of_meta (q := 3) chunks (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def merged_val : {v : List ℕ // v = (mergeList (PrimeAP.width 3) chunks).2.2} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def merged : List ℕ := merged_val.val
theorem merged_ok : merged.length = size 3 ∧
    ∀ c < size 3, ScalarLayers.Exact (PrimeAP.width 3) (PrimeAP.span 3 1) (CP3 3 1 c) (Streaming3.readAt merged c) := by
  unfold merged
  exact merged_exact hm chunks chunks_ok chunks_cover merged_val.val merged_val.property

end PrimeAP.Q3Part
