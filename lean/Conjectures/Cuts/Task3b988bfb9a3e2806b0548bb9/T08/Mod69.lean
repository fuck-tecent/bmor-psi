import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Rows69
namespace O08DMod69
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
namespace Q69
def initB0Fn (r : ℕ → ℕ) : ℕ := sumL r P0
noncomputable def initB0 : ℕ := initB0Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk0 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB1Fn (r : ℕ → ℕ) : X10T ℕ := ((sb (24 * len 2) (sumL r P1) (sumL r N1), sb (24 * len 2) (sumL r P2) (sumL r N2), sb (24 * len 2) (sumL r P3) (sumL r N3), sb (24 * len 2) (sumL r P4) (sumL r N4), sb (24 * len 2) (sumL r P5) (sumL r N5)), (sb (24 * len 2) (sumL r P6) (sumL r N6), sb (24 * len 2) (sumL r P7) (sumL r N7), sb (24 * len 2) (sumL r P8) (sumL r N8), sb (24 * len 2) (sumL r P9) (sumL r N9), sb (24 * len 2) (sumL r P10) (sumL r N10)))
noncomputable def initB1 : X10T ℕ := initB1Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S1 : { r : List (ℕ × ℕ) // r = cpS1 initB1 } := by refine ⟨?v, haveI _x : ?v = cpS1 initB1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S2_0 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB1) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB1) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S2_1 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB1) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB1) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b1T23 (r : ℕ) : ℕ := if r < 5 then (b1S2_0.1.getD r (0, zeroL1)).1 else (b1S2_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b1L2 (r : ℕ) : LevelWin := if r < 5 then (b1S2_0.1.getD r (0, zeroL1)).2 else (b1S2_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S3_0 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S3_1 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b1T35 (r : ℕ) : ℕ := if r < 5 then (b1S3_0.1.getD r (0, zeroL1)).1 else (b1S3_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b1L3 (r : ℕ) : LevelWin := if r < 5 then (b1S3_0.1.getD r (0, zeroL1)).2 else (b1S3_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S4_0 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b1T23 i)) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b1T23 i)) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S4_1 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b1T23 i)) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b1T23 i)) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b1T47 (r : ℕ) : ℕ := if r < 5 then (b1S4_0.1.getD r (0, zeroL1)).1 else (b1S4_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b1L4 (r : ℕ) : LevelWin := if r < 5 then (b1S4_0.1.getD r (0, zeroL1)).2 else (b1S4_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S5_0 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b1T23 i)) b1T35 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b1T23 i)) b1T35 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S5_1 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b1T23 i)) b1T35 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b1T23 i)) b1T35 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b1L5 (r : ℕ) : LevelWin := if r < 5 then b1S5_0.1.getD r zeroL1 else b1S5_1.1.getD (r - 5) zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S6_0 : { r : List LevelWin // r = cpSqL 6 (fun i => md (lenBits 6) (b1T35 i)) 0 10 } := by refine ⟨?v, haveI _x : ?v = cpSqL 6 (fun i => md (lenBits 6) (b1T35 i)) 0 10 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b1L6 (r : ℕ) : LevelWin := b1S6_0.1.getD r zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1S7 : { r : List LevelWin // r = cpS7 b1T35 b1T47 } := by refine ⟨?v, haveI _x : ?v = cpS7 b1T35 b1T47 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b1GetLW (r : ℕ) : LeafWin := mergeLevels (b1S1.1.getD r (0, 0)) (b1L2 r) (b1L3 r) (b1L4 r) (b1L5 r) (b1L6 r) (b1S7.1.getD r zeroL1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1F0 : { r : List (ℕ × ℕ) // r = finChunk b1GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b1GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1F1 : { r : List (ℕ × ℕ) // r = finChunk b1GetLW 4 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b1GetLW 4 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1F2 : { r : List (ℕ × ℕ) // r = finChunk b1GetLW 8 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b1GetLW 8 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB2Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P11) (sumL r N11)
noncomputable def initB2 : ℕ := initB2Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk2 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB3Fn (r : ℕ → ℕ) : X10T ℕ := ((sb (24 * len 2) (sumL r P12) (sumL r N12), sb (24 * len 2) (sumL r P13) (sumL r N13), sb (24 * len 2) (sumL r P14) (sumL r N14), sb (24 * len 2) (sumL r P15) (sumL r N15), sb (24 * len 2) (sumL r P16) (sumL r N16)), (sb (24 * len 2) (sumL r P17) (sumL r N17), sb (24 * len 2) (sumL r P18) (sumL r N18), sb (24 * len 2) (sumL r P19) (sumL r N19), sb (24 * len 2) (sumL r P20) (sumL r N20), sb (24 * len 2) (sumL r P21) (sumL r N21)))
noncomputable def initB3 : X10T ℕ := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S1 : { r : List (ℕ × ℕ) // r = cpS1 initB3 } := by refine ⟨?v, haveI _x : ?v = cpS1 initB3 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S2_0 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB3) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB3) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S2_1 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB3) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB3) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b3T23 (r : ℕ) : ℕ := if r < 5 then (b3S2_0.1.getD r (0, zeroL1)).1 else (b3S2_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b3L2 (r : ℕ) : LevelWin := if r < 5 then (b3S2_0.1.getD r (0, zeroL1)).2 else (b3S2_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S3_0 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S3_1 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b3T35 (r : ℕ) : ℕ := if r < 5 then (b3S3_0.1.getD r (0, zeroL1)).1 else (b3S3_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b3L3 (r : ℕ) : LevelWin := if r < 5 then (b3S3_0.1.getD r (0, zeroL1)).2 else (b3S3_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S4_0 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b3T23 i)) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b3T23 i)) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S4_1 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b3T23 i)) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b3T23 i)) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b3T47 (r : ℕ) : ℕ := if r < 5 then (b3S4_0.1.getD r (0, zeroL1)).1 else (b3S4_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b3L4 (r : ℕ) : LevelWin := if r < 5 then (b3S4_0.1.getD r (0, zeroL1)).2 else (b3S4_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S5_0 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b3T23 i)) b3T35 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b3T23 i)) b3T35 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S5_1 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b3T23 i)) b3T35 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b3T23 i)) b3T35 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b3L5 (r : ℕ) : LevelWin := if r < 5 then b3S5_0.1.getD r zeroL1 else b3S5_1.1.getD (r - 5) zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S6_0 : { r : List LevelWin // r = cpSqL 6 (fun i => md (lenBits 6) (b3T35 i)) 0 10 } := by refine ⟨?v, haveI _x : ?v = cpSqL 6 (fun i => md (lenBits 6) (b3T35 i)) 0 10 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b3L6 (r : ℕ) : LevelWin := b3S6_0.1.getD r zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3S7 : { r : List LevelWin // r = cpS7 b3T35 b3T47 } := by refine ⟨?v, haveI _x : ?v = cpS7 b3T35 b3T47 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b3GetLW (r : ℕ) : LeafWin := mergeLevels (b3S1.1.getD r (0, 0)) (b3L2 r) (b3L3 r) (b3L4 r) (b3L5 r) (b3L6 r) (b3S7.1.getD r zeroL1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3F0 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3F1 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 4 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 4 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3F2 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 8 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 8 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB4Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P22) (sumL r N22)
noncomputable def initB4 : ℕ := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk4 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB5Fn (r : ℕ → ℕ) : X10T ℕ := ((sb (24 * len 2) (sumL r P23) (sumL r N23), sb (24 * len 2) (sumL r P24) (sumL r N24), sb (24 * len 2) (sumL r P25) (sumL r N25), sb (24 * len 2) (sumL r P26) (sumL r N26), sb (24 * len 2) (sumL r P27) (sumL r N27)), (sb (24 * len 2) (sumL r P28) (sumL r N28), sb (24 * len 2) (sumL r P29) (sumL r N29), sb (24 * len 2) (sumL r P30) (sumL r N30), sb (24 * len 2) (sumL r P31) (sumL r N31), sb (24 * len 2) (sumL r P32) (sumL r N32)))
noncomputable def initB5 : X10T ℕ := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S1 : { r : List (ℕ × ℕ) // r = cpS1 initB5 } := by refine ⟨?v, haveI _x : ?v = cpS1 initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S2_0 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB5) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB5) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S2_1 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB5) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB5) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b5T23 (r : ℕ) : ℕ := if r < 5 then (b5S2_0.1.getD r (0, zeroL1)).1 else (b5S2_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b5L2 (r : ℕ) : LevelWin := if r < 5 then (b5S2_0.1.getD r (0, zeroL1)).2 else (b5S2_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S3_0 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S3_1 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b5T35 (r : ℕ) : ℕ := if r < 5 then (b5S3_0.1.getD r (0, zeroL1)).1 else (b5S3_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b5L3 (r : ℕ) : LevelWin := if r < 5 then (b5S3_0.1.getD r (0, zeroL1)).2 else (b5S3_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S4_0 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b5T23 i)) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b5T23 i)) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S4_1 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b5T23 i)) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b5T23 i)) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b5T47 (r : ℕ) : ℕ := if r < 5 then (b5S4_0.1.getD r (0, zeroL1)).1 else (b5S4_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b5L4 (r : ℕ) : LevelWin := if r < 5 then (b5S4_0.1.getD r (0, zeroL1)).2 else (b5S4_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S5_0 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b5T23 i)) b5T35 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b5T23 i)) b5T35 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S5_1 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b5T23 i)) b5T35 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b5T23 i)) b5T35 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b5L5 (r : ℕ) : LevelWin := if r < 5 then b5S5_0.1.getD r zeroL1 else b5S5_1.1.getD (r - 5) zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S6_0 : { r : List LevelWin // r = cpSqL 6 (fun i => md (lenBits 6) (b5T35 i)) 0 10 } := by refine ⟨?v, haveI _x : ?v = cpSqL 6 (fun i => md (lenBits 6) (b5T35 i)) 0 10 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b5L6 (r : ℕ) : LevelWin := b5S6_0.1.getD r zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5S7 : { r : List LevelWin // r = cpS7 b5T35 b5T47 } := by refine ⟨?v, haveI _x : ?v = cpS7 b5T35 b5T47 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b5GetLW (r : ℕ) : LeafWin := mergeLevels (b5S1.1.getD r (0, 0)) (b5L2 r) (b5L3 r) (b5L4 r) (b5L5 r) (b5L6 r) (b5S7.1.getD r zeroL1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5F0 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5F1 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 4 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 4 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5F2 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 8 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 8 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB6Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P33) (sumL r N33)
noncomputable def initB6 : ℕ := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB7Fn (r : ℕ → ℕ) : X10T ℕ := ((sb (24 * len 2) (sumL r P34) (sumL r N34), sb (24 * len 2) (sumL r P35) (sumL r N35), sb (24 * len 2) (sumL r P36) (sumL r N36), sb (24 * len 2) (sumL r P37) (sumL r N37), sb (24 * len 2) (sumL r P38) (sumL r N38)), (sb (24 * len 2) (sumL r P39) (sumL r N39), sb (24 * len 2) (sumL r P40) (sumL r N40), sb (24 * len 2) (sumL r P41) (sumL r N41), sb (24 * len 2) (sumL r P42) (sumL r N42), sb (24 * len 2) (sumL r P43) (sumL r N43)))
noncomputable def initB7 : X10T ℕ := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S1 : { r : List (ℕ × ℕ) // r = cpS1 initB7 } := by refine ⟨?v, haveI _x : ?v = cpS1 initB7 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S2_0 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB7) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB7) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S2_1 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB7) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB7) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b7T23 (r : ℕ) : ℕ := if r < 5 then (b7S2_0.1.getD r (0, zeroL1)).1 else (b7S2_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b7L2 (r : ℕ) : LevelWin := if r < 5 then (b7S2_0.1.getD r (0, zeroL1)).2 else (b7S2_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S3_0 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S3_1 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b7T35 (r : ℕ) : ℕ := if r < 5 then (b7S3_0.1.getD r (0, zeroL1)).1 else (b7S3_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b7L3 (r : ℕ) : LevelWin := if r < 5 then (b7S3_0.1.getD r (0, zeroL1)).2 else (b7S3_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S4_0 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b7T23 i)) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b7T23 i)) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S4_1 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b7T23 i)) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b7T23 i)) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b7T47 (r : ℕ) : ℕ := if r < 5 then (b7S4_0.1.getD r (0, zeroL1)).1 else (b7S4_1.1.getD (r - 5) (0, zeroL1)).1
noncomputable def b7L4 (r : ℕ) : LevelWin := if r < 5 then (b7S4_0.1.getD r (0, zeroL1)).2 else (b7S4_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S5_0 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b7T23 i)) b7T35 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b7T23 i)) b7T35 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S5_1 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b7T23 i)) b7T35 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b7T23 i)) b7T35 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b7L5 (r : ℕ) : LevelWin := if r < 5 then b7S5_0.1.getD r zeroL1 else b7S5_1.1.getD (r - 5) zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S6_0 : { r : List LevelWin // r = cpSqL 6 (fun i => md (lenBits 6) (b7T35 i)) 0 10 } := by refine ⟨?v, haveI _x : ?v = cpSqL 6 (fun i => md (lenBits 6) (b7T35 i)) 0 10 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b7L6 (r : ℕ) : LevelWin := b7S6_0.1.getD r zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7S7 : { r : List LevelWin // r = cpS7 b7T35 b7T47 } := by refine ⟨?v, haveI _x : ?v = cpS7 b7T35 b7T47 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b7GetLW (r : ℕ) : LeafWin := mergeLevels (b7S1.1.getD r (0, 0)) (b7L2 r) (b7L3 r) (b7L4 r) (b7L5 r) (b7L6 r) (b7S7.1.getD r zeroL1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7F0 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7F1 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 4 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 4 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7F2 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 8 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 8 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel


end Q69
end
end O08DMod69

namespace O08DMod69
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
namespace Q69
private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q69 lastLoV_q69) fun loTab =>
  bindZ (buildLinTabS hiLineW_q69 lastHiV_q69) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨(blkL blk0.1 0), (g1 b1F0.1 0), (g1 b1F0.1 1), (g1 b1F0.1 2), (g1 b1F0.1 3), (g1 b1F1.1 0), (g1 b1F1.1 1), (g1 b1F1.1 2), (g1 b1F1.1 3), (g1 b1F2.1 0), (g1 b1F2.1 1), (blkL blk2.1 0), (g1 b3F0.1 0), (g1 b3F0.1 1), (g1 b3F0.1 2), (g1 b3F0.1 3), (g1 b3F1.1 0), (g1 b3F1.1 1), (g1 b3F1.1 2), (g1 b3F1.1 3), (g1 b3F2.1 0), (g1 b3F2.1 1), (blkL blk4.1 0), (g1 b5F0.1 0), (g1 b5F0.1 1), (g1 b5F0.1 2), (g1 b5F0.1 3), (g1 b5F1.1 0), (g1 b5F1.1 1), (g1 b5F1.1 2), (g1 b5F1.1 3), (g1 b5F2.1 0), (g1 b5F2.1 1), (blkL blk6.1 0), (g1 b7F0.1 0), (g1 b7F0.1 1), (g1 b7F0.1 2), (g1 b7F0.1 3), (g1 b7F1.1 0), (g1 b7F1.1 1), (g1 b7F1.1 2), (g1 b7F1.1 3), (g1 b7F2.1 0), (g1 b7F2.1 1)⟩ ⟨(blkH blk0.1 0), (g2 b1F0.1 0), (g2 b1F0.1 1), (g2 b1F0.1 2), (g2 b1F0.1 3), (g2 b1F1.1 0), (g2 b1F1.1 1), (g2 b1F1.1 2), (g2 b1F1.1 3), (g2 b1F2.1 0), (g2 b1F2.1 1), (blkH blk2.1 0), (g2 b3F0.1 0), (g2 b3F0.1 1), (g2 b3F0.1 2), (g2 b3F0.1 3), (g2 b3F1.1 0), (g2 b3F1.1 1), (g2 b3F1.1 2), (g2 b3F1.1 3), (g2 b3F2.1 0), (g2 b3F2.1 1), (blkH blk4.1 0), (g2 b5F0.1 0), (g2 b5F0.1 1), (g2 b5F0.1 2), (g2 b5F0.1 3), (g2 b5F1.1 0), (g2 b5F1.1 1), (g2 b5F1.1 2), (g2 b5F1.1 3), (g2 b5F2.1 0), (g2 b5F2.1 1), (blkH blk6.1 0), (g2 b7F0.1 0), (g2 b7F0.1 1), (g2 b7F0.1 2), (g2 b7F0.1 3), (g2 b7F1.1 0), (g2 b7F1.1 1), (g2 b7F1.1 2), (g2 b7F1.1 3), (g2 b7F2.1 0), (g2 b7F2.1 1)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block0_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0) (blkL blk0.1 0) (blkH blk0.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB0 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.1.1 := by
    intro M _hM
    dsimp only [initB0, initB0Fn]
    have c0 := sumL_eq (hre_M M) (sgn 0 0 0) P0 _ (fl0 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 0) (SA 0 0 0) initB0 blk0.1 blk0.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow] at htf
    rw [hz, ← htf]
    exact fl0 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block1_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 0) (g1 b1F0.1 0) (g2 b1F0.1 0) ∧ tPair G M96 (sgn 2 0 0) (g1 b1F0.1 1) (g2 b1F0.1 1) ∧ tPair G M96 (sgn 3 0 0) (g1 b1F0.1 2) (g2 b1F0.1 2) ∧ tPair G M96 (sgn 4 0 0) (g1 b1F0.1 3) (g2 b1F0.1 3) ∧ tPair G M96 (sgn 5 0 0) (g1 b1F1.1 0) (g2 b1F1.1 0) ∧ tPair G M96 (sgn 6 0 0) (g1 b1F1.1 1) (g2 b1F1.1 1) ∧ tPair G M96 (sgn 7 0 0) (g1 b1F1.1 2) (g2 b1F1.1 2) ∧ tPair G M96 (sgn 8 0 0) (g1 b1F1.1 3) (g2 b1F1.1 3) ∧ tPair G M96 (sgn 9 0 0) (g1 b1F2.1 0) (g2 b1F2.1 0) ∧ tPair G M96 (sgn 10 0 0) (g1 b1F2.1 1) (g2 b1F2.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast11 (fun x : ℕ => (x : ZMod M)) initB1 = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2 := by
    intro M hM
    dsimp only [initB1, initB1Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 0) P1 N1 _ (fl1 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 0) P2 N2 _ (fl2 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 0 0) P3 N3 _ (fl3 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 0 0) P4 N4 _ (fl4 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 5 0 0) P5 N5 _ (fl5 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 6 0 0) P6 N6 _ (fl6 _)
    have c6 := sb_sumL_eq hM (hre_M M) (sgn 7 0 0) P7 N7 _ (fl7 _)
    have c7 := sb_sumL_eq hM (hre_M M) (sgn 8 0 0) P8 N8 _ (fl8 _)
    have c8 := sb_sumL_eq hM (hre_M M) (sgn 9 0 0) P9 N9 _ (fl9 _)
    have c9 := sb_sumL_eq hM (hre_M M) (sgn 10 0 0) P10 N10 _ (fl10 _)
    exact CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => c0 | 1, _ => c1 | 2, _ => c2 | 3, _ => c3 | 4, _ => c4 | 5, _ => c5 | 6, _ => c6 | 7, _ => c7 | 8, _ => c8 | 9, _ => c9 | _ + 10, h => absurd h (by omega)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc11 (ZMod M)), z = cast11 (fun x : ℕ => (x : ZMod M)) initB1 ^ k → z.val ⟨0, by decide⟩ = sumK G k M (sgn 1 0 0) ∧ z.val ⟨1, by decide⟩ = sumK G k M (sgn 2 0 0) ∧ z.val ⟨2, by decide⟩ = sumK G k M (sgn 3 0 0) ∧ z.val ⟨3, by decide⟩ = sumK G k M (sgn 4 0 0) ∧ z.val ⟨4, by decide⟩ = sumK G k M (sgn 5 0 0) ∧ z.val ⟨5, by decide⟩ = sumK G k M (sgn 6 0 0) ∧ z.val ⟨6, by decide⟩ = sumK G k M (sgn 7 0 0) ∧ z.val ⟨7, by decide⟩ = sumK G k M (sgn 8 0 0) ∧ z.val ⟨8, by decide⟩ = sumK G k M (sgn 9 0 0) ∧ z.val ⟨9, by decide⟩ = sumK G k M (sgn 10 0 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl1 _, fl2 _, fl3 _, fl4 _, fl5 _, fl6 _, fl7 _, fl8 _, fl9 _, fl10 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  have h2 : ∀ r < 10, b1T23 r = md (lenBits 3) (cycPSqCoord (lenBits 2) 10 (get10 initB1) (md (lenBits 2) (polySqNat 10 (get10 initB1) 10)) r) ∧ b1L2 r = exK mW_ext mR_ext (bV 2) 2 (cycPSqCoord (lenBits 2) 10 (get10 initB1) (md (lenBits 2) (polySqNat 10 (get10 initB1) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b1T23, b1L2]; simp only [hc0, ite_true]; have hg := cpSqT_getD b1S2_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b1T23, b1L2]; simp only [hc0, ite_false]; have hg := cpSqT_getD b1S2_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h3 : ∀ r < 10, b1T35 r = md (lenBits 5) (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 10)) r) ∧ b1L3 r = exK mW_ext mR_ext (bV 3) 3 (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b1T35, b1L3]; simp only [hc0, ite_true]; have hg := cpMlT_getD b1S3_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b1T35, b1L3]; simp only [hc0, ite_false]; have hg := cpMlT_getD b1S3_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h4 : ∀ r < 10, b1T47 r = md (lenBits 7) (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b1T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b1T23 i)) 10)) r) ∧ b1L4 r = exK mW_ext mR_ext (bV 4) 4 (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b1T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b1T23 i)) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b1T47, b1L4]; simp only [hc0, ite_true]; have hg := cpSqT_getD b1S4_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b1T47, b1L4]; simp only [hc0, ite_false]; have hg := cpSqT_getD b1S4_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h5 : ∀ r < 10, b1L5 r = exK mW_ext mR_ext (bV 5) 5 (cycPMulCoord (lenBits 5) 10 (fun i => md (lenBits 5) (b1T23 i)) b1T35 (md (lenBits 5) (polyMulNat 10 (fun i => md (lenBits 5) (b1T23 i)) b1T35 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b1L5]; simp only [hc0, ite_true]; have hg := cpMlL_getD b1S5_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b1L5]; simp only [hc0, ite_false]; have hg := cpMlL_getD b1S5_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h6 : ∀ r < 10, b1L6 r = exK mW_ext mR_ext (bV 6) 6 (cycPSqCoord (lenBits 6) 10 (fun i => md (lenBits 6) (b1T35 i)) (md (lenBits 6) (polySqNat 10 (fun i => md (lenBits 6) (b1T35 i)) 10)) r) := fun r hr => by
    dsimp only [b1L6]; have hg := cpSqL_getD b1S6_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hlw⟩ := cp_chain_ex initB1 b1S1.1 b1S7.1 b1T23 b1T35 b1T47 b1L2 b1L3 b1L4 b1L5 b1L6 hM1 hM2 hM3 hM4 hM5 hM6 hM7 b1S1.2 h2 h3 h4 h5 h6 b1S7.2
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9⟩ := hx 1 M1 (by decide) (by decide) hM1 _ rfl
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9⟩ := hx 2 M2 (by decide) (by decide) hM2 _ rfl
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9⟩ := hx 3 M3 (by decide) (by decide) hM3 _ rfl
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9⟩ := hx 4 M4 (by decide) (by decide) hM4 _ rfl
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9⟩ := hx 5 M5 (by decide) (by decide) hM5 _ rfl
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9⟩ := hx 6 M6 (by decide) (by decide) hM6 _ rfl
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7, k7_8, k7_9⟩ := hx 7 M7 (by decide) (by decide) hM7 _ rfl
  have mkC := fun {lo hi : ℕ} (i : ℕ) (hi_lt : i < 10) (s : ℕ → ℤ) (hs : ∀ c < G.size, |s c| ≤ 1) (c1 : (CP M1 initB1 ^ 1).val ⟨i, hi_lt⟩ = sumK G 1 M1 s) (c2 : (CP M2 initB1 ^ 2).val ⟨i, hi_lt⟩ = sumK G 2 M2 s) (c3 : (CP M3 initB1 ^ 3).val ⟨i, hi_lt⟩ = sumK G 3 M3 s) (c4 : (CP M4 initB1 ^ 4).val ⟨i, hi_lt⟩ = sumK G 4 M4 s) (c5 : (CP M5 initB1 ^ 5).val ⟨i, hi_lt⟩ = sumK G 5 M5 s) (c6 : (CP M6 initB1 ^ 6).val ⟨i, hi_lt⟩ = sumK G 6 M6 s) (c7 : (CP M7 initB1 ^ 7).val ⟨i, hi_lt⟩ = sumK G 7 M7 s) (hlo : lo = finLo (b1GetLW i)) (hhi : hi = finHi (b1GetLW i)) => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs _ ((hv1 i hi_lt).trans c1) ((hv2 i hi_lt).trans c2) ((hv3 i hi_lt).trans c3) ((hv4 i hi_lt).trans c4) ((hv5 i hi_lt).trans c5) ((hv6 i hi_lt).trans c6) ((hv7 i hi_lt).trans c7) (hlw i hi_lt) hlo hhi
  exact ⟨mkC 0 (by decide) (sgn 1 0 0) (SA 1 0 0) k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (fLo 0 b1F0.2) (fHi 0 b1F0.2),
    mkC 1 (by decide) (sgn 2 0 0) (SA 2 0 0) k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (fLo 1 b1F0.2) (fHi 1 b1F0.2),
    mkC 2 (by decide) (sgn 3 0 0) (SA 3 0 0) k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (fLo 2 b1F0.2) (fHi 2 b1F0.2),
    mkC 3 (by decide) (sgn 4 0 0) (SA 4 0 0) k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (fLo 3 b1F0.2) (fHi 3 b1F0.2),
    mkC 4 (by decide) (sgn 5 0 0) (SA 5 0 0) k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (fLo 0 b1F1.2) (fHi 0 b1F1.2),
    mkC 5 (by decide) (sgn 6 0 0) (SA 6 0 0) k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (fLo 1 b1F1.2) (fHi 1 b1F1.2),
    mkC 6 (by decide) (sgn 7 0 0) (SA 7 0 0) k1_6 k2_6 k3_6 k4_6 k5_6 k6_6 k7_6 (fLo 2 b1F1.2) (fHi 2 b1F1.2),
    mkC 7 (by decide) (sgn 8 0 0) (SA 8 0 0) k1_7 k2_7 k3_7 k4_7 k5_7 k6_7 k7_7 (fLo 3 b1F1.2) (fHi 3 b1F1.2),
    mkC 8 (by decide) (sgn 9 0 0) (SA 9 0 0) k1_8 k2_8 k3_8 k4_8 k5_8 k6_8 k7_8 (fLo 0 b1F2.2) (fHi 0 b1F2.2),
    mkC 9 (by decide) (sgn 10 0 0) (SA 10 0 0) k1_9 k2_9 k3_9 k4_9 k5_9 k6_9 k7_9 (fLo 1 b1F2.2) (fHi 1 b1F2.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block2_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0) (blkL blk2.1 0) (blkH blk2.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB2 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1 := by
    intro M hM
    dsimp only [initB2, initB2Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0) P11 N11 _ (fl11 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0) (SA 0 1 0) initB2 blk2.1 blk2.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl11 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block3_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0) (g1 b3F0.1 0) (g2 b3F0.1 0) ∧ tPair G M96 (sgn 2 1 0) (g1 b3F0.1 1) (g2 b3F0.1 1) ∧ tPair G M96 (sgn 3 1 0) (g1 b3F0.1 2) (g2 b3F0.1 2) ∧ tPair G M96 (sgn 4 1 0) (g1 b3F0.1 3) (g2 b3F0.1 3) ∧ tPair G M96 (sgn 5 1 0) (g1 b3F1.1 0) (g2 b3F1.1 0) ∧ tPair G M96 (sgn 6 1 0) (g1 b3F1.1 1) (g2 b3F1.1 1) ∧ tPair G M96 (sgn 7 1 0) (g1 b3F1.1 2) (g2 b3F1.1 2) ∧ tPair G M96 (sgn 8 1 0) (g1 b3F1.1 3) (g2 b3F1.1 3) ∧ tPair G M96 (sgn 9 1 0) (g1 b3F2.1 0) (g2 b3F2.1 0) ∧ tPair G M96 (sgn 10 1 0) (g1 b3F2.1 1) (g2 b3F2.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast11 (fun x : ℕ => (x : ZMod M)) initB3 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2 := by
    intro M hM
    dsimp only [initB3, initB3Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0) P12 N12 _ (fl12 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0) P13 N13 _ (fl13 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 1 0) P14 N14 _ (fl14 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 1 0) P15 N15 _ (fl15 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 5 1 0) P16 N16 _ (fl16 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 6 1 0) P17 N17 _ (fl17 _)
    have c6 := sb_sumL_eq hM (hre_M M) (sgn 7 1 0) P18 N18 _ (fl18 _)
    have c7 := sb_sumL_eq hM (hre_M M) (sgn 8 1 0) P19 N19 _ (fl19 _)
    have c8 := sb_sumL_eq hM (hre_M M) (sgn 9 1 0) P20 N20 _ (fl20 _)
    have c9 := sb_sumL_eq hM (hre_M M) (sgn 10 1 0) P21 N21 _ (fl21 _)
    exact CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => c0 | 1, _ => c1 | 2, _ => c2 | 3, _ => c3 | 4, _ => c4 | 5, _ => c5 | 6, _ => c6 | 7, _ => c7 | 8, _ => c8 | 9, _ => c9 | _ + 10, h => absurd h (by omega)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc11 (ZMod M)), z = cast11 (fun x : ℕ => (x : ZMod M)) initB3 ^ k → z.val ⟨0, by decide⟩ = sumK G k M (sgn 1 1 0) ∧ z.val ⟨1, by decide⟩ = sumK G k M (sgn 2 1 0) ∧ z.val ⟨2, by decide⟩ = sumK G k M (sgn 3 1 0) ∧ z.val ⟨3, by decide⟩ = sumK G k M (sgn 4 1 0) ∧ z.val ⟨4, by decide⟩ = sumK G k M (sgn 5 1 0) ∧ z.val ⟨5, by decide⟩ = sumK G k M (sgn 6 1 0) ∧ z.val ⟨6, by decide⟩ = sumK G k M (sgn 7 1 0) ∧ z.val ⟨7, by decide⟩ = sumK G k M (sgn 8 1 0) ∧ z.val ⟨8, by decide⟩ = sumK G k M (sgn 9 1 0) ∧ z.val ⟨9, by decide⟩ = sumK G k M (sgn 10 1 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl12 _, fl13 _, fl14 _, fl15 _, fl16 _, fl17 _, fl18 _, fl19 _, fl20 _, fl21 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  have h2 : ∀ r < 10, b3T23 r = md (lenBits 3) (cycPSqCoord (lenBits 2) 10 (get10 initB3) (md (lenBits 2) (polySqNat 10 (get10 initB3) 10)) r) ∧ b3L2 r = exK mW_ext mR_ext (bV 2) 2 (cycPSqCoord (lenBits 2) 10 (get10 initB3) (md (lenBits 2) (polySqNat 10 (get10 initB3) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b3T23, b3L2]; simp only [hc0, ite_true]; have hg := cpSqT_getD b3S2_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b3T23, b3L2]; simp only [hc0, ite_false]; have hg := cpSqT_getD b3S2_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h3 : ∀ r < 10, b3T35 r = md (lenBits 5) (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 10)) r) ∧ b3L3 r = exK mW_ext mR_ext (bV 3) 3 (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b3T35, b3L3]; simp only [hc0, ite_true]; have hg := cpMlT_getD b3S3_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b3T35, b3L3]; simp only [hc0, ite_false]; have hg := cpMlT_getD b3S3_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h4 : ∀ r < 10, b3T47 r = md (lenBits 7) (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b3T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b3T23 i)) 10)) r) ∧ b3L4 r = exK mW_ext mR_ext (bV 4) 4 (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b3T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b3T23 i)) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b3T47, b3L4]; simp only [hc0, ite_true]; have hg := cpSqT_getD b3S4_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b3T47, b3L4]; simp only [hc0, ite_false]; have hg := cpSqT_getD b3S4_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h5 : ∀ r < 10, b3L5 r = exK mW_ext mR_ext (bV 5) 5 (cycPMulCoord (lenBits 5) 10 (fun i => md (lenBits 5) (b3T23 i)) b3T35 (md (lenBits 5) (polyMulNat 10 (fun i => md (lenBits 5) (b3T23 i)) b3T35 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b3L5]; simp only [hc0, ite_true]; have hg := cpMlL_getD b3S5_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b3L5]; simp only [hc0, ite_false]; have hg := cpMlL_getD b3S5_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h6 : ∀ r < 10, b3L6 r = exK mW_ext mR_ext (bV 6) 6 (cycPSqCoord (lenBits 6) 10 (fun i => md (lenBits 6) (b3T35 i)) (md (lenBits 6) (polySqNat 10 (fun i => md (lenBits 6) (b3T35 i)) 10)) r) := fun r hr => by
    dsimp only [b3L6]; have hg := cpSqL_getD b3S6_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hlw⟩ := cp_chain_ex initB3 b3S1.1 b3S7.1 b3T23 b3T35 b3T47 b3L2 b3L3 b3L4 b3L5 b3L6 hM1 hM2 hM3 hM4 hM5 hM6 hM7 b3S1.2 h2 h3 h4 h5 h6 b3S7.2
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9⟩ := hx 1 M1 (by decide) (by decide) hM1 _ rfl
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9⟩ := hx 2 M2 (by decide) (by decide) hM2 _ rfl
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9⟩ := hx 3 M3 (by decide) (by decide) hM3 _ rfl
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9⟩ := hx 4 M4 (by decide) (by decide) hM4 _ rfl
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9⟩ := hx 5 M5 (by decide) (by decide) hM5 _ rfl
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9⟩ := hx 6 M6 (by decide) (by decide) hM6 _ rfl
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7, k7_8, k7_9⟩ := hx 7 M7 (by decide) (by decide) hM7 _ rfl
  have mkC := fun {lo hi : ℕ} (i : ℕ) (hi_lt : i < 10) (s : ℕ → ℤ) (hs : ∀ c < G.size, |s c| ≤ 1) (c1 : (CP M1 initB3 ^ 1).val ⟨i, hi_lt⟩ = sumK G 1 M1 s) (c2 : (CP M2 initB3 ^ 2).val ⟨i, hi_lt⟩ = sumK G 2 M2 s) (c3 : (CP M3 initB3 ^ 3).val ⟨i, hi_lt⟩ = sumK G 3 M3 s) (c4 : (CP M4 initB3 ^ 4).val ⟨i, hi_lt⟩ = sumK G 4 M4 s) (c5 : (CP M5 initB3 ^ 5).val ⟨i, hi_lt⟩ = sumK G 5 M5 s) (c6 : (CP M6 initB3 ^ 6).val ⟨i, hi_lt⟩ = sumK G 6 M6 s) (c7 : (CP M7 initB3 ^ 7).val ⟨i, hi_lt⟩ = sumK G 7 M7 s) (hlo : lo = finLo (b3GetLW i)) (hhi : hi = finHi (b3GetLW i)) => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs _ ((hv1 i hi_lt).trans c1) ((hv2 i hi_lt).trans c2) ((hv3 i hi_lt).trans c3) ((hv4 i hi_lt).trans c4) ((hv5 i hi_lt).trans c5) ((hv6 i hi_lt).trans c6) ((hv7 i hi_lt).trans c7) (hlw i hi_lt) hlo hhi
  exact ⟨mkC 0 (by decide) (sgn 1 1 0) (SA 1 1 0) k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (fLo 0 b3F0.2) (fHi 0 b3F0.2),
    mkC 1 (by decide) (sgn 2 1 0) (SA 2 1 0) k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (fLo 1 b3F0.2) (fHi 1 b3F0.2),
    mkC 2 (by decide) (sgn 3 1 0) (SA 3 1 0) k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (fLo 2 b3F0.2) (fHi 2 b3F0.2),
    mkC 3 (by decide) (sgn 4 1 0) (SA 4 1 0) k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (fLo 3 b3F0.2) (fHi 3 b3F0.2),
    mkC 4 (by decide) (sgn 5 1 0) (SA 5 1 0) k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (fLo 0 b3F1.2) (fHi 0 b3F1.2),
    mkC 5 (by decide) (sgn 6 1 0) (SA 6 1 0) k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (fLo 1 b3F1.2) (fHi 1 b3F1.2),
    mkC 6 (by decide) (sgn 7 1 0) (SA 7 1 0) k1_6 k2_6 k3_6 k4_6 k5_6 k6_6 k7_6 (fLo 2 b3F1.2) (fHi 2 b3F1.2),
    mkC 7 (by decide) (sgn 8 1 0) (SA 8 1 0) k1_7 k2_7 k3_7 k4_7 k5_7 k6_7 k7_7 (fLo 3 b3F1.2) (fHi 3 b3F1.2),
    mkC 8 (by decide) (sgn 9 1 0) (SA 9 1 0) k1_8 k2_8 k3_8 k4_8 k5_8 k6_8 k7_8 (fLo 0 b3F2.2) (fHi 0 b3F2.2),
    mkC 9 (by decide) (sgn 10 1 0) (SA 10 1 0) k1_9 k2_9 k3_9 k4_9 k5_9 k6_9 k7_9 (fLo 1 b3F2.2) (fHi 1 b3F2.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1) (blkL blk4.1 0) (blkH blk4.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB4 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.1 := by
    intro M hM
    dsimp only [initB4, initB4Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1) P22 N22 _ (fl22 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1) (SA 0 0 1) initB4 blk4.1 blk4.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl22 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1) (g1 b5F0.1 0) (g2 b5F0.1 0) ∧ tPair G M96 (sgn 2 0 1) (g1 b5F0.1 1) (g2 b5F0.1 1) ∧ tPair G M96 (sgn 3 0 1) (g1 b5F0.1 2) (g2 b5F0.1 2) ∧ tPair G M96 (sgn 4 0 1) (g1 b5F0.1 3) (g2 b5F0.1 3) ∧ tPair G M96 (sgn 5 0 1) (g1 b5F1.1 0) (g2 b5F1.1 0) ∧ tPair G M96 (sgn 6 0 1) (g1 b5F1.1 1) (g2 b5F1.1 1) ∧ tPair G M96 (sgn 7 0 1) (g1 b5F1.1 2) (g2 b5F1.1 2) ∧ tPair G M96 (sgn 8 0 1) (g1 b5F1.1 3) (g2 b5F1.1 3) ∧ tPair G M96 (sgn 9 0 1) (g1 b5F2.1 0) (g2 b5F2.1 0) ∧ tPair G M96 (sgn 10 0 1) (g1 b5F2.1 1) (g2 b5F2.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast11 (fun x : ℕ => (x : ZMod M)) initB5 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2 := by
    intro M hM
    dsimp only [initB5, initB5Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1) P23 N23 _ (fl23 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1) P24 N24 _ (fl24 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 0 1) P25 N25 _ (fl25 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 0 1) P26 N26 _ (fl26 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 5 0 1) P27 N27 _ (fl27 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 6 0 1) P28 N28 _ (fl28 _)
    have c6 := sb_sumL_eq hM (hre_M M) (sgn 7 0 1) P29 N29 _ (fl29 _)
    have c7 := sb_sumL_eq hM (hre_M M) (sgn 8 0 1) P30 N30 _ (fl30 _)
    have c8 := sb_sumL_eq hM (hre_M M) (sgn 9 0 1) P31 N31 _ (fl31 _)
    have c9 := sb_sumL_eq hM (hre_M M) (sgn 10 0 1) P32 N32 _ (fl32 _)
    exact CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => c0 | 1, _ => c1 | 2, _ => c2 | 3, _ => c3 | 4, _ => c4 | 5, _ => c5 | 6, _ => c6 | 7, _ => c7 | 8, _ => c8 | 9, _ => c9 | _ + 10, h => absurd h (by omega)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc11 (ZMod M)), z = cast11 (fun x : ℕ => (x : ZMod M)) initB5 ^ k → z.val ⟨0, by decide⟩ = sumK G k M (sgn 1 0 1) ∧ z.val ⟨1, by decide⟩ = sumK G k M (sgn 2 0 1) ∧ z.val ⟨2, by decide⟩ = sumK G k M (sgn 3 0 1) ∧ z.val ⟨3, by decide⟩ = sumK G k M (sgn 4 0 1) ∧ z.val ⟨4, by decide⟩ = sumK G k M (sgn 5 0 1) ∧ z.val ⟨5, by decide⟩ = sumK G k M (sgn 6 0 1) ∧ z.val ⟨6, by decide⟩ = sumK G k M (sgn 7 0 1) ∧ z.val ⟨7, by decide⟩ = sumK G k M (sgn 8 0 1) ∧ z.val ⟨8, by decide⟩ = sumK G k M (sgn 9 0 1) ∧ z.val ⟨9, by decide⟩ = sumK G k M (sgn 10 0 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl23 _, fl24 _, fl25 _, fl26 _, fl27 _, fl28 _, fl29 _, fl30 _, fl31 _, fl32 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  have h2 : ∀ r < 10, b5T23 r = md (lenBits 3) (cycPSqCoord (lenBits 2) 10 (get10 initB5) (md (lenBits 2) (polySqNat 10 (get10 initB5) 10)) r) ∧ b5L2 r = exK mW_ext mR_ext (bV 2) 2 (cycPSqCoord (lenBits 2) 10 (get10 initB5) (md (lenBits 2) (polySqNat 10 (get10 initB5) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b5T23, b5L2]; simp only [hc0, ite_true]; have hg := cpSqT_getD b5S2_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b5T23, b5L2]; simp only [hc0, ite_false]; have hg := cpSqT_getD b5S2_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h3 : ∀ r < 10, b5T35 r = md (lenBits 5) (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 10)) r) ∧ b5L3 r = exK mW_ext mR_ext (bV 3) 3 (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b5T35, b5L3]; simp only [hc0, ite_true]; have hg := cpMlT_getD b5S3_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b5T35, b5L3]; simp only [hc0, ite_false]; have hg := cpMlT_getD b5S3_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h4 : ∀ r < 10, b5T47 r = md (lenBits 7) (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b5T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b5T23 i)) 10)) r) ∧ b5L4 r = exK mW_ext mR_ext (bV 4) 4 (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b5T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b5T23 i)) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b5T47, b5L4]; simp only [hc0, ite_true]; have hg := cpSqT_getD b5S4_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b5T47, b5L4]; simp only [hc0, ite_false]; have hg := cpSqT_getD b5S4_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h5 : ∀ r < 10, b5L5 r = exK mW_ext mR_ext (bV 5) 5 (cycPMulCoord (lenBits 5) 10 (fun i => md (lenBits 5) (b5T23 i)) b5T35 (md (lenBits 5) (polyMulNat 10 (fun i => md (lenBits 5) (b5T23 i)) b5T35 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b5L5]; simp only [hc0, ite_true]; have hg := cpMlL_getD b5S5_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b5L5]; simp only [hc0, ite_false]; have hg := cpMlL_getD b5S5_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h6 : ∀ r < 10, b5L6 r = exK mW_ext mR_ext (bV 6) 6 (cycPSqCoord (lenBits 6) 10 (fun i => md (lenBits 6) (b5T35 i)) (md (lenBits 6) (polySqNat 10 (fun i => md (lenBits 6) (b5T35 i)) 10)) r) := fun r hr => by
    dsimp only [b5L6]; have hg := cpSqL_getD b5S6_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hlw⟩ := cp_chain_ex initB5 b5S1.1 b5S7.1 b5T23 b5T35 b5T47 b5L2 b5L3 b5L4 b5L5 b5L6 hM1 hM2 hM3 hM4 hM5 hM6 hM7 b5S1.2 h2 h3 h4 h5 h6 b5S7.2
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9⟩ := hx 1 M1 (by decide) (by decide) hM1 _ rfl
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9⟩ := hx 2 M2 (by decide) (by decide) hM2 _ rfl
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9⟩ := hx 3 M3 (by decide) (by decide) hM3 _ rfl
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9⟩ := hx 4 M4 (by decide) (by decide) hM4 _ rfl
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9⟩ := hx 5 M5 (by decide) (by decide) hM5 _ rfl
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9⟩ := hx 6 M6 (by decide) (by decide) hM6 _ rfl
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7, k7_8, k7_9⟩ := hx 7 M7 (by decide) (by decide) hM7 _ rfl
  have mkC := fun {lo hi : ℕ} (i : ℕ) (hi_lt : i < 10) (s : ℕ → ℤ) (hs : ∀ c < G.size, |s c| ≤ 1) (c1 : (CP M1 initB5 ^ 1).val ⟨i, hi_lt⟩ = sumK G 1 M1 s) (c2 : (CP M2 initB5 ^ 2).val ⟨i, hi_lt⟩ = sumK G 2 M2 s) (c3 : (CP M3 initB5 ^ 3).val ⟨i, hi_lt⟩ = sumK G 3 M3 s) (c4 : (CP M4 initB5 ^ 4).val ⟨i, hi_lt⟩ = sumK G 4 M4 s) (c5 : (CP M5 initB5 ^ 5).val ⟨i, hi_lt⟩ = sumK G 5 M5 s) (c6 : (CP M6 initB5 ^ 6).val ⟨i, hi_lt⟩ = sumK G 6 M6 s) (c7 : (CP M7 initB5 ^ 7).val ⟨i, hi_lt⟩ = sumK G 7 M7 s) (hlo : lo = finLo (b5GetLW i)) (hhi : hi = finHi (b5GetLW i)) => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs _ ((hv1 i hi_lt).trans c1) ((hv2 i hi_lt).trans c2) ((hv3 i hi_lt).trans c3) ((hv4 i hi_lt).trans c4) ((hv5 i hi_lt).trans c5) ((hv6 i hi_lt).trans c6) ((hv7 i hi_lt).trans c7) (hlw i hi_lt) hlo hhi
  exact ⟨mkC 0 (by decide) (sgn 1 0 1) (SA 1 0 1) k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (fLo 0 b5F0.2) (fHi 0 b5F0.2),
    mkC 1 (by decide) (sgn 2 0 1) (SA 2 0 1) k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (fLo 1 b5F0.2) (fHi 1 b5F0.2),
    mkC 2 (by decide) (sgn 3 0 1) (SA 3 0 1) k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (fLo 2 b5F0.2) (fHi 2 b5F0.2),
    mkC 3 (by decide) (sgn 4 0 1) (SA 4 0 1) k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (fLo 3 b5F0.2) (fHi 3 b5F0.2),
    mkC 4 (by decide) (sgn 5 0 1) (SA 5 0 1) k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (fLo 0 b5F1.2) (fHi 0 b5F1.2),
    mkC 5 (by decide) (sgn 6 0 1) (SA 6 0 1) k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (fLo 1 b5F1.2) (fHi 1 b5F1.2),
    mkC 6 (by decide) (sgn 7 0 1) (SA 7 0 1) k1_6 k2_6 k3_6 k4_6 k5_6 k6_6 k7_6 (fLo 2 b5F1.2) (fHi 2 b5F1.2),
    mkC 7 (by decide) (sgn 8 0 1) (SA 8 0 1) k1_7 k2_7 k3_7 k4_7 k5_7 k6_7 k7_7 (fLo 3 b5F1.2) (fHi 3 b5F1.2),
    mkC 8 (by decide) (sgn 9 0 1) (SA 9 0 1) k1_8 k2_8 k3_8 k4_8 k5_8 k6_8 k7_8 (fLo 0 b5F2.2) (fHi 0 b5F2.2),
    mkC 9 (by decide) (sgn 10 0 1) (SA 10 0 1) k1_9 k2_9 k3_9 k4_9 k5_9 k6_9 k7_9 (fLo 1 b5F2.2) (fHi 1 b5F2.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block6_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1) (blkL blk6.1 0) (blkH blk6.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB6 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1 := by
    intro M hM
    dsimp only [initB6, initB6Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1) P33 N33 _ (fl33 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1) (SA 0 1 1) initB6 blk6.1 blk6.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl33 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1) (g1 b7F0.1 0) (g2 b7F0.1 0) ∧ tPair G M96 (sgn 2 1 1) (g1 b7F0.1 1) (g2 b7F0.1 1) ∧ tPair G M96 (sgn 3 1 1) (g1 b7F0.1 2) (g2 b7F0.1 2) ∧ tPair G M96 (sgn 4 1 1) (g1 b7F0.1 3) (g2 b7F0.1 3) ∧ tPair G M96 (sgn 5 1 1) (g1 b7F1.1 0) (g2 b7F1.1 0) ∧ tPair G M96 (sgn 6 1 1) (g1 b7F1.1 1) (g2 b7F1.1 1) ∧ tPair G M96 (sgn 7 1 1) (g1 b7F1.1 2) (g2 b7F1.1 2) ∧ tPair G M96 (sgn 8 1 1) (g1 b7F1.1 3) (g2 b7F1.1 3) ∧ tPair G M96 (sgn 9 1 1) (g1 b7F2.1 0) (g2 b7F2.1 0) ∧ tPair G M96 (sgn 10 1 1) (g1 b7F2.1 1) (g2 b7F2.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast11 (fun x : ℕ => (x : ZMod M)) initB7 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2 := by
    intro M hM
    dsimp only [initB7, initB7Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1) P34 N34 _ (fl34 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1) P35 N35 _ (fl35 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 1 1) P36 N36 _ (fl36 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 1 1) P37 N37 _ (fl37 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 5 1 1) P38 N38 _ (fl38 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 6 1 1) P39 N39 _ (fl39 _)
    have c6 := sb_sumL_eq hM (hre_M M) (sgn 7 1 1) P40 N40 _ (fl40 _)
    have c7 := sb_sumL_eq hM (hre_M M) (sgn 8 1 1) P41 N41 _ (fl41 _)
    have c8 := sb_sumL_eq hM (hre_M M) (sgn 9 1 1) P42 N42 _ (fl42 _)
    have c9 := sb_sumL_eq hM (hre_M M) (sgn 10 1 1) P43 N43 _ (fl43 _)
    exact CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => c0 | 1, _ => c1 | 2, _ => c2 | 3, _ => c3 | 4, _ => c4 | 5, _ => c5 | 6, _ => c6 | 7, _ => c7 | 8, _ => c8 | 9, _ => c9 | _ + 10, h => absurd h (by omega)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc11 (ZMod M)), z = cast11 (fun x : ℕ => (x : ZMod M)) initB7 ^ k → z.val ⟨0, by decide⟩ = sumK G k M (sgn 1 1 1) ∧ z.val ⟨1, by decide⟩ = sumK G k M (sgn 2 1 1) ∧ z.val ⟨2, by decide⟩ = sumK G k M (sgn 3 1 1) ∧ z.val ⟨3, by decide⟩ = sumK G k M (sgn 4 1 1) ∧ z.val ⟨4, by decide⟩ = sumK G k M (sgn 5 1 1) ∧ z.val ⟨5, by decide⟩ = sumK G k M (sgn 6 1 1) ∧ z.val ⟨6, by decide⟩ = sumK G k M (sgn 7 1 1) ∧ z.val ⟨7, by decide⟩ = sumK G k M (sgn 8 1 1) ∧ z.val ⟨8, by decide⟩ = sumK G k M (sgn 9 1 1) ∧ z.val ⟨9, by decide⟩ = sumK G k M (sgn 10 1 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl34 _, fl35 _, fl36 _, fl37 _, fl38 _, fl39 _, fl40 _, fl41 _, fl42 _, fl43 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  have h2 : ∀ r < 10, b7T23 r = md (lenBits 3) (cycPSqCoord (lenBits 2) 10 (get10 initB7) (md (lenBits 2) (polySqNat 10 (get10 initB7) 10)) r) ∧ b7L2 r = exK mW_ext mR_ext (bV 2) 2 (cycPSqCoord (lenBits 2) 10 (get10 initB7) (md (lenBits 2) (polySqNat 10 (get10 initB7) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b7T23, b7L2]; simp only [hc0, ite_true]; have hg := cpSqT_getD b7S2_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b7T23, b7L2]; simp only [hc0, ite_false]; have hg := cpSqT_getD b7S2_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h3 : ∀ r < 10, b7T35 r = md (lenBits 5) (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 10)) r) ∧ b7L3 r = exK mW_ext mR_ext (bV 3) 3 (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b7T35, b7L3]; simp only [hc0, ite_true]; have hg := cpMlT_getD b7S3_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b7T35, b7L3]; simp only [hc0, ite_false]; have hg := cpMlT_getD b7S3_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h4 : ∀ r < 10, b7T47 r = md (lenBits 7) (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b7T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b7T23 i)) 10)) r) ∧ b7L4 r = exK mW_ext mR_ext (bV 4) 4 (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b7T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b7T23 i)) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b7T47, b7L4]; simp only [hc0, ite_true]; have hg := cpSqT_getD b7S4_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b7T47, b7L4]; simp only [hc0, ite_false]; have hg := cpSqT_getD b7S4_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h5 : ∀ r < 10, b7L5 r = exK mW_ext mR_ext (bV 5) 5 (cycPMulCoord (lenBits 5) 10 (fun i => md (lenBits 5) (b7T23 i)) b7T35 (md (lenBits 5) (polyMulNat 10 (fun i => md (lenBits 5) (b7T23 i)) b7T35 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b7L5]; simp only [hc0, ite_true]; have hg := cpMlL_getD b7S5_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b7L5]; simp only [hc0, ite_false]; have hg := cpMlL_getD b7S5_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h6 : ∀ r < 10, b7L6 r = exK mW_ext mR_ext (bV 6) 6 (cycPSqCoord (lenBits 6) 10 (fun i => md (lenBits 6) (b7T35 i)) (md (lenBits 6) (polySqNat 10 (fun i => md (lenBits 6) (b7T35 i)) 10)) r) := fun r hr => by
    dsimp only [b7L6]; have hg := cpSqL_getD b7S6_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hlw⟩ := cp_chain_ex initB7 b7S1.1 b7S7.1 b7T23 b7T35 b7T47 b7L2 b7L3 b7L4 b7L5 b7L6 hM1 hM2 hM3 hM4 hM5 hM6 hM7 b7S1.2 h2 h3 h4 h5 h6 b7S7.2
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9⟩ := hx 1 M1 (by decide) (by decide) hM1 _ rfl
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9⟩ := hx 2 M2 (by decide) (by decide) hM2 _ rfl
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9⟩ := hx 3 M3 (by decide) (by decide) hM3 _ rfl
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9⟩ := hx 4 M4 (by decide) (by decide) hM4 _ rfl
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9⟩ := hx 5 M5 (by decide) (by decide) hM5 _ rfl
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9⟩ := hx 6 M6 (by decide) (by decide) hM6 _ rfl
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7, k7_8, k7_9⟩ := hx 7 M7 (by decide) (by decide) hM7 _ rfl
  have mkC := fun {lo hi : ℕ} (i : ℕ) (hi_lt : i < 10) (s : ℕ → ℤ) (hs : ∀ c < G.size, |s c| ≤ 1) (c1 : (CP M1 initB7 ^ 1).val ⟨i, hi_lt⟩ = sumK G 1 M1 s) (c2 : (CP M2 initB7 ^ 2).val ⟨i, hi_lt⟩ = sumK G 2 M2 s) (c3 : (CP M3 initB7 ^ 3).val ⟨i, hi_lt⟩ = sumK G 3 M3 s) (c4 : (CP M4 initB7 ^ 4).val ⟨i, hi_lt⟩ = sumK G 4 M4 s) (c5 : (CP M5 initB7 ^ 5).val ⟨i, hi_lt⟩ = sumK G 5 M5 s) (c6 : (CP M6 initB7 ^ 6).val ⟨i, hi_lt⟩ = sumK G 6 M6 s) (c7 : (CP M7 initB7 ^ 7).val ⟨i, hi_lt⟩ = sumK G 7 M7 s) (hlo : lo = finLo (b7GetLW i)) (hhi : hi = finHi (b7GetLW i)) => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs _ ((hv1 i hi_lt).trans c1) ((hv2 i hi_lt).trans c2) ((hv3 i hi_lt).trans c3) ((hv4 i hi_lt).trans c4) ((hv5 i hi_lt).trans c5) ((hv6 i hi_lt).trans c6) ((hv7 i hi_lt).trans c7) (hlw i hi_lt) hlo hhi
  exact ⟨mkC 0 (by decide) (sgn 1 1 1) (SA 1 1 1) k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (fLo 0 b7F0.2) (fHi 0 b7F0.2),
    mkC 1 (by decide) (sgn 2 1 1) (SA 2 1 1) k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (fLo 1 b7F0.2) (fHi 1 b7F0.2),
    mkC 2 (by decide) (sgn 3 1 1) (SA 3 1 1) k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (fLo 2 b7F0.2) (fHi 2 b7F0.2),
    mkC 3 (by decide) (sgn 4 1 1) (SA 4 1 1) k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (fLo 3 b7F0.2) (fHi 3 b7F0.2),
    mkC 4 (by decide) (sgn 5 1 1) (SA 5 1 1) k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (fLo 0 b7F1.2) (fHi 0 b7F1.2),
    mkC 5 (by decide) (sgn 6 1 1) (SA 6 1 1) k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (fLo 1 b7F1.2) (fHi 1 b7F1.2),
    mkC 6 (by decide) (sgn 7 1 1) (SA 7 1 1) k1_6 k2_6 k3_6 k4_6 k5_6 k6_6 k7_6 (fLo 2 b7F1.2) (fHi 2 b7F1.2),
    mkC 7 (by decide) (sgn 8 1 1) (SA 8 1 1) k1_7 k2_7 k3_7 k4_7 k5_7 k6_7 k7_7 (fLo 3 b7F1.2) (fHi 3 b7F1.2),
    mkC 8 (by decide) (sgn 9 1 1) (SA 9 1 1) k1_8 k2_8 k3_8 k4_8 k5_8 k6_8 k7_8 (fLo 0 b7F2.2) (fHi 0 b7F2.2),
    mkC 9 (by decide) (sgn 10 1 1) (SA 10 1 1) k1_9 k2_9 k3_9 k4_9 k5_9 k6_9 k7_9 (fLo 1 b7F2.2) (fHi 1 b7F2.2)⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 69) (hc : a.Coprime 69) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q69 lastLoV_q69))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q69 lastHiV_q69))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 69 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 69 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |O08DIntegerNode.psi 69 a x - (x : ℝ) / ((69 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 44 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (69 : ℕ).totient = 44 := by decide
  have habs : ∀ k < nodes, |((69 : ℕ).totient : ℤ) * shortLoGen 69 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((69 : ℕ).totient : ℤ) * shortHiGen 69 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 69 44 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((69 : ℕ).totient : ℤ) * shortLoGen 69 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 44 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((69 : ℕ).totient : ℤ) * shortHiGen 69 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 44 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((69 : ℕ).totient : ℤ) * shortLoGen 69 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((69 : ℕ).totient : ℤ) * shortHiGen 69 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, O08DScale17Boxes.Contains
      (boxWith 1 2 69 26 6 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 69 B0 logBin a (4 * (start + k))) (shortHiGen 69 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 69 : ℝ) * O08DIntegerNode.psi 69 a (nodeX k)) := fun k hk => by
    have hs := sound16 (q := 69) (E := 26) (E0 := 6) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox16_eq 69 B0 a _).1, (shortBox16_eq 69 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q69
  exact interval_of_allLe_bound (s := 1) (shMul := 2) (q := 69) (E := 26) (E0 := 6) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q69 {a x : ℕ} (ha : a < 69) (hc : a.Coprime 69) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |O08DIntegerNode.psi 69 a x - (x : ℝ) / ((69 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |O08DIntegerNode.psi 69 a x - (x : ℝ) / ((69 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  have hv := verifyQ_ok; unfold verifyQ at hv
  simp only [bindZ_eq] at hv
  have hb0 := block0_sound hM96
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩ := block1_sound hM96
  have hb11 := block2_sound hM96
  obtain ⟨hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21⟩ := block3_sound hM96
  have hb22 := block4_sound hM96
  obtain ⟨hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31, hb32⟩ := block5_sound hM96
  have hb33 := block6_sound hM96
  obtain ⟨hb34, hb35, hb36, hb37, hb38, hb39, hb40, hb41, hb42, hb43⟩ := block7_sound hM96
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42 l43 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 : ℕ),
      tPair G M96 (sgn 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0) l1 h1 → tPair G M96 (sgn 2 0 0) l2 h2 → tPair G M96 (sgn 3 0 0) l3 h3 → tPair G M96 (sgn 4 0 0) l4 h4 → tPair G M96 (sgn 5 0 0) l5 h5 → tPair G M96 (sgn 6 0 0) l6 h6 → tPair G M96 (sgn 7 0 0) l7 h7 → tPair G M96 (sgn 8 0 0) l8 h8 → tPair G M96 (sgn 9 0 0) l9 h9 → tPair G M96 (sgn 10 0 0) l10 h10 → tPair G M96 (sgn 0 1 0) l11 h11 → tPair G M96 (sgn 1 1 0) l12 h12 → tPair G M96 (sgn 2 1 0) l13 h13 → tPair G M96 (sgn 3 1 0) l14 h14 → tPair G M96 (sgn 4 1 0) l15 h15 → tPair G M96 (sgn 5 1 0) l16 h16 → tPair G M96 (sgn 6 1 0) l17 h17 → tPair G M96 (sgn 7 1 0) l18 h18 → tPair G M96 (sgn 8 1 0) l19 h19 → tPair G M96 (sgn 9 1 0) l20 h20 → tPair G M96 (sgn 10 1 0) l21 h21 → tPair G M96 (sgn 0 0 1) l22 h22 → tPair G M96 (sgn 1 0 1) l23 h23 → tPair G M96 (sgn 2 0 1) l24 h24 → tPair G M96 (sgn 3 0 1) l25 h25 → tPair G M96 (sgn 4 0 1) l26 h26 → tPair G M96 (sgn 5 0 1) l27 h27 → tPair G M96 (sgn 6 0 1) l28 h28 → tPair G M96 (sgn 7 0 1) l29 h29 → tPair G M96 (sgn 8 0 1) l30 h30 → tPair G M96 (sgn 9 0 1) l31 h31 → tPair G M96 (sgn 10 0 1) l32 h32 → tPair G M96 (sgn 0 1 1) l33 h33 → tPair G M96 (sgn 1 1 1) l34 h34 → tPair G M96 (sgn 2 1 1) l35 h35 → tPair G M96 (sgn 3 1 1) l36 h36 → tPair G M96 (sgn 4 1 1) l37 h37 → tPair G M96 (sgn 5 1 1) l38 h38 → tPair G M96 (sgn 6 1 1) l39 h39 → tPair G M96 (sgn 7 1 1) l40 h40 → tPair G M96 (sgn 8 1 1) l41 h41 → tPair G M96 (sgn 9 1 1) l42 h42 → tPair G M96 (sgn 10 1 1) l43 h43 →
      checkAll (buildLinTabS loLineW_q69 lastLoV_q69) (buildLinTabS hiLineW_q69 lastHiV_q69) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩ = true →
      |O08DIntegerNode.psi 69 a x - (x : ℝ) / ((69 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42 l43 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 69 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 69 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩ hM96 ha hc hx10 hx11 linSpec_q69.1 linSpec_q69.2.1 rfl (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a1.1.trans (fl1 uL).symm) | 1, _ => (a2.1.trans (fl2 uL).symm) | 2, _ => (a3.1.trans (fl3 uL).symm) | 3, _ => (a4.1.trans (fl4 uL).symm) | 4, _ => (a5.1.trans (fl5 uL).symm) | 5, _ => (a6.1.trans (fl6 uL).symm) | 6, _ => (a7.1.trans (fl7 uL).symm) | 7, _ => (a8.1.trans (fl8 uL).symm) | 8, _ => (a9.1.trans (fl9 uL).symm) | 9, _ => (a10.1.trans (fl10 uL).symm) | _ + 10, h => absurd h (by omega)))) (Prod.ext ((a11.1.trans (fl11 uL).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a12.1.trans (fl12 uL).symm) | 1, _ => (a13.1.trans (fl13 uL).symm) | 2, _ => (a14.1.trans (fl14 uL).symm) | 3, _ => (a15.1.trans (fl15 uL).symm) | 4, _ => (a16.1.trans (fl16 uL).symm) | 5, _ => (a17.1.trans (fl17 uL).symm) | 6, _ => (a18.1.trans (fl18 uL).symm) | 7, _ => (a19.1.trans (fl19 uL).symm) | 8, _ => (a20.1.trans (fl20 uL).symm) | 9, _ => (a21.1.trans (fl21 uL).symm) | _ + 10, h => absurd h (by omega))))) (Prod.ext (Prod.ext ((a22.1.trans (fl22 uL).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a23.1.trans (fl23 uL).symm) | 1, _ => (a24.1.trans (fl24 uL).symm) | 2, _ => (a25.1.trans (fl25 uL).symm) | 3, _ => (a26.1.trans (fl26 uL).symm) | 4, _ => (a27.1.trans (fl27 uL).symm) | 5, _ => (a28.1.trans (fl28 uL).symm) | 6, _ => (a29.1.trans (fl29 uL).symm) | 7, _ => (a30.1.trans (fl30 uL).symm) | 8, _ => (a31.1.trans (fl31 uL).symm) | 9, _ => (a32.1.trans (fl32 uL).symm) | _ + 10, h => absurd h (by omega)))) (Prod.ext ((a33.1.trans (fl33 uL).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a34.1.trans (fl34 uL).symm) | 1, _ => (a35.1.trans (fl35 uL).symm) | 2, _ => (a36.1.trans (fl36 uL).symm) | 3, _ => (a37.1.trans (fl37 uL).symm) | 4, _ => (a38.1.trans (fl38 uL).symm) | 5, _ => (a39.1.trans (fl39 uL).symm) | 6, _ => (a40.1.trans (fl40 uL).symm) | 7, _ => (a41.1.trans (fl41 uL).symm) | 8, _ => (a42.1.trans (fl42 uL).symm) | 9, _ => (a43.1.trans (fl43 uL).symm) | _ + 10, h => absurd h (by omega)))))) (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a1.2.trans (fl1 uH).symm) | 1, _ => (a2.2.trans (fl2 uH).symm) | 2, _ => (a3.2.trans (fl3 uH).symm) | 3, _ => (a4.2.trans (fl4 uH).symm) | 4, _ => (a5.2.trans (fl5 uH).symm) | 5, _ => (a6.2.trans (fl6 uH).symm) | 6, _ => (a7.2.trans (fl7 uH).symm) | 7, _ => (a8.2.trans (fl8 uH).symm) | 8, _ => (a9.2.trans (fl9 uH).symm) | 9, _ => (a10.2.trans (fl10 uH).symm) | _ + 10, h => absurd h (by omega)))) (Prod.ext ((a11.2.trans (fl11 uH).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a12.2.trans (fl12 uH).symm) | 1, _ => (a13.2.trans (fl13 uH).symm) | 2, _ => (a14.2.trans (fl14 uH).symm) | 3, _ => (a15.2.trans (fl15 uH).symm) | 4, _ => (a16.2.trans (fl16 uH).symm) | 5, _ => (a17.2.trans (fl17 uH).symm) | 6, _ => (a18.2.trans (fl18 uH).symm) | 7, _ => (a19.2.trans (fl19 uH).symm) | 8, _ => (a20.2.trans (fl20 uH).symm) | 9, _ => (a21.2.trans (fl21 uH).symm) | _ + 10, h => absurd h (by omega))))) (Prod.ext (Prod.ext ((a22.2.trans (fl22 uH).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a23.2.trans (fl23 uH).symm) | 1, _ => (a24.2.trans (fl24 uH).symm) | 2, _ => (a25.2.trans (fl25 uH).symm) | 3, _ => (a26.2.trans (fl26 uH).symm) | 4, _ => (a27.2.trans (fl27 uH).symm) | 5, _ => (a28.2.trans (fl28 uH).symm) | 6, _ => (a29.2.trans (fl29 uH).symm) | 7, _ => (a30.2.trans (fl30 uH).symm) | 8, _ => (a31.2.trans (fl31 uH).symm) | 9, _ => (a32.2.trans (fl32 uH).symm) | _ + 10, h => absurd h (by omega)))) (Prod.ext ((a33.2.trans (fl33 uH).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a34.2.trans (fl34 uH).symm) | 1, _ => (a35.2.trans (fl35 uH).symm) | 2, _ => (a36.2.trans (fl36 uH).symm) | 3, _ => (a37.2.trans (fl37 uH).symm) | 4, _ => (a38.2.trans (fl38 uH).symm) | 5, _ => (a39.2.trans (fl39 uH).symm) | 6, _ => (a40.2.trans (fl40 uH).symm) | 7, _ => (a41.2.trans (fl41 uH).symm) | 8, _ => (a42.2.trans (fl42 uH).symm) | 9, _ => (a43.2.trans (fl43 uH).symm) | _ + 10, h => absurd h (by omega)))))) hchk
  exact hwrap (blkL blk0.1 0) (g1 b1F0.1 0) (g1 b1F0.1 1) (g1 b1F0.1 2) (g1 b1F0.1 3) (g1 b1F1.1 0) (g1 b1F1.1 1) (g1 b1F1.1 2) (g1 b1F1.1 3) (g1 b1F2.1 0) (g1 b1F2.1 1) (blkL blk2.1 0) (g1 b3F0.1 0) (g1 b3F0.1 1) (g1 b3F0.1 2) (g1 b3F0.1 3) (g1 b3F1.1 0) (g1 b3F1.1 1) (g1 b3F1.1 2) (g1 b3F1.1 3) (g1 b3F2.1 0) (g1 b3F2.1 1) (blkL blk4.1 0) (g1 b5F0.1 0) (g1 b5F0.1 1) (g1 b5F0.1 2) (g1 b5F0.1 3) (g1 b5F1.1 0) (g1 b5F1.1 1) (g1 b5F1.1 2) (g1 b5F1.1 3) (g1 b5F2.1 0) (g1 b5F2.1 1) (blkL blk6.1 0) (g1 b7F0.1 0) (g1 b7F0.1 1) (g1 b7F0.1 2) (g1 b7F0.1 3) (g1 b7F1.1 0) (g1 b7F1.1 1) (g1 b7F1.1 2) (g1 b7F1.1 3) (g1 b7F2.1 0) (g1 b7F2.1 1) (blkH blk0.1 0) (g2 b1F0.1 0) (g2 b1F0.1 1) (g2 b1F0.1 2) (g2 b1F0.1 3) (g2 b1F1.1 0) (g2 b1F1.1 1) (g2 b1F1.1 2) (g2 b1F1.1 3) (g2 b1F2.1 0) (g2 b1F2.1 1) (blkH blk2.1 0) (g2 b3F0.1 0) (g2 b3F0.1 1) (g2 b3F0.1 2) (g2 b3F0.1 3) (g2 b3F1.1 0) (g2 b3F1.1 1) (g2 b3F1.1 2) (g2 b3F1.1 3) (g2 b3F2.1 0) (g2 b3F2.1 1) (blkH blk4.1 0) (g2 b5F0.1 0) (g2 b5F0.1 1) (g2 b5F0.1 2) (g2 b5F0.1 3) (g2 b5F1.1 0) (g2 b5F1.1 1) (g2 b5F1.1 2) (g2 b5F1.1 3) (g2 b5F2.1 0) (g2 b5F2.1 1) (blkH blk6.1 0) (g2 b7F0.1 0) (g2 b7F0.1 1) (g2 b7F0.1 2) (g2 b7F0.1 3) (g2 b7F1.1 0) (g2 b7F1.1 1) (g2 b7F1.1 2) (g2 b7F1.1 3) (g2 b7F2.1 0) (g2 b7F2.1 1) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31 hb32 hb33 hb34 hb35 hb36 hb37 hb38 hb39 hb40 hb41 hb42 hb43 hv


end Q69
end
end O08DMod69
