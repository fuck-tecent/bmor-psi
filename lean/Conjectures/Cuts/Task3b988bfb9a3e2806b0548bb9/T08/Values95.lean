import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Rows95
namespace O08DMod95
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
namespace Q95
def initB0Fn (r : ℕ → ℕ) : ℕ := sumL r P0
noncomputable def initB0 : ℕ := initB0Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk0 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB1Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P1) (sumL r N1), sb (24 * len 2) (sumL r P2) (sumL r N2))
noncomputable def initB1 : (ℕ × ℕ) := initB1Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk1 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB1) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB2Fn (r : ℕ → ℕ) : X6C ℕ := ((sb (24 * len 2) (sumL r P3) (sumL r N3), sb (24 * len 2) (sumL r P4) (sumL r N4)), (sb (24 * len 2) (sumL r P5) (sumL r N5), sb (24 * len 2) (sumL r P6) (sumL r N6)), (sb (24 * len 2) (sumL r P7) (sumL r N7), sb (24 * len 2) (sumL r P8) (sumL r N8)))
noncomputable def initB2 : X6C ℕ := initB2Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2LW : { r : List LeafWin // r = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB2 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b2GetLW (i : ℕ) : LeafWin := b2LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2F0 : { r : List (ℕ × ℕ) // r = finChunk b2GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b2GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2F1 : { r : List (ℕ × ℕ) // r = finChunk b2GetLW 4 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b2GetLW 4 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB3Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P9) (sumL r N9)
noncomputable def initB3 : ℕ := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk3 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB3) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB4Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P10) (sumL r N10), sb (24 * len 2) (sumL r P11) (sumL r N11))
noncomputable def initB4 : (ℕ × ℕ) := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk4 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB5Fn (r : ℕ → ℕ) : X6C ℕ := ((sb (24 * len 2) (sumL r P12) (sumL r N12), sb (24 * len 2) (sumL r P13) (sumL r N13)), (sb (24 * len 2) (sumL r P14) (sumL r N14), sb (24 * len 2) (sumL r P15) (sumL r N15)), (sb (24 * len 2) (sumL r P16) (sumL r N16), sb (24 * len 2) (sumL r P17) (sumL r N17)))
noncomputable def initB5 : X6C ℕ := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5LW : { r : List LeafWin // r = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB5 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b5GetLW (i : ℕ) : LeafWin := b5LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5F0 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5F1 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 4 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 4 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB6Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P18) (sumL r N18), sb (24 * len 2) (sumL r P19) (sumL r N19))
noncomputable def initB6 : (ℕ × ℕ) := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB7Fn (r : ℕ → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) := ((sb (24 * len 2) (sumL r P20) (sumL r N20), sb (24 * len 2) (sumL r P21) (sumL r N21)), (sb (24 * len 2) (sumL r P22) (sumL r N22), sb (24 * len 2) (sumL r P23) (sumL r N23)))
noncomputable def initB7 : ((ℕ × ℕ) × (ℕ × ℕ)) := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7LW : { r : List LeafWin // r = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB7 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB7 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b7GetLW (i : ℕ) : LeafWin := b7LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7F0 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB8Fn (r : ℕ → ℕ) : (X6C ℕ × X6C ℕ) := (((sb (24 * len 2) (sumL r P24) (sumL r N24), sb (24 * len 2) (sumL r P25) (sumL r N25)), (sb (24 * len 2) (sumL r P26) (sumL r N26), sb (24 * len 2) (sumL r P27) (sumL r N27)), (sb (24 * len 2) (sumL r P28) (sumL r N28), sb (24 * len 2) (sumL r P29) (sumL r N29))), ((sb (24 * len 2) (sumL r P30) (sumL r N30), sb (24 * len 2) (sumL r P31) (sumL r N31)), (sb (24 * len 2) (sumL r P32) (sumL r N32), sb (24 * len 2) (sumL r P33) (sumL r N33)), (sb (24 * len 2) (sumL r P34) (sumL r N34), sb (24 * len 2) (sumL r P35) (sumL r N35))))
noncomputable def initB8 : (X6C ℕ × X6C ℕ) := initB8Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8S1 : { r : List (ℕ × ℕ) // r = runS1 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB8 } := by refine ⟨?v, haveI _x : ?v = runS1 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB8 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8S2 : { r : (X6C ℕ × X6C ℕ) × List LevelWin // r = runS2 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB8 } := by refine ⟨?v, haveI _x : ?v = runS2 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB8 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8S3 : { r : (X6C ℕ × X6C ℕ) × List LevelWin // r = runS3 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB8 b8S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runS3 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB8 b8S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8S47 : { r : List LeafWinB // r = runS47 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 (b8S2.1.1) (b8S3.1.1) } := by refine ⟨?v, haveI _x : ?v = runS47 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 (b8S2.1.1) (b8S3.1.1) := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b8GetLW (i : ℕ) : LeafWin := mergeSplit3 (b8S1.1.getD i (0, 0)) (b8S2.1.2.getD i zeroL1) (b8S3.1.2.getD i zeroL1) (b8S47.1.getD i dLWB)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8F0 : { r : List (ℕ × ℕ) // r = finChunk b8GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b8GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8F1 : { r : List (ℕ × ℕ) // r = finChunk b8GetLW 4 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b8GetLW 4 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8F2 : { r : List (ℕ × ℕ) // r = finChunk b8GetLW 8 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b8GetLW 8 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel

end Q95
end
end O08DMod95
